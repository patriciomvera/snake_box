import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s33116 : Store4 := (node (node (node (node (node (node (lf 1335429) (lf 3408241) (lf 9224480030123436720196) (lf 1335429)) (node (lf 97318390292621) (lf 981886984287633466) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 8043537107742221467678) (lf 1679437) (lf 1679437)) (node (lf 132507192074449) (lf 15972966510) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113260302041231) (lf 878287699444989976) (lf 113260302041231) (lf 113260302041231)) (node (lf 11879686289) (lf 1135026963804553306) (lf 11879686289) (lf 11879686289)) (node (lf 12544200349672429731908) (lf 7822320306140008218676) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 13946306040904549089338) (lf 9224119712466432475150) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1270064576834289691) (lf 878297595452440606) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 67624059232283) (lf 6420178589958019465240) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956933029675162) (lf 9298113888429124780108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 9224110711864247484442) (lf 3260685) (lf 3260685))) (node (node (lf 1368227) (lf 900815593925050414) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 6862900449926877265948) (lf 12819226783) (lf 12819226783)) (node (lf 1810641) (lf 17248239642) (lf 1810641) (lf 1810641)) (node (lf 3359035) (lf 93469628776486) (lf 3359035) (lf 3359035)))) (node (node (node (lf 144040721170446) (lf 3539321) (lf 137454523727976) (lf 144040721170446)) (node (lf 26941189349415) (lf 1080973874818842696) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920488879407095822) (lf 6863008537417445982238) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16980582581) (lf 1126035157578367094) (lf 16980582581) (lf 16980582581))) (node (node (lf 14027202705) (lf 918823944382414872) (lf 14027202705) (lf 14027202705)) (node (lf 11363464596172608782356) (lf 6198790635077291409424) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 65427317907539) (lf 9371909858729212428340) (lf 65427317907539) (lf 65427317907539)) (node (lf 2072827) (lf 1044913185855422478) (lf 2072827) (lf 2072827))) (node (node (lf 85835946946058649289785356) (lf 1116982328389730334) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 105015911211163) (lf 7895981166252251250712) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 9371927891819419615318) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 882790194058133530) (lf 3522841) (lf 3522841))) (node (node (lf 3691372583) (lf 819754099167117364) (lf 3691372583) (lf 3691372583)) (node (lf 96718788214909369626001440) (lf 6862999529118679597084) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528037642281) (lf 1157540564095877158) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 137450094542886) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 105015105904807) (lf 954876383787122766) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965261) (lf 8855419026968287068190) (lf 7583965261) (lf 7583965261)) (node (lf 1684415537855774774) (lf 1125976880844259340) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 810733705035423876) (lf 774708756574732316) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11437512784544570728486) (lf 6420178585559972954128) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973401625) (lf 9372026953419035902006) (lf 5973401625) (lf 5973401625)) (node (lf 140204578889951) (lf 9224065672569438814228) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 8117414157133615939732) (lf 954870334661230632) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107765) (lf 7527109335172172431384) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 1157552656979132428) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 91270471270436) (lf 3195173) (lf 3195173))) (node (node (lf 128104984289447) (lf 1116999922052169780) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445588753034933305504) (lf 7822257242551085383708) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8255266859) (lf 1107978974740693025) (lf 8255266859) (lf 8255266859)) (node (lf 3293523) (lf 11409080362) (lf 3293523) (lf 3293523)))) (node (node (node (lf 918828892453732493) (lf 918823943845543952) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1450033) (lf 1117009266760155220) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 9372026945722454507560) (lf 1728595) (lf 1728595)) (node (lf 16712130793) (lf 7748326143371455447054) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330573028833030774804) (lf 963877533110681628) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8120639541) (lf 6420169582758764707864) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 8043744288718243676218) (lf 16711884953) (lf 16711884953)) (node (lf 1056889) (lf 9224254823753788719124) (lf 1056889) (lf 1056889))) (node (node (lf 122608365592731) (lf 918841537910636588) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341807) (lf 8043735262827291246616) (lf 4228341807) (lf 4228341807)) (node (lf 778321) (lf 1157560353694859278) (lf 778321) (lf 778321)) (node (lf 3506477) (lf 107763145932836) (lf 3506477) (lf 3506477))) (node (node (lf 1342130966965354539) (lf 981884785264377910) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5302198343) (lf 7896161312436369653788) (lf 5302198343) (lf 5302198343)) (node (lf 140203907735759) (lf 1107993268392067105) (lf 140203907735759) (lf 140203907735759)) (node (lf 3408225) (lf 137447141326898) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1220741) (lf 3506545) (lf 16509747270) (lf 1220741)) (node (lf 103915460059277) (lf 1135009371618508858) (lf 103915460059277) (lf 103915460059277)) (node (lf 1495245659191222284) (lf 7822194193255813709854) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 9445818464106941382832) (lf 17248993398) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10035244966473436872716) (lf 878294296514854936) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16174686353) (lf 1117024659922944112) (lf 16174686353) (lf 16174686353)) (node (lf 12544200349672429617172) (lf 9371846808334429126708) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 139105067032763) (lf 93468018163726) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120409073901723) (lf 900809546275553310) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 7526983234382605828120) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810525) (lf 8043744299713359953998) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 9224119719063502241818) (lf 3457297) (lf 3457297))) (node (node (lf 160531650773029) (lf 927837191689322542) (lf 160531650773029) (lf 160531650773029)) (node (lf 516157) (lf 7822131141761518780444) (lf 516157) (lf 516157)) (node (lf 2105561) (lf 90163309215777) (lf 2105561) (lf 2105561)) (node (lf 3522875) (lf 1071947978161668134) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11342651525) (lf 3375485) (lf 9224444009022999085138) (lf 11342651525)) (node (lf 25841409253391) (lf 1144024267454660680) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783577295) (lf 7822257243650597011486) (lf 130856783577295) (lf 130856783577295)) (node (lf 138555110080692) (lf 6272586616372495335436) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 46731190542357) (lf 954852741401444376) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 6862873421732043227152) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856315822150) (lf 8043618185729653817398) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 139105067049149) (lf 127552879132686) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86322065875085) (lf 774711505823563816) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844155546) (lf 7822203197156533583896) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16980353237) (lf 9298239996915272777818) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 10335338522) (lf 3391773) (lf 3391773))) (node (node (lf 95668787273890) (lf 900827139937992756) (lf 95668787273890) (lf 95668787273890)) (node (lf 1564833) (lf 7896017197248293535772) (lf 1564833) (lf 1564833)) (node (lf 1621361843598065704) (lf 1157562554328760358) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457353) (lf 9076870032243798425638) (lf 3457353) (lf 3457353)))) (node (node (node (lf 42334217805837) (lf 734172510832263184) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458746027) (lf 981897981551394894) (lf 131404458746027) (lf 131404458746027)) (node (lf 7583965201) (lf 9372026940224896368670) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 1071933684510670860) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 954862087519248516) (lf 819744752848519196) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819292327) (lf 7526983229984559317008) (lf 12819292327) (lf 12819292327)) (node (lf 8120901705) (lf 9298059835337991585850) (lf 8120901705) (lf 8120901705)) (node (lf 140204578693311) (lf 8781397857995132813332) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 52228882915343) (lf 1080956280485314600) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107381) (lf 8043618169236979400728) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 738668412871671822) (lf 14967070935) (lf 14967070935)) (node (lf 3326245) (lf 93469494558756) (lf 3326245) (lf 3326245))) (node (node (lf 11879653541) (lf 1144021519816441908) (lf 11879653541) (lf 11879653541)) (node (lf 46734412161093) (lf 9297996768450533867548) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980222125) (lf 1318962) (lf 16980222125) (lf 16980222125)) (node (lf 3539285) (lf 127554758180906) (lf 3539285) (lf 3539285)))) (node (node (node (lf 25840603766799) (lf 954852740864573456) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703087) (lf 1144030866671910996) (lf 7583703087) (lf 7583703087)) (node (lf 185823505580115) (lf 8043618181331607306286) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775456441) (lf 6272631653468280750094) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1515673) (lf 1080971123422527516) (lf 1515673) (lf 1515673)) (node (lf 12416639157) (lf 7379400274593406222360) (lf 12416639157) (lf 12416639157)) (node (lf 67626341195859) (lf 9150566947541339553850) (lf 67626341195859) (lf 67626341195859)) (node (lf 2105593) (lf 115458653700116) (lf 2105593) (lf 2105593))) (node (node (lf 122608365592719) (lf 963864889196724268) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228309023) (lf 9298122867041077215256) (lf 4228309023) (lf 4228309023)) (node (lf 761889) (lf 882786899482673172) (lf 761889) (lf 761889)) (node (lf 3522863) (lf 1071946878650204196) (lf 3522863) (lf 3522863))) (node (node (lf 95669055742114) (lf 1135007172595253302) (lf 95669055742114) (lf 95669055742114)) (node (lf 44535120453701) (lf 9298122869240100470812) (lf 44535120453701) (lf 44535120453701)) (node (lf 139654084813006) (lf 1056838) (lf 139654084813006) (lf 139654084813006)) (node (lf 3514795) (lf 16509747250) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 11074117765) (lf 3277175) (lf 1108013059601662022) (lf 11074117765)) (node (lf 11879686309) (lf 918844288233209928) (lf 11879686309) (lf 11879686309)) (node (lf 14832738501) (lf 8043564129339985739806) (lf 14832738501) (lf 14832738501)) (node (lf 16846348531) (lf 1126015363751493665) (lf 16846348531) (lf 16846348531))) (node (node (lf 10035389090458612408332) (lf 878297595049787416) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 168228903354419) (lf 1144046259834699888) (lf 168228903354419) (lf 168228903354419)) (node (lf 14295916693) (lf 9298077846437966217268) (lf 14295916693) (lf 14295916693)) (node (lf 1144052860663316666) (lf 9224137726864941989902) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 119859250954395) (lf 927831144039825438) (lf 119859250954395) (lf 119859250954395)) (node (lf 67623924949035) (lf 8043492068447412797464) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869853) (lf 9371909873022863589454) (lf 6241869853) (lf 6241869853)) (node (lf 3227925) (lf 7748398207562563272730) (lf 3227925) (lf 3227925))) (node (node (lf 6641602578041397330052) (lf 963865988708352046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1056831) (lf 9297870667660967264284) (lf 1056831) (lf 1056831)) (node (lf 9445732885817342951584) (lf 1044925280483049505) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440961) (lf 11140644902) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13490135185) (lf 3473789) (lf 13490135185) (lf 13490135185)) (node (lf 91277957943850287122137102) (lf 954875284275494988) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065200782) (lf 9297996769550045495326) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 2023543) (lf 7231871351402665394188) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678521868309) (lf 1080953530968047640) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 846777897163456660) (lf 8855121781696298680336) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14967038163) (lf 7896134305132256542774) (lf 14967038163) (lf 14967038163)) (node (lf 2089087) (lf 8781596013080202592270) (lf 2089087) (lf 2089087))) (node (node (lf 121506572230797) (lf 837761900606865448) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126004372998013082) (lf 7822230218754297856024) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9298154428528259072156) (lf 9372081032898448162936) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3522845) (lf 1125984577425817626) (lf 3522845) (lf 3522845))) (node (node (lf 26940786663461) (lf 927848737702264884) (lf 26940786663461) (lf 26940786663461)) (node (lf 1548449) (lf 6863008536317934354460) (lf 1548449) (lf 1548449)) (node (lf 136904835670185) (lf 93463186325537) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440973) (lf 11408916522) (lf 3440973) (lf 3440973)))) (node (node (node (lf 112710479126669) (lf 774708755769425936) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403384938639) (lf 1135020366734786638) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 9150368779262130241576) (lf 14027448465) (lf 14027448465)) (node (lf 1117028513516011702) (lf 6124985643284297842702) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14429905055) (lf 900827138327379996) (lf 14429905055) (lf 14429905055)) (node (lf 1107989974287311014) (lf 9297870661063897497616) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384969) (lf 7822347331036307374138) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099734106334) (lf 8781415872393642328084) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960982613844549658) (lf 1144006675268616232) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12685058221) (lf 9298059816646293913624) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 1157532865903755278) (lf 14967038159) (lf 14967038159)) (node (lf 3522857) (lf 9224137738959569895460) (lf 3522857) (lf 3522857))) (node (node (lf 15637881001) (lf 918834390481076278) (lf 15637881001) (lf 15637881001)) (node (lf 117111747322053) (lf 9298059818845317169180) (lf 117111747322053) (lf 117111747322053)) (node (lf 138554572898476) (lf 130850541649970) (lf 138554572898476) (lf 138554572898476)) (node (lf 3473751) (lf 8781596028473365381162) (lf 3473751) (lf 3473751)))) (node (node (node (lf 5301854223) (lf 981891930814890000) (lf 5301854223) (lf 5301854223)) (node (lf 3288670225) (lf 1117010366271782998) (lf 3288670225) (lf 3288670225)) (node (lf 981902380739748034) (lf 9371846805035894243374) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16711884985) (lf 8781388847497343172622) (lf 16711884985) (lf 16711884985))) (node (node (lf 14563877013) (lf 1135014318951071772) (lf 14563877013) (lf 14563877013)) (node (lf 12416622761) (lf 7895909108658213191704) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844770185242) (lf 9150512912042392404040) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3350935) (lf 9224480003735157653524) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 1116999921515298860) (lf 270365) (lf 270365)) (node (lf 8523341855) (lf 9372026936926361485336) (lf 8523341855) (lf 8523341855)) (node (lf 663585) (lf 1157540562887917588) (lf 663585) (lf 663585)) (node (lf 3277107) (lf 127554355527716) (lf 3277107) (lf 3277107))) (node (node (lf 26941055131685) (lf 900822190994817082) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101532535098593321030) (lf 9371927859933582409756) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1974385) (lf 141303216980038) (lf 1974385) (lf 1974385)) (node (lf 3260771) (lf 13153910852) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 13221798021) (lf 3424633) (lf 130855977467986) (lf 13221798021)) (node (lf 11611185293) (lf 963880284506996808) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 7600869293167915466782) (lf 1695823) (lf 1695823)) (node (lf 16712098005) (lf 1157560359734657128) (lf 16712098005) (lf 16712098005))) (node (node (lf 14026940559) (lf 837759151089598488) (lf 14026940559) (lf 14026940559)) (node (lf 31339638579237) (lf 1144052854756982908) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832803989) (lf 9298113875234985246772) (lf 14832803989) (lf 14832803989)) (node (lf 1711438235534573660) (lf 8781532962685419290638) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 33537051025429) (lf 963859941058854942) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550600218) (lf 9371657641756916432920) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369933) (lf 9372062995410194464846) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 10335174682) (lf 3375385) (lf 3375385))) (node (node (lf 1368103) (lf 1116988376039227438) (lf 1368103) (lf 1368103)) (node (lf 466993) (lf 8043555121041219354652) (lf 466993) (lf 466993)) (node (lf 1597603) (lf 1157532867514368038) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 115459861659686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109961364504708) (lf 3383707) (lf 109961364504708) (lf 109961364504708)) (node (lf 131403519221931) (lf 1135019267223158860) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436465225) (lf 8043708244528061857822) (lf 5436465225) (lf 5436465225)) (node (lf 69826975031351) (lf 765688907164893196) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108525703317) (lf 1144003925751349272) (lf 117108525703317) (lf 117108525703317)) (node (lf 65425170161715) (lf 6862891436130552741904) (lf 65425170161715) (lf 65425170161715)) (node (lf 1777753) (lf 8855401025763917086774) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634616894) (lf 9076870019049658892302) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121508719730837) (lf 918826693899681832) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094124061) (lf 9371756720948718764056) (lf 4094124061) (lf 4094124061)) (node (lf 8523604059) (lf 765700456734605324) (lf 8523604059) (lf 8523604059)) (node (lf 3473695) (lf 135250265948186) (lf 3473695) (lf 3473695))) (node (node (lf 10920940896786848227366) (lf 981883685752750132) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 2105529) (lf 8043600157037493141532) (lf 2105529) (lf 2105529)) (node (lf 136355079848104) (lf 17248370730) (lf 136355079848104) (lf 136355079848104)) (node (lf 3457359) (lf 107763548586026) (lf 3457359) (lf 3457359)))) (node (node (node (lf 112711552966797) (lf 837759150552727568) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781442908838841073806) (lf 963886879429279828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948553) (lf 7896134297435675148328) (lf 16174948553) (lf 16174948553)) (node (lf 13872528070710259417144) (lf 8781316789903305113614) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 117659959279768) (lf 927848736091652124) (lf 117659959279768) (lf 117659959279768)) (node (lf 3825655833) (lf 9372080975723843518480) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 7896161328929044070458) (lf 16711885013) (lf 16711885013)) (node (lf 9445881518900173848766) (lf 9932521492) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12819095707) (lf 837764099630121004) (lf 12819095707) (lf 12819095707)) (node (lf 16980091053) (lf 9298077831044803428376) (lf 16980091053) (lf 16980091053)) (node (lf 14966972575) (lf 17248141326) (lf 14966972575) (lf 14966972575)) (node (lf 3326251) (lf 1071946878650040356) (lf 3326251) (lf 3326251))) (node (node (lf 58827026571307) (lf 954863187500105782) (lf 58827026571307) (lf 58827026571307)) (node (lf 918844288368394372) (lf 8043699236229295472668) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 69826572574767) (lf 17248583748) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391835) (lf 13153894450) (lf 3391835) (lf 3391835)))) (node (node (node (lf 113810124972175) (lf 1135014318145765392) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702697) (lf 1080983768276009050) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 9371765743541136310324) (lf 1744981) (lf 1744981)) (node (lf 69827377979451) (lf 91268994875406) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50029859676187) (lf 878294296917508126) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622825) (lf 9297861658262689251352) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356763) (lf 9298140907827865796680) (lf 138003676356763) (lf 138003676356763)) (node (lf 3514795) (lf 738675005982015514) (lf 3514795) (lf 3514795))) (node (node (lf 1319069) (lf 878300895061114926) (lf 1319069) (lf 1319069)) (node (lf 17114325179) (lf 6346391615862070296604) (lf 17114325179) (lf 17114325179)) (node (lf 1827025) (lf 738675003700289562) (lf 1827025) (lf 1827025)) (node (lf 3424565) (lf 9224317882944665042980) (lf 3424565) (lf 3424565))) (node (node (lf 11068316686594672508964) (lf 927843788759089210) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 15638012101) (lf 6862945487022662680606) (lf 15638012101) (lf 15638012101)) (node (lf 13577380161131920359472) (lf 15570108449) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3211625) (lf 135253084520516) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 1597573) (lf 3441009) (lf 14093533254) (lf 1597573)) (node (lf 11879686315) (lf 981891933633462330) (lf 11879686315) (lf 11879686315)) (node (lf 44535388872717) (lf 6862963501421172195358) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074417) (lf 17248927854) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113261375783055) (lf 734173610880778264) (lf 113261375783055) (lf 113261375783055)) (node (lf 16174686381) (lf 1135026965952036954) (lf 16174686381) (lf 16174686381)) (node (lf 102762089264516544363790356) (lf 7896107282434980642868) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204713140467) (lf 765690005334343694) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 102815008792731) (lf 810737553727979550) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576115755) (lf 6641539518842936737816) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126021967399051418) (lf 9298122895628379537484) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3375377) (lf 7231871359099246788634) (lf 3375377) (lf 3375377))) (node (node (lf 1400995) (lf 900827139535339566) (lf 1400995) (lf 1400995)) (node (lf 17114325167) (lf 7379409283991684235292) (lf 17114325167) (lf 17114325167)) (node (lf 2105565) (lf 1125984577425514522) (lf 2105565) (lf 2105565)) (node (lf 3391803) (lf 8781415882289246978086) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10268844165) (lf 3187075) (lf 135255903092846) (lf 10268844165)) (node (lf 26941189349391) (lf 1117002669690388552) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929432590) (lf 8043600158137004769310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16711852213) (lf 1157562559697469558) (lf 16711852213) (lf 16711852213))) (node (node (lf 7674638256168252850316) (lf 918841536568459288) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363464596172608667668) (lf 6346364587667236257808) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 65426781003847) (lf 9371927873127721943092) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599005) (lf 1071934784022298638) (lf 16980599005) (lf 16980599005))) (node (node (lf 85837127663781805736280084) (lf 1134996726899245086) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001528610987) (lf 6862972505321892069400) (lf 138001528610987) (lf 138001528610987)) (node (lf 16980353243) (lf 9150666042126304673878) (lf 16980353243) (lf 16980353243)) (node (lf 3277083) (lf 107762474844186) (lf 3277083) (lf 3277083))) (node (node (lf 1324087980348211239) (lf 837768497676632116) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564861) (lf 7379508363183486566428) (lf 1564861) (lf 1564861)) (node (lf 62129453998121) (lf 1157552658723962918) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342661) (lf 9224317884044176670758) (lf 3342661) (lf 3342661)))) (node (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 963883580894396494) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448785) (lf 9150566932148176764958) (lf 5436448785) (lf 5436448785)) (node (lf 136905775538359) (lf 882782497476739084) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 954848893111279748) (lf 783715955829489692) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12416639143) (lf 6641539514444890226704) (lf 12416639143) (lf 12416639143)) (node (lf 5973385289) (lf 9372062982216054931510) (lf 5973385289) (lf 5973385289)) (node (lf 140204578889919) (lf 90169885884436) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8117414157133615939724) (lf 963862690173468712) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 7600896311467144855576) (lf 4094009373) (lf 4094009373)) (node (lf 8523604047) (lf 1125988426924900364) (lf 8523604047) (lf 8523604047)) (node (lf 3227941) (lf 8781397866791225835556) (lf 3227941) (lf 3227941))) (node (node (lf 12416524455) (lf 1135006073083625524) (lf 12416524455) (lf 12416524455)) (node (lf 1614019) (lf 8043618171436002656284) (lf 1614019) (lf 1614019)) (node (lf 16980517069) (lf 1125993373518610465) (lf 16980517069) (lf 16980517069)) (node (lf 3342675) (lf 1107978974740922410) (lf 3342675) (lf 3342675)))) (node (node (node (lf 918828892453707908) (lf 918841536031588368) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719405) (lf 1135023665269669972) (lf 3288719405) (lf 3288719405)) (node (lf 50033618231379) (lf 9372080988917983051816) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130777) (lf 8559982882616152113166) (lf 16712130777) (lf 16712130777))) (node (node (lf 1261056277933719577) (lf 981874339434151964) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 3825541145) (lf 6641530511643681980440) (lf 3825541145) (lf 3825541145)) (node (lf 9150562459341049888920) (lf 9298122885732774887482) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056881) (lf 9932685332) (lf 1056881) (lf 1056881))) (node (node (lf 12819095695) (lf 927836092177694764) (lf 12819095695) (lf 12819095695)) (node (lf 4228341791) (lf 9298113859841822457880) (lf 4228341791) (lf 4228341791)) (node (lf 778273) (lf 1157562552718147598) (lf 778273) (lf 778273)) (node (lf 3522861) (lf 8560172045895129923620) (lf 3522861) (lf 3522861))) (node (node (lf 1342130966965370923) (lf 981891933365026870) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 5839069255) (lf 8043735265026314502172) (lf 5839069255) (lf 5839069255)) (node (lf 140203907735727) (lf 1126007667169984545) (lf 140203907735727) (lf 140203907735727)) (node (lf 3440993) (lf 14093533234) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1351813) (lf 3539313) (lf 16778215494) (lf 1351813)) (node (lf 12684992683) (lf 1135014320964337722) (lf 12684992683) (lf 12684992683)) (node (lf 12249052440094493409292) (lf 7895981169550786134046) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2023667) (lf 17249026170) (lf 2023667) (lf 2023667))) (node (node (lf 10035389081661512728588) (lf 774708756306296856) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8855234388183685070992) (lf 1135039058432458864) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564368595) (lf 7822338320538517733428) (lf 14564368595) (lf 14564368595)) (node (lf 140204578660539) (lf 7748398200965493506062) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 102265185861787) (lf 900827138461597726) (lf 102265185861787) (lf 102265185861787)) (node (lf 67624193450027) (lf 7600770210677578252312) (lf 67624193450027) (lf 67624193450027)) (node (lf 6241869909) (lf 8855401038958056620110) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 7231889373497756303386) (lf 3490065) (lf 3490065))) (node (node (lf 160532187643941) (lf 927848737299611694) (lf 160532187643941) (lf 160532187643941)) (node (lf 516153) (lf 8043492070646436053020) (lf 516153) (lf 516153)) (node (lf 1777825) (lf 882795691481792545) (lf 1777825) (lf 1777825)) (node (lf 3350935) (lf 882796791127900198) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490135173) (lf 3391869) (lf 13490135173) (lf 13490135173)) (node (lf 61026049810471) (lf 1144024269602144328) (lf 61026049810471) (lf 61026049810471)) (node (lf 122059751022734) (lf 8043618172535514284062) (lf 122059751022734) (lf 122059751022734)) (node (lf 136355683926196) (lf 693631311784656908) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 46732801155093) (lf 963859940656201752) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058213) (lf 7822104113566684741648) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415315) (lf 9297996782744185028662) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072797) (lf 130851414065166) (lf 2072797) (lf 2072797))) (node (node (lf 103914386186389) (lf 783718705078321192) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126004373065261226) (lf 6862999526919656341528) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832803997) (lf 9372081016405773746266) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 945840589646643226) (lf 3440925) (lf 3440925))) (node (node (lf 100066833784994) (lf 918833290969448500) (lf 100066833784994) (lf 100066833784994)) (node (lf 2105535) (lf 8043591149838238384156) (lf 2105535) (lf 2105535)) (node (lf 136905372803273) (lf 93461844148257) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490121) (lf 9224443984833743274022) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1206988891270283277) (lf 734173610343907344) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 131403384971407) (lf 1080977171206242382) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448525) (lf 9372080983420424912926) (lf 14027448525) (lf 14027448525)) (node (lf 140204310192311) (lf 115458116829196) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12282224793) (lf 837759151358033948) (lf 12282224793) (lf 12282224793)) (node (lf 135802505322663) (lf 7822131135164449013776) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 7822338323837052616762) (lf 5973286937) (lf 5973286937)) (node (lf 140204310388959) (lf 765693303869227028) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 52231030431771) (lf 1116985077504344104) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107373) (lf 7822320290746845429784) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 1157516373229092878) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 7748398213060121411620) (lf 3211559) (lf 3211559))) (node (node (lf 12416524453) (lf 837769597188259894) (lf 12416524453) (lf 12416524453)) (node (lf 178125984563269) (lf 9371783744745506291740) (lf 178125984563269) (lf 178125984563269)) (node (lf 16913400012) (lf 2105394) (lf 16913400012) (lf 16913400012)) (node (lf 3359063) (lf 130853293113386) (lf 3359063) (lf 3359063)))) (node (node (node (lf 43432789811215) (lf 963859940119330832) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288703017) (lf 981902377450422358) (lf 3288703017) (lf 3288703017)) (node (lf 185823505596499) (lf 7600959373956556062766) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775325369) (lf 7231862345302922264590) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1777817) (lf 1116982328255512604) (lf 1777817) (lf 1777817)) (node (lf 12416639145) (lf 7526974227183351070744) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694811) (lf 9298140900131284402234) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105585) (lf 135249863294996) (lf 2105585) (lf 2105585))) (node (node (lf 8191210140627843104910) (lf 981879287706239020) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341879) (lf 9371909843336049639448) (lf 8523341879) (lf 8523341879)) (node (lf 729169) (lf 81368558346260) (lf 729169) (lf 729169)) (node (lf 3162419) (lf 1107975676206039076) (lf 3162419) (lf 3162419))) (node (node (lf 102266125508770) (lf 1135014320695902262) (lf 102266125508770) (lf 102266125508770)) (node (lf 48933166964805) (lf 8855419025868775440412) (lf 48933166964805) (lf 48933166964805)) (node (lf 139654084812974) (lf 2105414) (lf 139654084812974) (lf 139654084812974)) (node (lf 3539297) (lf 16778215474) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 13221601413) (lf 3309943) (lf 1108016358136594502) (lf 13221601413)) (node (lf 11879686285) (lf 927851485340483656) (lf 11879686285) (lf 11879686285)) (node (lf 13758931085) (lf 6862999530218191224862) (lf 13758931085) (lf 13758931085)) (node (lf 16577880275) (lf 1157562557281550418) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956877) (lf 810737553325326360) (lf 9731956877) (lf 9731956877)) (node (lf 168229171789875) (lf 1135043456478969976) (lf 168229171789875) (lf 168229171789875)) (node (lf 14564368581) (lf 9371864822732938641460) (lf 14564368581) (lf 14564368581)) (node (lf 1135045111048782010) (lf 9529868302) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 119859250970779) (lf 927848736225869854) (lf 119859250970779) (lf 119859250970779)) (node (lf 67623924949019) (lf 8855148807692109463576) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241820749) (lf 9298140911126400680014) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 9224137733462011756570) (lf 3277077) (lf 3277077))) (node (node (lf 774711505958748292) (lf 981880387217866798) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 499769) (lf 9371657643955939688476) (lf 499769) (lf 499769)) (node (lf 2900074) (lf 1125990074983677985) (lf 2900074) (lf 2900074)) (node (lf 3473729) (lf 945847186716409894) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13490266257) (lf 3506557) (lf 13490266257) (lf 13490266257)) (node (lf 91277957943849737030778894) (lf 981896879892283468) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130856783569038) (lf 9371783745845017919518) (lf 130856783569038) (lf 130856783569038)) (node (lf 69827109511255) (lf 91268860657676) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1243039680132481045) (lf 1116982327987077144) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1499191) (lf 9150269686876188377104) (lf 1499191) (lf 1499191)) (node (lf 16577650899) (lf 9150512902146787754038) (lf 16577650899) (lf 16577650899)) (node (lf 69827243729007) (lf 9224317870850037137422) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 121508719730843) (lf 878304193193394216) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 7896017195049270280216) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 88520082333708) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 115459056353306) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174565) (lf 954862087988478004) (lf 31338833174565) (lf 31338833174565)) (node (lf 2105533) (lf 7379517370382741323804) (lf 2105533) (lf 2105533)) (node (lf 136355549880520) (lf 141298653249578) (lf 136355549880520) (lf 136355549880520)) (node (lf 3457357) (lf 945849385739501610) (lf 3457357) (lf 3457357)))) (node (node (node (lf 112711552868493) (lf 783715955024183312) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458745999) (lf 1135020368882270286) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432137) (lf 9371765736944066543656) (lf 14027432137) (lf 14027432137)) (node (lf 1144050111280234678) (lf 6272559595874242691086) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12215107736) (lf 918823944650850332) (lf 12215107736) (lf 12215107736)) (node (lf 1515577) (lf 8043618164838932889616) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 8043708259921224646714) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099734106302) (lf 9076563777573532024852) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 86441664369572614550798350) (lf 783720904101576748) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685058205) (lf 9371846792941266337816) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 141296774201358) (lf 17114587351) (lf 17114587351)) (node (lf 3244331) (lf 90164651507748) (lf 3244331) (lf 3244331))) (node (node (lf 8560118009301034123428) (lf 918841538581725238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111747289221) (lf 9371846795140289593372) (lf 117111747289221) (lf 117111747289221)) (node (lf 16913105068) (lf 141303216980018) (lf 16913105068) (lf 16913105068)) (node (lf 3490135) (lf 9224317886243199926314) (lf 3490135) (lf 3490135)))) (node (node (node (lf 5301985295) (lf 1080953530431176720) (lf 5301985295) (lf 5301985295)) (node (lf 7583703081) (lf 1135024764781297750) (lf 7583703081) (lf 7583703081)) (node (lf 1089988771796639938) (lf 7896134300734210031662) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9445854497302006923448) (lf 747675606824828942) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14564139161) (lf 1144003926019784732) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 8043483061248158040088) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139035) (lf 9371873840927309676616) (lf 138003542139035) (lf 138003542139035)) (node (lf 3416479) (lf 6272631660065350516762) (lf 3416479) (lf 3416479))) (node (node (lf 270361) (lf 1135001675037114412) (lf 270361) (lf 270361)) (node (lf 12819325111) (lf 9372062965723380514840) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 1044916484390002708) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309875) (lf 130852890460196) (lf 3309875) (lf 3309875))) (node (node (lf 33538124898341) (lf 900827140340645946) (lf 33538124898341) (lf 33538124898341)) (node (lf 12101532535098593321028) (lf 9372026939125384740892) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 13577380161132323209264) (lf 141303753916486) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3309923) (lf 1107993268392083524) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 319503) (lf 3449251) (lf 135254024044626) (lf 319503)) (node (lf 12684992653) (lf 981894680869027912) (lf 12684992653) (lf 12684992653)) (node (lf 61028197523471) (lf 7822230222052832739358) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980533461) (lf 1157562558757945448) (lf 16980533461) (lf 16980533461))) (node (node (lf 114910844559503) (lf 878304192119652376) (lf 114910844559503) (lf 114910844559503)) (node (lf 33538661834789) (lf 1144052856904466556) (lf 33538661834789) (lf 33538661834789)) (node (lf 14295802005) (lf 9371900851529957670964) (lf 14295802005) (lf 14295802005)) (node (lf 1711438235534573628) (lf 9076680867865308987406) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 51129237069845) (lf 981874339568369694) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399583387) (lf 6862945483724127797272) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241755165) (lf 9298122900026426048596) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 945840589646479386) (lf 3408153) (lf 3408153))) (node (node (lf 30239724216359) (lf 1135002774548742190) (lf 30239724216359) (lf 30239724216359)) (node (lf 466977) (lf 9297933718055750565916) (lf 466977) (lf 466977)) (node (lf 16241934498) (lf 141298384814118) (lf 16241934498) (lf 16241934498)) (node (lf 3178821) (lf 127554489745446) (lf 3178821) (lf 3178821)))) (node (node (node (lf 109962438246532) (lf 3408255) (lf 109962438246532) (lf 109962438246532)) (node (lf 97318524477583) (lf 1135019269370642508) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965263) (lf 8043735266125826129950) (lf 7583965263) (lf 7583965263)) (node (lf 1684415537923154006) (lf 9224137725765430362124) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 117110136316053) (lf 734173611149213724) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633258023) (lf 8043483056850111528976) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401685) (lf 9298122883533751631926) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186097745982) (lf 9224443971639603740686) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 121508719730829) (lf 918841537642201128) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107771) (lf 7822239225953552613400) (lf 8389107771) (lf 8389107771)) (node (lf 6376087583) (lf 882782497342234636) (lf 6376087583) (lf 6376087583)) (node (lf 3490079) (lf 137449289236506) (lf 3490079) (lf 3490079))) (node (node (lf 10920940896786848227364) (lf 981891933230809140) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1450145) (lf 9297978754052024352796) (lf 1450145) (lf 1450145)) (node (lf 1117024664621220008) (lf 945849385739436065) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3162451) (lf 8560172049193664806954) (lf 3162451) (lf 3162451)))) (node (node (node (lf 774704907479523460) (lf 878304191582781456) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959783715651726) (lf 981901277938794580) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027399313) (lf 8855364989270316662824) (lf 14027399313) (lf 14027399313)) (node (lf 13872528070710259286072) (lf 9224038647673139658766) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14362787998) (lf 954852741669879836) (lf 14362787998) (lf 14362787998)) (node (lf 8120639543) (lf 5829873772398985314328) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 8043735281518988918842) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 945837291111596052) (lf 2105473) (lf 2105473))) (node (node (lf 14966579355) (lf 878304193461829676) (lf 14966579355) (lf 14966579355)) (node (lf 16980091037) (lf 9371864807339775852568) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 1157552657113350158) (lf 17114587295) (lf 17114587295)) (node (lf 3391789) (lf 1107975676205875236) (lf 3391789) (lf 3391789))) (node (node (lf 58827831877675) (lf 954870335600754742) (lf 58827831877675) (lf 58827831877675)) (node (lf 954873085387358340) (lf 9298077833243826683932) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129856700463) (lf 945863679390810145) (lf 62129856700463) (lf 62129856700463)) (node (lf 3440987) (lf 1044942872669356082) (lf 3440987) (lf 3440987)))) (node (node (node (lf 113811198713999) (lf 1144003925214478352) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702673) (lf 1080983770423492698) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369477) (lf 7527109350565335220276) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727731871803) (lf 8560036925811680657422) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738724379) (lf 774708756708950046) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622809) (lf 9371648634557661675544) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855771) (lf 9371927884122838220872) (lf 138003407855771) (lf 138003407855771)) (node (lf 3547567) (lf 90170288537626) (lf 3547567) (lf 3547567))) (node (node (lf 1319065) (lf 819750800632234030) (lf 1319065) (lf 1319065)) (node (lf 12819292335) (lf 6420178592157042720796) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 84671052791834) (lf 2105567) (lf 2105567)) (node (lf 3506485) (lf 9224443983734231646244) (lf 3506485) (lf 3506485))) (node (node (lf 11068316686594672508940) (lf 954865386523361338) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 15638077641) (lf 7379454321087469649950) (lf 15638077641) (lf 15638077641)) (node (lf 16175194345) (lf 15570313320) (lf 16175194345) (lf 16175194345)) (node (lf 3244399) (lf 137452107808836) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 13020446852) (lf 3457393) (lf 15570108486) (lf 13020446852)) (node (lf 95119232770189) (lf 1080966176089964602) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458639373) (lf 7379472335485979164702) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175145169) (lf 16509747233) (lf 16175145169) (lf 16175145169))) (node (node (lf 113261375897743) (lf 878288798956634136) (lf 113261375897743) (lf 113261375897743)) (node (lf 11879653521) (lf 1144034163059310682) (lf 11879653521) (lf 11879653521)) (node (lf 12544200349672429731860) (lf 8043681235024925491252) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204713140443) (lf 7231889366900686536718) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 120407194837147) (lf 837759151492251678) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576115739) (lf 6862900447727854010392) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126020867820241050) (lf 9298140910026889052236) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3408145) (lf 91269800181786) (lf 3408145) (lf 3408145))) (node (node (lf 1351717) (lf 918829992434565166) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 7526983236581629083676) (lf 17114325151) (lf 17114325151)) (node (lf 1810593) (lf 1125984577896005658) (lf 1810593) (lf 1810593)) (node (lf 3473723) (lf 9224137740059081523238) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11342585989) (lf 3219847) (lf 137454926381166) (lf 11342585989)) (node (lf 26941189316623) (lf 1135017068199903304) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 7379535385880762466334) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980287669) (lf 639588117598289932) (lf 16980287669) (lf 16980287669))) (node (node (lf 1220629) (lf 927831143637172248) (lf 1220629) (lf 1220629)) (node (lf 12416622757) (lf 6420151563962208682000) (lf 12416622757) (lf 12416622757)) (node (lf 12617996333166656897094) (lf 9372080995515052818484) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 16980598973) (lf 1107963581578133518) (lf 16980598973) (lf 16980598973))) (node (node (lf 85837127663781805736280076) (lf 1135014319085289502) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001528610971) (lf 7379481339386699038744) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853149) (lf 9372026971011221946454) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 9076680874462378754074) (lf 3293467) (lf 3293467))) (node (node (lf 100617059377319) (lf 878304193998700596) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564857) (lf 7527082315773431414812) (lf 1564857) (lf 1564857)) (node (lf 66527500509225) (lf 1157555957258895398) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375433) (lf 8781695105466144456742) (lf 3375433) (lf 3375433)))) (node (node (node (lf 42333143965709) (lf 734170311808974864) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 963883583041880142) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965257) (lf 9298140884738121613342) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672215) (lf 9395814412) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 954862087519273109) (lf 810737553593761820) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 135802102669479) (lf 6862900443329807499280) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 9372080996614564446262) (lf 8120901717) (lf 8120901717)) (node (lf 140204578824415) (lf 7748371182666264117268) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8117414157133615890572) (lf 981877088682983464) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 7822257240352062128152) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 725160913396727822) (lf 6375989279) (lf 6375989279)) (node (lf 3260709) (lf 765702099962249252) (lf 3260709) (lf 3260709))) (node (node (lf 128105521160359) (lf 1135014320561684532) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728707) (lf 8855274910680699322396) (lf 1728707) (lf 1728707)) (node (lf 16980517037) (lf 1125993376136511530) (lf 16980517037) (lf 16980517037)) (node (lf 3391829) (lf 1125993373518839850) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1171471) (lf 927831143100301328) (lf 1171471) (lf 1171471)) (node (lf 3288719401) (lf 1135023667417153620) (lf 3288719401) (lf 3288719401)) (node (lf 1522266157846528083) (lf 8043618180232095678508) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16712130745) (lf 9224065669270903930894) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330573028833030774804) (lf 981891931620196380) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8120639529) (lf 6715317487938654404632) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 9371909862027747311674) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 1071938082557181972) (lf 2105599) (lf 2105599))) (node (node (lf 14966579343) (lf 954857689941966892) (lf 14966579343) (lf 14966579343)) (node (lf 8523341883) (lf 9371900836136794882072) (lf 8523341883) (lf 8523341883)) (node (lf 761945) (lf 738671705165406228) (lf 761945) (lf 761945)) (node (lf 3457327) (lf 11006427172) (lf 3457327) (lf 3457327))) (node (node (lf 102816082665643) (lf 1080963977066709046) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839118407) (lf 9298113862040845713436) (lf 5839118407) (lf 5839118407)) (node (lf 132507191861423) (lf 573473) (lf 132507191861423) (lf 132507191861423)) (node (lf 3473761) (lf 15570108466) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1613957) (lf 3211639) (lf 1108000964973576262) (lf 1613957)) (node (lf 11611234445) (lf 1144016570873266234) (lf 11611234445) (lf 11611234445)) (node (lf 14027432133) (lf 8043555122140730982430) (lf 14027432133) (lf 14027432133)) (node (lf 2056435) (lf 1157552661676752978) (lf 2056435) (lf 2056435))) (node (node (lf 82209907429036952849072140) (lf 878296495538143256) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 32439284441139) (lf 1135039060579942512) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832804051) (lf 7896125296833490157620) (lf 14832804051) (lf 14832804051)) (node (lf 1144052860663513306) (lf 8560054940210190172174) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 119857371906203) (lf 918823944785068062) (lf 119857371906203) (lf 119857371906203)) (node (lf 67624193450011) (lf 7822131139562495524888) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869901) (lf 9150548944137946316878) (lf 6241869901) (lf 6241869901)) (node (lf 3522833) (lf 765696603746287642) (lf 3522833) (lf 3522833))) (node (node (lf 160532187676709) (lf 954858789453594670) (lf 160532187676709) (lf 160532187676709)) (node (lf 516145) (lf 8855148809891132719132) (lf 516145) (lf 516145)) (node (lf 2105553) (lf 90164651393057) (lf 2105553) (lf 2105553)) (node (lf 3375425) (lf 107763280150566) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13490266245) (lf 3416479) (lf 13490266245) (lf 13490266245)) (node (lf 61026049810447) (lf 927853684363739212) (lf 61026049810447) (lf 61026049810447)) (node (lf 130855844044942) (lf 8855274911780210950174) (lf 130855844044942) (lf 130855844044942)) (node (lf 138554707181748) (lf 9224065668171392303116) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 46732801187861) (lf 981874339165716504) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058197) (lf 7895891089861657165840) (lf 12685058197) (lf 12685058197)) (node (lf 14564384979) (lf 9371846809433940754486) (lf 14564384979) (lf 14564384979)) (node (lf 2072765) (lf 135249460641806) (lf 2072765) (lf 2072765))) (node (node (lf 121506572230805) (lf 810740302842593320) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004373065261210) (lf 7379508360984463310872) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832738461) (lf 9372063014101892137072) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 1071941381092065306) (lf 3473693) (lf 3473693))) (node (node (lf 100067236438178) (lf 918841538447507508) (lf 100067236438178) (lf 100067236438178)) (node (lf 1548473) (lf 9297969746852769595420) (lf 1548473) (lf 1548473)) (node (lf 136905372803241) (lf 882798990016725025) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539273) (lf 882798990016790570) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1207006483456327693) (lf 878288798419763216) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 105015105872015) (lf 1117005968225271886) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 7379481348182792060968) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371822294) (lf 135249326424076) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 14429708441) (lf 878304192388087836) (lf 14429708441) (lf 14429708441)) (node (lf 16577454263) (lf 7895918111459421437968) (lf 16577454263) (lf 16577454263)) (node (lf 8120901657) (lf 8043699252721969889338) (lf 8120901657) (lf 8120901657)) (node (lf 140204310388927) (lf 93468420816916) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10551816850933027127310) (lf 1116999921246863400) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12685107357) (lf 7896107267041817853976) (lf 12685107357) (lf 12685107357)) (node (lf 17114587355) (lf 141296774037518) (lf 17114587355) (lf 17114587355)) (node (lf 3408169) (lf 8781415881189735350308) (lf 3408169) (lf 3408169))) (node (node (lf 15637749925) (lf 900819991971561526) (lf 15637749925) (lf 15637749925)) (node (lf 178126521434181) (lf 7822320292945868685340) (lf 178126521434181) (lf 178126521434181)) (node (lf 16913399980) (lf 127550328553505) (lf 16913399980) (lf 16913399980)) (node (lf 3408215) (lf 135251339690026) (lf 3408215) (lf 3408215)))) (node (node (node (lf 43433863553039) (lf 963877532305375248) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288702993) (lf 981902379597906006) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 8855337970971087274030) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712016089) (lf 738668408912248846) (lf 16712016089) (lf 16712016089))) (node (node (lf 14564139161) (lf 1116999920441557020) (lf 14564139161) (lf 14564139161)) (node (lf 12416639129) (lf 7600761203478323494936) (lf 12416639129) (lf 12416639129)) (node (lf 12765696389844770185298) (lf 9371927876426256826426) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3187075) (lf 137448886583316) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 981891932693938220) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 9298140881439586730008) (lf 4228243487) (lf 4228243487)) (node (lf 729121) (lf 141297176854548) (lf 729121) (lf 729121)) (node (lf 3195187) (lf 1125990074983956516) (lf 3195187) (lf 3195187))) (node (node (lf 102266259726498) (lf 1144014371850010678) (lf 102266259726498) (lf 102266259726498)) (node (lf 57729259987013) (lf 9150566931048665137180) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957436039342) (lf 127550328717345) (lf 131957436039342) (lf 131957436039342)) (node (lf 3162467) (lf 1126015363751493682) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 11074183301) (lf 3375481) (lf 1126035154961088582) (lf 11074183301)) (node (lf 103915460010125) (lf 927851487487967304) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738445) (lf 7379508364282998194206) (lf 14832738445) (lf 14832738445)) (node (lf 16846315731) (lf 1157555961688080488) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697059469) (lf 878300893584719896) (lf 114908697059469) (lf 114908697059469)) (node (lf 168229171806259) (lf 1135043458626453624) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564368533) (lf 7822347327737772490804) (lf 14564368533) (lf 14564368533)) (node (lf 1144052310303523002) (lf 1071934784022134798) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1286173) (lf 954852741804097566) (lf 1286173) (lf 1286173)) (node (lf 67623924883483) (lf 9150296712871999160344) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369941) (lf 9371927887421373104206) (lf 8389369941) (lf 8389369941)) (node (lf 3293461) (lf 882790193923768346) (lf 3293461) (lf 3293461))) (node (node (lf 810740302977712260) (lf 981891932828155950) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 499761) (lf 8043537106642709839900) (lf 499761) (lf 499761)) (node (lf 1990851) (lf 765703198936973345) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 1071947978161831974) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13490266265) (lf 3539325) (lf 13490266265) (lf 13490266265)) (node (lf 97318524510375) (lf 981896882039767116) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 8043681222930297585694) (lf 1712209) (lf 1712209)) (node (lf 69827109511223) (lf 7748380185467472363532) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1243039680132513813) (lf 1134996726496591896) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 31339772796967) (lf 9297843639466133225488) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577716439) (lf 9298113876334496874550) (lf 16577716439) (lf 16577716439)) (node (lf 69826975227999) (lf 8781695092272004923406) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 103914386137229) (lf 900812295390167080) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124085) (lf 8043591147639215128600) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 137449759055994) (lf 6376087639) (lf 6376087639)) (node (lf 3408159) (lf 127553684439066) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241189) (lf 954870335466537012) (lf 57727112241189) (lf 57727112241189)) (node (lf 1515697) (lf 7527091322972686172188) (lf 1515697) (lf 1515697)) (node (lf 136355549880488) (lf 11408850977) (lf 136355549880488) (lf 136355549880488)) (node (lf 3490125) (lf 1071950177184923690) (lf 3490125) (lf 3490125)))) (node (node (node (lf 95118293049477) (lf 810737552788455440) (lf 95118293049477) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 1144027565989544014) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948557) (lf 7600959370658021179432) (lf 16174948557) (lf 16174948557)) (node (lf 2039929) (lf 666610814874189838) (lf 2039929) (lf 2039929))) (node (node (lf 14362591384) (lf 918841536836894748) (lf 14362591384) (lf 14362591384)) (node (lf 3825655861) (lf 9298113855443775946768) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 9298086856935755857978) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099733975230) (lf 9224137730163476873236) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613844549646) (lf 810742501865848876) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 16980091061) (lf 7822338305145354944536) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 9529729038) (lf 14967038111) (lf 14967038111)) (node (lf 3260715) (lf 11006263332) (lf 3260715) (lf 3260715))) (node (node (lf 1400875) (lf 927841589735833654) (lf 1400875) (lf 1400875)) (node (lf 954875284611965122) (lf 7822338307344378200092) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1957999) (lf 137447141163041) (lf 1957999) (lf 1957999)) (node (lf 3539287) (lf 8781695107665167712298) (lf 3539287) (lf 3539287)))) (node (node (node (lf 43433863667727) (lf 1116982327450206224) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703057) (lf 1135024766928781398) (lf 7583703057) (lf 7583703057)) (node (lf 1089990970819895490) (lf 9150666020136072118318) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 2056315) (lf 7231871352502177021966) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 1144021518205829148) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 8855139800492854706200) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356819) (lf 9298113886230101524552) (lf 138003676356819) (lf 138003676356819)) (node (lf 3449251) (lf 738675004639838234) (lf 3449251) (lf 3449251))) (node (node (lf 270353) (lf 1144008874291871788) (lf 270353) (lf 270353)) (node (lf 12819325103) (lf 9372080980121890029592) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 1157552657516003348) (lf 1827037) (lf 1827037)) (node (lf 3326259) (lf 135250937036836) (lf 3326259) (lf 3326259))) (node (node (lf 24741897609229) (lf 918836589504331834) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399365) (lf 9372080982320913285148) (lf 14027399365) (lf 14027399365)) (node (lf 13577380161132323012656) (lf 141304022384710) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3342691) (lf 115461874925636) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 581647) (lf 3473785) (lf 137453047332946) (lf 581647)) (node (lf 6936768500368374268044) (lf 981894683016511560) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61029271330831) (lf 7896017198347805163550) (lf 61029271330831) (lf 61029271330831)) (node (lf 16309199029) (lf 1157560360137310318) (lf 16309199029) (lf 16309199029))) (node (node (lf 11879456909) (lf 900809545872900120) (lf 11879456909) (lf 11879456909)) (node (lf 29140480991253) (lf 5756068777307456864272) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117540287063797563540) (lf 8043744285419708792884) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020102025499227422780) (lf 9530032142) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 33537051025421) (lf 981891931754414110) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001394393259) (lf 7379472332187444281368) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369885) (lf 9372081013107238862932) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 1107970178647736346) (lf 3424537) (lf 3424537))) (node (node (lf 3154452519) (lf 1135014320159031342) (lf 3154452519) (lf 3154452519)) (node (lf 1056825) (lf 8043564128240474112028) (lf 1056825) (lf 1056825)) (node (lf 1908841) (lf 11141390374) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 130853024677926) (lf 3195205) (lf 3195205)))) (node (node (node (lf 109962438312068) (lf 3441023) (lf 109962438312068) (lf 109962438312068)) (node (lf 131403519221927) (lf 1144026466477916236) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465169) (lf 9298113863140357341214) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537923153974) (lf 76970511974412) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 117108525670533) (lf 878288799225069596) (lf 117108525670533) (lf 117108525670533)) (node (lf 65425170161703) (lf 6198817656675055681552) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973401673) (lf 9298140897932261146678) (lf 5973401673) (lf 5973401673)) (node (lf 115457138711701987074490430) (lf 84672327663636) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 6936696433977169445004) (lf 927833893154439208) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094074925) (lf 9371765728147973521432) (lf 4094074925) (lf 4094074925)) (node (lf 6376054863) (lf 76970511835148) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 9224317877447106904090) (lf 3522847) (lf 3522847))) (node (node (lf 11342766245) (lf 1080962877555081268) (lf 11342766245) (lf 11342766245)) (node (lf 2105521) (lf 9371765730346996776988) (lf 2105521) (lf 2105521)) (node (lf 8255299691) (lf 1044928579017981985) (lf 8255299691) (lf 8255299691)) (node (lf 3227987) (lf 8781532978078582079530) (lf 3227987) (lf 3227987)))) (node (node (node (lf 918820095555379332) (lf 900809545336029200) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8781505959783715618958) (lf 981901280086278228) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948497) (lf 9150512894450206359592) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445145505848) (lf 6272586617472006963214) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1253401) (lf 954870333855924252) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 6198808653873847435288) (lf 3825639465) (lf 3825639465)) (node (lf 16711885001) (lf 9298113878533520130106) (lf 16711885001) (lf 16711885001)) (node (lf 1056895) (lf 1107966880112853012) (lf 1056895) (lf 1056895))) (node (node (lf 105014032031887) (lf 900814494413422636) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 7896134288639582126104) (lf 1564735) (lf 1564735)) (node (lf 9371950412022486253726) (lf 1071934785297694734) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3440941) (lf 1125990074983792676) (lf 3440941) (lf 3440941))) (node (node (lf 1342104577880981547) (lf 963870386754863158) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 954875284410613892) (lf 9371864809538799108124) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438094895) (lf 945863682545041476) (lf 69826438094895) (lf 69826438094895)) (node (lf 3318163) (lf 1126007667169984562) (lf 3318163) (lf 3318163)))) (node (node (node (lf 113811198828687) (lf 1144021517400522768) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686383) (lf 1117012565295038554) (lf 16174686383) (lf 16174686383)) (node (lf 46734814781461) (lf 7896044232040197341236) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243499579) (lf 8781397854696597929998) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50031738740763) (lf 878296495940796446) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 6198817661073102192664) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051474) (lf 9372026963314640552008) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3358983) (lf 7748371185964799000602) (lf 3358983) (lf 3358983))) (node (node (lf 1319057) (lf 837765199141748782) (lf 1319057) (lf 1319057)) (node (lf 12819292319) (lf 6641539521041959993372) (lf 12819292319) (lf 12819292319)) (node (lf 1826977) (lf 84671052955674) (lf 1826977) (lf 1826977)) (node (lf 3359031) (lf 7231889380094826070054) (lf 3359031) (lf 3359031))) (node (node (lf 11068316686594672459788) (lf 954870335869190202) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 15638143177) (lf 7600815249972386922526) (lf 15638143177) (lf 15638143177)) (node (lf 16175194321) (lf 17248878696) (lf 16175194321) (lf 16175194321)) (node (lf 3285391) (lf 9076743947946906239044) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 1155205) (lf 3482023) (lf 15972810822) (lf 1155205)) (node (lf 11611234469) (lf 1116994973108994106) (lf 11611234469) (lf 11611234469)) (node (lf 1495245659191222340) (lf 7527046288075924013086) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 16175145137) (lf 16509837430) (lf 16175145137) (lf 16175145137))) (node (node (lf 1187857) (lf 756694357796782104) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 1144034165206794330) (lf 16174686377) (lf 16174686377)) (node (lf 12544200348022960848916) (lf 9298059832039456702516) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204713140411) (lf 765690006676520974) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 120409073885339) (lf 878304192522305566) (lf 120409073885339) (lf 120409073885339)) (node (lf 67624193450035) (lf 7379409281792660979736) (lf 67624193450035) (lf 67624193450035)) (node (lf 1126021967331868826) (lf 9372081008709192351820) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3440913) (lf 7748380193164053757978) (lf 3440913) (lf 3440913))) (node (node (lf 29140078370853) (lf 918841538044854318) (lf 29140078370853) (lf 29140078370853)) (node (lf 9371806279240076607646) (lf 7600770212876601507868) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1777873) (lf 765702099425329185) (lf 1777873) (lf 1777873)) (node (lf 3506491) (lf 11140481062) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13490069637) (lf 3244411) (lf 137455463252086) (lf 13490069637)) (node (lf 34637770743847) (lf 1135017070347386952) (lf 34637770743847) (lf 34637770743847)) (node (lf 131406606491791) (lf 7527109338470707314718) (lf 131406606491791) (lf 131406606491791)) (node (lf 138555110080724) (lf 78074720927756) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 29139004497941) (lf 927848735823216664) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622741) (lf 6641512492847125954576) (lf 12416622741) (lf 12416622741)) (node (lf 12618104422856315822162) (lf 7822257256844736544822) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16980598973) (lf 115458251046926) (lf 16980598973) (lf 16980598973))) (node (node (lf 85837127663781805736230924) (lf 1144003926154002462) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001260044443) (lf 7527055291976643887128) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832804045) (lf 9372081014206750490710) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 9224254827052323602458) (lf 3375389) (lf 3375389))) (node (node (lf 819750800968704162) (lf 900818892459933748) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1564849) (lf 7822230220953321111580) (lf 1564849) (lf 1564849)) (node (lf 1621357445551554600) (lf 1125991174495322145) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3424585) (lf 9076843010646034153510) (lf 3424585) (lf 3424585)))) (node (node (node (lf 42334217707533) (lf 878285499884830736) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105904783) (lf 981897979403911246) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436416017) (lf 9371927861033094037534) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672183) (lf 945832893065248780) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 954862087250813060) (lf 878300893853155356) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16577405111) (lf 7379409277394614468624) (lf 16577405111) (lf 16577405111)) (node (lf 5973385241) (lf 7822320309438543102010) (lf 5973385241) (lf 5973385241)) (node (lf 140204578824383) (lf 91269397528596) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1302559) (lf 981891932425502760) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 7896044216647034552344) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 738678859104550926) (lf 8523603999) (lf 8523603999)) (node (lf 3309861) (lf 765702101304426532) (lf 3309861) (lf 3309861))) (node (node (lf 15637749927) (lf 1144013272338382900) (lf 15637749927) (lf 15637749927)) (node (lf 1613893) (lf 9150422815860589019164) (lf 1613893) (lf 1613893)) (node (lf 16174915757) (lf 17247551538) (lf 16174915757) (lf 16174915757)) (node (lf 3424597) (lf 115460130095146) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2080514063) (lf 927848735286345744) (lf 2080514063) (lf 2080514063)) (node (lf 3288719377) (lf 1144030864524427348) (lf 3288719377) (lf 3288719377)) (node (lf 185823237144659) (lf 7822257252446690033710) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775456473) (lf 6125057700878335901710) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1253525) (lf 1080953531236483100) (lf 1253525) (lf 1253525)) (node (lf 8120639513) (lf 6862891440528599253016) (lf 8120639513) (lf 8120639513)) (node (lf 51133398278171) (lf 8855419042361449857082) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105597) (lf 1125981278890934292) (lf 2105597) (lf 2105597))) (node (node (lf 14966841503) (lf 954870334929666092) (lf 14966841503) (lf 14966841503)) (node (lf 4228309039) (lf 8043744270026546003992) (lf 4228309039) (lf 4228309039)) (node (lf 761937) (lf 765693303332282388) (lf 761937) (lf 761937)) (node (lf 3506479) (lf 945846087204782116) (lf 3506479) (lf 3506479))) (node (node (lf 837765199746654370) (lf 1116992774085738550) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1646665) (lf 9371900838335818137628) (lf 1646665) (lf 1646665)) (node (lf 140203773255855) (lf 1318982) (lf 140203773255855) (lf 140203773255855)) (node (lf 3490145) (lf 15972810802) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 10000375941) (lf 3252619) (lf 1071984262045827142) (lf 10000375941)) (node (lf 97318390243469) (lf 918844286085726280) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432077) (lf 6641611579735509680158) (lf 14027432077) (lf 14027432077)) (node (lf 1990867) (lf 1157555960211685458) (lf 1990867) (lf 1990867))) (node (node (lf 10035389090458612408334) (lf 783715955561054232) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1378133375436881971) (lf 1144046257687216240) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14295916741) (lf 8043699249423435006004) (lf 14295916741) (lf 14295916741)) (node (lf 1144052860663513274) (lf 8781415869095107444750) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 981886983952629915) (lf 918841536971112478) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 32439015923739) (lf 7895918115857467949080) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369947) (lf 9298122896727891165262) (lf 8389369947) (lf 8389369947)) (node (lf 3178773) (lf 93468823470106) (lf 3178773) (lf 3178773))) (node (node (lf 99517413531813) (lf 954870335063883822) (lf 99517413531813) (lf 99517413531813)) (node (lf 516129) (lf 9150296715071022415900) (lf 516129) (lf 516129)) (node (lf 1712289) (lf 945846087204503585) (lf 1712289) (lf 1712289)) (node (lf 3408193) (lf 8781532975879558823974) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11342651537) (lf 3441021) (lf 11342651537) (lf 11342651537)) (node (lf 61026049777679) (lf 927853686511222860) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978771065200782) (lf 9150422816960100646942) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 138555109834932) (lf 7748371178268217606156) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 1243022086335823893) (lf 981891931351760920) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12148056213) (lf 8043465042451602014224) (lf 12148056213) (lf 12148056213)) (node (lf 16577667287) (lf 9298077847537477845046) (lf 16577667287) (lf 16577667287)) (node (lf 16980353213) (lf 137448483930126) (lf 16980353213) (lf 16980353213))) (node (node (lf 103914386186381) (lf 819747502097350696) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126003273486385306) (lf 7527082313574408159256) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16980353181) (lf 9372081028500401651824) (lf 16980353181) (lf 16980353181)) (node (lf 3490077) (lf 1107970178647900186) (lf 3490077) (lf 3490077))) (node (node (lf 1384489) (lf 927840490224205876) (lf 1384489) (lf 1384489)) (node (lf 1548465) (lf 9371756723147742019612) (lf 1548465) (lf 1548465)) (node (lf 132506789159081) (lf 1157532867782803498) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391821) (lf 93463186391082) (lf 3391821) (lf 3391821)))) (node (node (node (lf 95118293082253) (lf 756694357259911184) (lf 95118293082253) (lf 95118293082253)) (node (lf 131404458746023) (lf 1117005970372755534) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948559) (lf 8855220874082240544808) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371822262) (lf 137448349712396) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 14429905049) (lf 900809546141335580) (lf 14429905049) (lf 14429905049)) (node (lf 16577388711) (lf 8043492064049366286352) (lf 16577388711) (lf 16577388711)) (node (lf 14564384981) (lf 9298077849736501100602) (lf 14564384981) (lf 14564384981)) (node (lf 140204310257855) (lf 7748398204264028389396) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10551960966121102983182) (lf 1134999476013858856) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 16980091067) (lf 8043681219631762702360) (lf 16980091067) (lf 16980091067)) (node (lf 14967070879) (lf 882794047180668942) (lf 14967070879) (lf 14967070879)) (node (lf 3424553) (lf 9076563786369625047076) (lf 3424553) (lf 3424553))) (node (node (lf 15637815465) (lf 900827140072210486) (lf 15637815465) (lf 15637815465)) (node (lf 178126521466949) (lf 7896107269240841109532) (lf 178126521466949) (lf 178126521466949)) (node (lf 16107798700) (lf 130849266090017) (lf 16107798700) (lf 16107798700)) (node (lf 3424599) (lf 137450362978346) (lf 3424599) (lf 3424599)))) (node (node (node (lf 3154370575) (lf 981874338628845584) (lf 3154370575) (lf 3154370575)) (node (lf 7583703085) (lf 1080981569252753494) (lf 7583703085) (lf 7583703085)) (node (lf 133605361377491) (lf 9150485876150976970798) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712016057) (lf 90169483231246) (lf 16712016057) (lf 16712016057))) (node (node (lf 12416393365) (lf 1134996726765027356) (lf 12416393365) (lf 12416393365)) (node (lf 16711622839) (lf 7822122132363240767512) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 8855365006862502707272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 9224317874148572020756) (lf 3252619) (lf 3252619))) (node (node (lf 270367) (lf 1080958479508570156) (lf 270367) (lf 270367)) (node (lf 8523341871) (lf 9371927857734559154200) (lf 8523341871) (lf 8523341871)) (node (lf 1056849) (lf 9932382228) (lf 1056849) (lf 1056849)) (node (lf 3227955) (lf 115459727441956) (lf 3227955) (lf 3227955))) (node (node (lf 1417261) (lf 1144021519950659638) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 9298140883638609985564) (lf 57730333745221) (lf 57730333745221)) (node (lf 139654017433774) (lf 141302814277702) (lf 139654017433774) (lf 139654017433774)) (node (lf 3228003) (lf 1108013059601662002) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 13221666949) (lf 3408249) (lf 127557442535506) (lf 13221666949)) (node (lf 12684992677) (lf 963880282359513160) (lf 12684992677) (lf 12684992677)) (node (lf 990906280989720716) (lf 7527082316872943042590) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16980582643) (lf 1108013059601661985) (lf 16980582643) (lf 16980582643))) (node (node (lf 11879456911) (lf 819744752580083736) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 1144050655733727352) (lf 1482805) (lf 1482805)) (node (lf 14832804037) (lf 7896161325630509187124) (lf 14832804037) (lf 14832804037)) (node (lf 2072701) (lf 107761669537806) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 954870333990141982) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 9297870665461944008728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 9150666037728258162766) (lf 6241820701) (lf 6241820701)) (node (lf 3326229) (lf 84667093368858) (lf 3326229) (lf 3326229))) (node (node (lf 810742502000967812) (lf 1080959579020197934) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 499745) (lf 6862963500321660567580) (lf 499745) (lf 499745)) (node (lf 1990819) (lf 141298384650278) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 1107976775717666854) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92369178460292) (lf 3359103) (lf 92369178460292) (lf 92369178460292)) (node (lf 97318524510351) (lf 1080976071694614604) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436465229) (lf 8043699237328807100446) (lf 5436465229) (lf 5436465229)) (node (lf 66528440148023) (lf 765688905822715916) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99516339658901) (lf 1135014318682636312) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638307680295) (lf 5829873768000938803216) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568621101266) (lf 9371900852629469298742) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 115457138711704186634747966) (lf 9076842997451894620174) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 121506572181645) (lf 900827139132686376) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094124077) (lf 9297969744653746339864) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 765688905285771276) (lf 6376087631) (lf 6376087631)) (node (lf 3440927) (lf 130852219371546) (lf 3440927) (lf 3440927))) (node (node (lf 10920724719606218145828) (lf 963869287243235380) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1515681) (lf 7822239228152575868956) (lf 1515681) (lf 1515681)) (node (lf 131957033337000) (lf 11409563690) (lf 131957033337000) (lf 131957033337000)) (node (lf 3359055) (lf 1125993373518676010) (lf 3359055) (lf 3359055)))) (node (node (node (lf 112711552835717) (lf 819744752043212816) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 1144027568137027662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432081) (lf 9371846801737359360040) (lf 14027432081) (lf 14027432081)) (node (lf 13872528070710259417176) (lf 81373390077966) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14362787992) (lf 927831143905607708) (lf 14362787992) (lf 14362787992)) (node (lf 3825655849) (lf 9372026932528314974224) (lf 3825655849) (lf 3825655849)) (node (lf 14564368585) (lf 9371873833230728282170) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099197104318) (lf 882786895388885012) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10671579279) (lf 819749701120606252) (lf 10671579279) (lf 10671579279)) (node (lf 12684992669) (lf 8043699234030272217112) (lf 12684992669) (lf 12684992669)) (node (lf 17114587343) (lf 9530515470) (lf 17114587343) (lf 17114587343)) (node (lf 3309867) (lf 945846087204618276) (lf 3309867) (lf 3309867))) (node (node (lf 32438747504683) (lf 927848737836482614) (lf 32438747504683) (lf 32438747504683)) (node (lf 7822338331541218279556) (lf 7896125283639350624284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574799) (lf 137449758998578) (lf 69826572574799) (lf 69826572574799)) (node (lf 3359067) (lf 9076843012845057409066) (lf 3359067) (lf 3359067)))) (node (node (node (lf 96217938927759) (lf 1134996725959720976) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702701) (lf 1144031964036055126) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970954113218) (lf 7822239241346715402292) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 69827377979483) (lf 747675608167006222) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 32437673631771) (lf 756694358199435294) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416524441) (lf 9150287705672744402968) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066907) (lf 9298122893429356281928) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 7231862351899992031258) (lf 3482023) (lf 3482023))) (node (node (lf 1319071) (lf 810743601377476654) (lf 1319071) (lf 1319071)) (node (lf 12819325087) (lf 6198817663272125448220) (lf 12819325087) (lf 12819325087)) (node (lf 1827033) (lf 1125988427461771284) (lf 1827033) (lf 1827033)) (node (lf 3391797) (lf 137449960325156) (lf 3391797) (lf 3391797))) (node (node (lf 26941055082509) (lf 918841538850160698) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270277) (lf 6420223629252828135454) (lf 14564270277) (lf 14564270277)) (node (lf 111225898279995991730552880) (lf 17248698450) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3178857) (lf 130855037943876) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 581671) (lf 3506553) (lf 130857453863016) (lf 581671)) (node (lf 1433647) (lf 1080973872671359048) (lf 1433647) (lf 1433647)) (node (lf 12322848423588720590862) (lf 8043591150937750011934) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16980582613) (lf 1157562559160598638) (lf 16980582613) (lf 16980582613))) (node (node (lf 14026940557) (lf 900827138058944536) (lf 14026940557) (lf 14026940557)) (node (lf 11363464596172608782372) (lf 5829855753602429288464) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1761367) (lf 9298122882434240004148) (lf 1761367) (lf 1761367)) (node (lf 1711438235534327868) (lf 945833992576876558) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 51129237069837) (lf 1080953531370700830) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001394393243) (lf 7600833261072361553944) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853205) (lf 9298140915524447191126) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 1125984577425653786) (lf 3490073) (lf 3490073))) (node (node (lf 3691323431) (lf 1144009973803499566) (lf 3691323431) (lf 3691323431)) (node (lf 401441) (lf 6715425576528734748700) (lf 401441) (lf 401441)) (node (lf 66528037642313) (lf 17248337958) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260741) (lf 135251071254566) (lf 3260741) (lf 3260741)))) (node (node (node (lf 109962438312080) (lf 3473791) (lf 109962438312080) (lf 109962438312080)) (node (lf 131403519221903) (lf 1144026468625399884) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448841) (lf 8043744273325080887326) (lf 5436448841) (lf 5436448841)) (node (lf 1684412239320891446) (lf 9395650572) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 117110136348821) (lf 756694358065217564) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 6346391609265000529936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901719) (lf 9150666024534118629430) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889967) (lf 9076491719979493965844) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8117288054694580748428) (lf 954855490918711336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094074909) (lf 7379535382582227583000) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 1044912086343491596) (lf 8523604055) (lf 8523604055)) (node (lf 3178789) (lf 747687702794911780) (lf 3178789) (lf 3178789))) (node (node (lf 11879653543) (lf 1116991674574110772) (lf 11879653543) (lf 11879653543)) (node (lf 2105505) (lf 7527109337371195686940) (lf 2105505) (lf 2105505)) (node (lf 7449960491) (lf 1157552658992398378) (lf 7449960491) (lf 7449960491)) (node (lf 3277139) (lf 9224254835848416624682) (lf 3277139) (lf 3277139)))) (node (node (node (lf 918828891648401540) (lf 900827137522073616) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 1080980469741125716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855378520966094717072) (lf 9371873823335123632168) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13872528070709319761976) (lf 84671925010446) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1261056276323049492) (lf 963859940924637212) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 3825639449) (lf 6346382606463792283672) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 9371900854828492554298) (lf 14564270233) (lf 14564270233)) (node (lf 1056893) (lf 7748515297854340235284) (lf 1056893) (lf 1056893))) (node (node (lf 122606218076303) (lf 900827139401121836) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341815) (lf 7896161310237346398232) (lf 4228341815) (lf 4228341815)) (node (lf 778333) (lf 1157555955648282638) (lf 778333) (lf 778333)) (node (lf 3457325) (lf 882795691616272420) (lf 3457325) (lf 3457325))) (node (node (lf 1342130966160048171) (lf 963877534855512118) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 47834058006599) (lf 8043708243428550230044) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503584177088541573166) (lf 1157555959272161348) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3375457) (lf 573490) (lf 3375457) (lf 3375457)))) (node (node (node (lf 95668115996815) (lf 734172511369134104) (lf 95668115996815) (lf 95668115996815)) (node (lf 11879686313) (lf 1117012567442522202) (lf 11879686313) (lf 11879686313)) (node (lf 48933972254741) (lf 8043618184630142189620) (lf 48933972254741) (lf 48933972254741)) (node (lf 13946297033705294348346) (lf 9076545759876487626766) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1270064576834273307) (lf 783715955963707422) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 33539064487979) (lf 6346391613663047041048) (lf 33539064487979) (lf 33539064487979)) (node (lf 999920078253867162) (lf 9372081006510169096264) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244301) (lf 9076536759274302636058) (lf 3244301) (lf 3244301))) (node (node (lf 1351843) (lf 878304193596047406) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 6715326497336932417564) (lf 17114325175) (lf 17114325175)) (node (lf 1810649) (lf 10805788698) (lf 1810649) (lf 1810649)) (node (lf 3522871) (lf 765703200816054310) (lf 3522871) (lf 3522871))) (node (node (lf 97318390292645) (lf 963872585778118714) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874766045380) (lf 7895963155152276619294) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16175194289) (lf 15972810785) (lf 16175194289) (lf 16175194289)) (node (lf 3375473) (lf 9224416979728653418564) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p33116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44842c183bf0dca1bac3798bf3028a002488e482b82e243823c7c21d0b991bce37386e50dd634bc28e878f0de61b6c41583470d3d1e3e37286eb02e21ba4696871b0f1e2dc426682e701c51e3e37286e90dd634b43c782e5152231823c7c6e50dd61e3c69286e50dd61b6c40b86e91a5a12fc88f912b0cbd2a4637286eb151e2a44897478f8dca1bac3c786e71a5e0d1c0b886e91a5a1b6c06680cf18921be416d83690742039c37286eb0e6a05c489086e91a5a16341df83bd225a44c456b802f0146315c2dd80651aea350408b814ca2631bac3728a8f152209c4630912f80520012896c6eb0dca00c401a8ad704e2318262bc02f0062315a895c02b0052315a888c1732221123e37486e7091e183c31351298742038c3c8871d90361c72893c7910741433686683a0a24b05cc072809122471c7440d8706a243001c88fc6eb0dca44765478a9100091dfe37d877e8efb20e43be510782e203e429d90ada15a049270ac2e70cb603946efc81f1b471fa438f4d999b32377c1f68e151b45377e6cd8db3045637c26cccdaf1bbe08ac6cc4cfd868e049a62bc6eb0dca315c2cf910698af1bac3728c5719f9446e2b9808d0dee1f9288cd1130fbd445e049842a8e1315cc38e881b0fc51bde37b8708a22b1ffc889c8390e6543ae87587c6a223039439481268edb1db4406c8251019419e23390670521443e0c18004a21b039c06b510b8b2e18a2884c46707c70f8c1e650f1a1e20f32883c5a518c106560bf819498af168462b50ff817e189a87ec3f907b143be1e790e5a1e2062a84dc6eb0dd2071c2da503d8df61c32377c6ef2079420e0b8909a99870adc8414cc185761be2656c79b079d1fb63f6859298f30f2c629d0f103111ca6394882d0e35201637b8804977b1bac37485b5006a16ca59ec65f07e61ea640e88070f511d4637d87508deb024438386f50e3a038a37cc6e50dd2330c37586e70b12160c2e590ef0df2131426484cd196e32b459e83d101ce127237cd0e50dca1ba466186eb19821b9c66286db0df2314c5de46f9a1fa029487286e50dd2330c36d90ff0cbe205c40f86f30df220ac38f8c79167a44160b980e4a20709d422485f898f31b9c3728cc50db602e405b8cb718f21454880c3410d3d43fe17382e1167a02dc63c50fd8dd61b9c2e585cd0dca160c1df83b321fa2ef402c8144a1fb439437286e919861bac66086e7198a1b6c629c51d068e1a7c87d882b07320b9417386f318a62cf440085f9006a111465650fb868e147432f869f21f3205c87bc82d105543d640186f50e9e06ea376c5930dda1fb2879c7a30e920632878c7470f431f743d050ef8dca27b44f790ed8c1e166a875c81b105d439637286eb19821ba4661859f195a16848728c52a1d31bec39050e7831e074a872c9ed13de00b60168004a1c7003c00250e182461ca4379871b01c9437e02a8004a1bb0f2c3cdc5930f36208c3f650db8012001286cc0e701a5435e28e83470246435639786f910661a7a869c157021943460f79034a19f1b942ab85909737433c19d83371735433e5cb8345179143368578790a19742b409350a98ae642a424450c78ae6431c35c50c98ae64224863d0a10fbd43060bc8525218120de41b8839105143160bc834d06e60f02861d0b909fd40be1da83a5205d43062a58590a17f0f442938416a17b1e3c1d050358b2640d40ef50bb889a10aa85cc47108e6185428150b787860f6a851d0a3074142d62ca8004a16718443264b738dba1b845b950b18df61faa857c6f5103142b62b98729105a1f82241c50b0905048684981208eb720b43ad44838a6a120a855c1790a5a01640a144838976118c2b9848321531f843e2c82d0f891f9e37c87e70ae5429e2bb842a8f6b1fa43da50a587424224851c78d214320e441b4777905a1dda84fc4dd0ce538de1898e369f5b0c4c7d6509d84fe0d440c7821ca137049c84cc2a30e561de640d8778a12f18442cd509586a209fc1e050938e5e0e8437c8794a1231b1c2f5508f86e60ca23aac7fd0ea9421e1a390868d7b1b7429f86bca11b1afc329478190721e02845c6dd0a861af2844c6dd0d79421e36f851d0742049c3c79085905a1ca2841c6e30bee42061d08805100e1e4a413c7bd101e209a3e5c8390f951ede41c87b6a0870abc0cb47598c26410a378c6f10eb141fe0068004a0fb0054002507b83ca17323a9c75303121bbc3a147498de21d2283cc1830e7f18342cd46ed8dda1cfc0c6507788d241d61e79073a08e1eea387c8230e1d41c608b80fea0df0a4c83384688f831f743e047f18fe2164a836c59308d21fc63f887bf8ffa1efa65fc6eb0dd21b946618cbf0bae32ca835c017000941a6235829520cf1f043ee8772a0cb06d40c550638306166a830c2bb209f164c8278294a0bf045c05a505d8036007c6a9505b85760a5282cc7f10b25415e0c6876b20ab208c39f5053a09e164a828c5930526413e3f8904d8ffa1dc281bd03703c1412e31b8d18a093004c00250318b7e40c2823c8230f3541160498082a0871ba437290418966193281fc007000940f63a981e0a077164c81a81e2a073203c3a947ef8fde164a818d031206f164c81ac753101e1fba3a5c8250e9540ce37586e5048a17aa818c22b03c538566df822b1c2940be0c0818304a940b622282730b4617da815c1a503a5) (ReplayFast.packedGroup 6 0x345c6588c4f18a21b94373858309fe1a442c484b719e61bac373907b18e531462c4857b096e1bac3748e231c36314462f8d0d18e6342c2d081a518b132c62c68c5d0af610a40c186e70dca160c12180831a9606a427f8e0b0d1a165468c4c6f8c2a166a62fccb10dd21b9463746f39a2e33841e28cd518ba060c2c6857b0852367c6a68c4f0de600746ad46f399ca1ba43728c5f0de535660c1820d03d5313e6278d5888df11bc2cd4d4d8306090c04181a91a3300940024ce58d663392670cd170b1215ec25b867519aa31742c6858307660eac21484fd1b3e33841df832d1a963394679c4a31bed317e68c85a10b3e317c0168cf299cb00746b04ce18b1a31742bd84290cea0ecc1d58ce519c2313c1968d591a97090c6904d1798ba380a68ac01d1abd34460c182430359343e2de8e0290331b9c372881899ab007c6f543bf8b0615ec33a84fd0b1a317421483bf189e372c6ac912f0b0615ec33a84fd0dca34546c08d0f0626175c67643bf99aa0efc6884d138dce1b945248a530cee295a688c6e70dca344a678cdd30576387262ed0330dca1bac2f5824b18ba006c7074cef9b6636fc1f68dae996700a40694cb18dd21b94658904b0df132c6319863919651f463dc88070fa131563758c55196216942d08cee99631bac3748d170b4633c2408c7fd102131be6588d10989b1ba46264c558dd61ba462a4c519bea352c7114c4f9a9a380a626cc4f18de31442cf8c4c9c1f00746cd4d4d883637aa6a5c4a31c2534a60ab80810046034a68acdf709d6360265ecd4b1ac532ae65583bf0dce1be465586791979343e37586e70de634a433c8ce69a13139423547218dd61b943904ce58dce1b946878d110cee3422670c6e70dca33841df8ce50cee338a3fdc80f0ff5338637386e51a2a33823f8c4eb0fe1313e37586e9189d32ee1d583b905a21b9c70f8da51c3a374c70782bb09461be465d86790cee41a2691c3ab07720b446f88df51be6366c6608dc698e71bac37290d118e532e60fa81e0996332c431a8d0c98eb1bac3748d230c6a32e2340c681104e11aa637c5a10b4631ba627cc75189e16946364d4b87560ee41688d5f1a9635846a68cc18d663302898c15701b544be0ab81128fe31fc4235505d8b8240ea62ed05d1a95316e00f8da498ab316c62e859f18a9434668885d91a1534860ab80849a2b347c33c8d208feb1fd42c94cab8dce1be4654867719550efe33e867b077d344e66a8d150cf2344a66bd0d10b99335637386e519a6335c33b8cd49b53007c6d4512d862a40da895c5dd0bb61bca890c06b00da3042635c4130b951c866358cf30bb233ba072c17101520b8c072471f81ca0fc438f87208c37186c2cd511f817a0d5c0a2511d8dc609cc2d185f8a2330a0405150fd8a9a1b6231ec553096d177e2ef85a10c79438607780c6a1af112c21550d5800e002409f507d88a614842c845f78dc617da70cc45b014505160bc81449c1b0d1c34e473d8a1e1b7c29d816f067619ec07e83630e7a1a726bac00d21f935c62688551089a16426b6c5ab0b5a00ea698c3c9087e102a662c16f086e01d4631c57322320552629c0fd0cf60a3478f4c4b82e20ce407d812281c313040704bbd82e20d0c021812696eb1b7c28a869e967b183c1e2849108e92b6604b81c900752066308868e8f5b090c0f647a598a60f32399c21d082e1742386c70d0e3f1e643d6470b8152145c888470790121b6e3f4870a891f09d4224808c877f0efc2ce86e70dca1ba469886eb0db6123c3838b7505ce133432f88191036200c37a859d0de61b9c37286db22062b62383cbbd077d1bd601985b4891f1ba41df86eb0b650efe1d9907d0b060efc24781450dce1b9454c8a9b207d123e24786e50dce1ba469886f30b1a162437a859f07fe33fa37ac6e70dca1ba469886f5099a0b9c86b8bf48deb123c2c6858907fe1b9437386e91a621bcc36d8cff088a167c26486f518c609cc172865f1032206c40185f88deb1b943738b7515322a6c897448f8dca1b9c5fa817120fa1ba469886f30db60f1c24786f519fe11142cf84c91aea383459e83f307160e6416d82e505ce1e943d587a7198a318c5ba88390fd2206c0178733103e1c1c56c80cf0196195c0488d271896045c25081508deb1b943738bf50dce1b943748d310dea0b941738c63006a2dd237ac48f20fa1b9c37286e91a621bcc36d8e1916ea133487085a118c600cc56c827508921c7c32d86f51a0e0f4468e80a91ae243546b646f582e2011437a471f8de6112413a86e70dca1ba469884cd02e2206440f881b0fd21c1c38f809101ca01140548d0707a23472870c6e70dca1ba46988e1916ea133486bc1710db6197c40f87e90e3e038a70cc48f02e21b9c37286e91a621bcc36d8031006a2b646318275089216847068def21aa386432c860b1032189c40d83d10e0e341c0228090a1ab1b9c37285890af618c425184b71a4d2cf6222859f09922cf283ec6e70dca2a6454d90da9a8305c41a38d2f8a3a435467e4d2d82e2435a692c17f20f92fc60b982e7099a03846ef865e979720cc397c7e90e5d2e4e305859a95af2b5c5f88bcb01fa2e4a56bcad7186603e46764c618dce1b9462bc60d0d1d312601380048e7b20d40a986fb8df61cf25f9c5a105ca2dc684085f895af03ec07b8c4695230c540f046f38766)) (q (ReplayFast.packedGroup 6 0x388e27d8e229c87007c7214f8b803a3e2a880c349065143f61e28cf0a1f70f1400250e182d6034a86ac35104ee0f02848c24f2121434630686250d25432e0f790bf839a42e60058192a16312dc06a50ab81a6135425b50a381ce031a84fd0a30d7542562f682890105421e1528194a10711e42728468a0f70b440694e0f87f2383a83ac6930d1e0dfc658504b800e00f2377c6ef0e8541260f086f38de60a4a821c0a72209410622c84d707fd40ce00683dca05b004c1ec4e238c2a11da70fc12f0215387613f805e9c37094470cc1c7035138560e081a89c2704340bc81310b21383e00690b69c1b1cec1d04e098f721f826fac3c30b3537ce0738df1801200f26e9c2d11b8f0bb406a4dbf9b360f6a6d9c2b3035e06aa6d7c17b02ee03526d4cd811b2d342e68585929b4b06f40d54da182ae01fa6cdc47908cd36660de81929b030c7c6c04d978c1a1a5434986c70d4a0f026c0c325078135d627080c68d071a0c2cd4d638a5e0d6c0a24d61902e357e87b869c9a9b06f40c84d4b837a06a2698c2510351345e14e8d168ea706b40d5821f035e1d4a697cd17031a0acc3a181ad2072087c0ef4d29a072348e15981e3043e06b23a9c75303bd346630686a30d25345e82b82909a2b06240ef81af043e06a2689c3c3000933161b68cc49a1f039c0614d0d80320f72685c7c108cd33f600c819699e741d42334cf182fe1cfa677c129022118ee358863a99cb0a5c0c64ce18bea20143f0471f89961c7a5f9c27317e52fc60b890ca824305c4090483982e234ba416c02d1b31209619f908290471b7c87d481b8dc23852407c511220d201e1e290b88e17131c38547fd82e2421a3fcc02d19dd039626380e48fef002487047f38dc22fc2070c17301c11fae2898d308fd31b7c70647dd8dc244023e9c17119f91e6617890948cbf1b8432f465d8dc2197232cc6e10cb1195e3708656824b05c4092412382e2048a093c171024d1ae636e86b88d771b7435d46b78dba1ada044c1750111022e0ba808a8cb71b8432d469b8dbe1a6a048c175012102360ba808c8be71b8c2f945f98dc617e206fc17301bd038e0b980e28d3f1b7c34f46998dbe1a6234ec6df0d3917d637185f48f131e643c447698f321da23b1c7990ec51cc63cc87308f571fa43e9478b8fd21eaa39dc7e90e751dd63c587748e2f1e2c38b47258fba1c9238ac7dd0e291ee640387b88f67201c3d94765900e1d923afc8070ebd1f3e40d87ce8f8f206c3e347a790361e9a3ecc82d0fb11ebe41687ae8f0720b43c14021907200823ebc8390fad1c8e3fe87228e271ff438946ff901e1bfa3f2c8250ff11f8e41187f68b271fcc2c945738fd615ca3f0c7e50ae51f7e3f185728f2b1f842b947938fbe15ca1d0c79507411bf63c983a080431bf40104cd5878641220a7c16f029d05460b7815082a705bc0a9414d82de0532047c175011d05560b781549983111488e4cbf82f2435265ec055223d32ee2a590d699631b9487e4cab8dd2427a63ac17d223131860be8e1887b700641ed4b7586822dd256cc00b15b1317e00a9042891f05d42474c4b8a22312a62ec6e32205316e22990be828305e40a043d987860f62051c17d014504fe0bc813e827b05e409e414382f2050a0f3c18303cd1826375860887af0f0c1eb43dd87860f72239c3c508e511c61e28470989f1b8c81643d587860f5223ac3c508e911de1e28476835306040d441ab830206aa0d6c1810359069e0c081a68db31b9436c46738dd219ca0c9c17f032506460bf8190832f05fc0cb416b82ee05aa0f5c18303d507a60c181e88daf1b9436b46d58dca1b52369c6e50da51b4637286d08f2f0f0c6ba479186ae42aa3c6c1b907421e443a7c81b0e9d1dc614a86f303c11d661d0857321621e5a3aac78d07411be61d087990f2d1bd614a81e30de71d543b8443382ae0202216c09300bd0efe049807e877308bc1168f7e84bf10cc2bc842c84b309641d3825e805b00b43ac802d078a060c63783b921361bca1dccc5d1a4631741dc801d19790ee62c68c5d0af610a401683c50306160c1dc83ab05a20efc37a8502877f31841d583b905a231746d28e1f19e2374c6878cab05fa0efa37acd2900090efe8308e1c805b1b9c37285830af600b41df861110321a3419384fe877f1bcc84d85890af612dc62e858d07720eac16883bf1be2371c6f98d9b05761be42148c5f197e175c3198c74877f007c6cf402d9bd632c401686f303060b3c65d402d9b5231741df85830af613f42c684290de6060c37586e9189e344c2d9802d0b690efe6d4858d18ba15ec21486f30dd61ba41d983ab18b60efc196815701021bd42d94cbb838e06aa658c6f3213615ec62e8589096e32ec630cda907560ee41688d9f1c1233046e54c5199e63822379cdeb0dd21b943798c510c2641023d6c1830f5931463798cd50dd21b9c3728c510c222064346864f0c9a0bf427282b3093e0b3c6cb90691b41314637981831962314467082cf035a318437586e720f60efa670cc5d196234520f6c18303d932c63798c5118b30b3c6884c5199aa367a379c6f319aa31742c6857b0852367c62883c518b2318430a906298c300746b14c59878a3532628cd1719aa1bcc6cf858d18ba15ec2148cb1189e314462c832718c131ce00683fe98b33824379858d18ba15ec2148cd51b3e) (ReplayFast.packedGroup 6 0x5448898726a3fb441438e9126a3f719842dc51f98152029c6e551b988a246e28fbc2f105d206aa8fac0110432065a235c4eb08d547ce0ab912f23e3042c8f7c525028947b601b803d08b631d28f5c2e9032947a601e803709a2116c1e051e7850a09e404151e584f209f42da51e384ea11242fb51e18bc2113c21451df8b2a189c315835505e20cc28eec3810ab6178c36c512385ce13340719123011d476e1e285510856161c25b51d9878615fc2c083fea3af0f1426884b6a3ab01a41b68154a3a70f0c2bc857707fd4746173865aa39f13ac23451cd842e0844198420f841e0854198507388ce41cc1e651cba1ee1d328e4d1a50c12117401d51c7859206b28e2ce9323873f9c20d8fdea3830e142ad816aa37f35341748da4a37b0bb40d54583840a160a8ddc2ef0661160e0f481eb228a160a8dcc27b00f6028a8dbc37b06e607b28dac383228146ce1bf86d4a31b15248c651af840e174a8d3c5551aa1160e00882050b06469c8d78196a363354c34e51af869209e419851ad8a5a05128d5c1cb032546a600581cb0329469e10280110b060bc40cb51a588b218228d1c00b037a46728d0c2510359467e29383c0a33b064c1a88194a3370d4c0314d4d801635328ccc5570dad465e1a6805aa283155c8a0519585ee034a8c9c54b0aa211da8c8c3ed0799460e12187ada3061eb28c7c1ed069607a2325c64b19614636268907ca317105c2e74643a27e190c2cd51898416461e18e81eaa30b07b48c1c1a903d20dcc8c0c2eb22f145fe0f6917903d145f6122917d06ee07a40d681a9058645e28bec24503d945ee2ac855b0bdd45e613f834b066145de38b87c2a2eb05f40bd800b037a00da8b9c17d02ee090c03f45858b1605f42c2817b006e0034004849ca2e3113c2f2827d0c1145be2e985cd08aa18228b6c2450359335e2e08cd6a2d71afc32651698126001c216805d22cf0d5c0a051658bd201ec2f5516389a619ca8b0c4b30c2611ca8afc0a701c145761af82d52179456e28e90f7210a1d6c34e8125062a07ea8acc51d0092455e0928bcb0d394556170865aa2a709bc2fa51518aa60dfc32586d4a29f134426f80d6a29b00240038144a29704d48a3c00f018140b6209902ca28b07a41ba81eaa25717ec87d83830bd143ee2fd85eca1ab14842938474a18b071416281aa805b00b486a4da9805a36a26cbc02d1b2d384e0168e129b0300b46c0507d805a41f26b8c02d1ae1430601690c08f3300b43cc4591805a43121e0c02d0b210cc601683c0865f0cbc1d18330a1cb001c0758c50a18f182413e90ad840607a284dc02d03d206a40d6820305d60f02399c73318892f2607c8bc8a0bb0c4482e4e0b862241426fbc7750525372e87283cc9b7f024c02d4db98a8e0dc48634d9986e21aea666c54706e21d6262bc61120c5300e5ec8c3701ee33325bccb79181a03ec6014c51812600e2619c32703d52fbe17384cd0cba20b62fb8819900a2072399cceb01ee2fba390c3110de910b6003842c8e1b1c341f846eba09a0a42373c12900c51b96007812901911a0635986808b1b19dc61945898946342a2c1c2050022064a0f1c6f103c515ee0058d98879705c41a1804921590ef60a886fb0ae50ece133909a8757001c87d402d805a1b9c37287211c16315c17e87211c161bac37385890b2a18542e585cd075607bc6fb8db907960f9c2bd821f0b1a160c1de83b303ba44ac3ab8417043a1f046df43ab875631422c4c58907861ccc2cd4589905a16241e543ab8e42382c40c83ab1b9544ae41683cb0826162284dc153011e380e37b87388dd3074c01d43ab8dd21b9c37283b307560bf419583290c221a34326864f09ca13ec24f82b320d237da1e5ce0321360f2c7054dd9878a436a1e5cdd907961e8c3ba8dcb0dce1b9489582fd18ad0f2e37586e7228a0f2a895c6e90dce0a4c14b860d0c5143ce1938d589c07426c70586e707861bac2e685cb0826380a6f5c0a7222131466288deaa13700b4390cdb90b8215ec10f87208ff31fe42fa50538b7e077a81ad0f30795380e1de83b30c1a33c4831821c9bfb0bf43474def841a07a26cfc99f0bae265a6adc17f0b35354e87b87949a9f3174383848e8f371e6c1e64cd78622413a638d053052131ae19381ec80af015c0024c55862217048304c4d9012368c071457b8af620b66f5801f2136367a3c7c22b206915ee016857b0f1e1cce37586e718d61cca3fcc805107d1e3e2bd83c320fd1cce37586e7077a0ecc0bf878e8e431bac3738cd68b1337f46f583ed1bb115ee2c4858d07fe451c2bd842918aa1c843fc85bf0dd61b9c416904519ae16242c683ff228e15ec2148c550e421fe42c1822d0e66353c1f68d5a905b163437586e70b06105c2e547338b1216341ff91470af610a462a8def189a1c843fc802d045a20b46a981bd208a1cca62ad1471c051cce37586e70b1a160c1de83b30e653136626912b18a931b63dc883e8e431bac3728721225631b42eb8c70a2930c443b850dd87da43728a1c0932285451e37586e50bd5451620085caa287001c01d51418bce1b6289fc2ef0ce544f681f80a2a27704fc0a18353018d44e6295834d028544de28f85029aa30e040b54d4f9a9e35442c851358c2a13ec23a513386f6447e17682d0a23b002c0cb5119856606aa883c21f05661bd2881c3770651))) (q (q (ReplayFast.packedGroup 6 0x18843999243246e1fa441988292142047429f8c3f0c9233a435a8bea823b05f40bb8d7f023203dc567816d0fce112435c8beb0c6233a208dc17d02ee35fc08c80f7159e0ce4920816d0dfa1be485e83a10ebe1ecc4028835210a368c929811d1c42047c0a58759023644120a5cd7f023203dc0bb8c01186a05f456783390b1e0eec2af814b0bea2fac2d7860903fa1ccc34e858d0bc2178c8908c3883fb05f40bb8d7f023203dc5678339248205e42e285c316f230dc02181fd177a47e4205414b80ca05dc6bf811901ee15f42c785d5083a10c461c411f82da046419c90bd023a1be441a86fd100a1bdc0be81771afe03dc567857d02f20ea408f808d0abe010c0228b79180617242e3873317d61a7493286750b1a175436b411d82fa05dc6bf811901ee2b3c19c8179088611246018beb0b86171c3998b790086456a08ccd7f076e05f40bb816d02f2163c1dd83a902f6280c5008c2b16922b4c08c811d10722fb437084cd243a32a456b83710a8e052c67388210b3a18242ea8c6519a645c46348b9304ce01a437e923b0eca2ec4118819905a131960b68d7f02ee30ac0be8ad302f62d2441c8bed0dc2133408e811902f22804501921d19522b5c1b8814b19ce151c21e806b023e09b463285c50e6614743f388330d3d047e37e87590dee047c04648238a3a1a7a410c6e11046197c67588210b8a1be41368c64907335fc92e811d023205f4569817b169205dc6158a01140605b40bc921d19522b5c36e883919ce09d40a586f90aca131c41a8cdb0d3e187c67548399402280c934411d823205f4569817b169205dc6158a01140635fc0b68179073a0b6417382df17622fb463f925b15ae151c31086230e66336c28e84c701521a7c41c8833008601143f38c65180611242e38ce6823335fc1c983950686047419f8119068e319463f8ceb0b8a339c0be8ad3089205ec5a49125098e133466d862317d949e63e38488a4ef1a7c2218d5296e309d42248b70a4eb05e40be8abb178635fc1368275173217145f552738a1e1a62938c5c31861310622180450f2a1ebc2044be382ee05e46bf921d17c600fc07c8511248a05ec30f8621018a30a460984c701520b7c620403f9afe2f8c922921d02ee05e40bd88cb119a32a456b803f0c3e18840628bc11742142c26382df015631066bb84eb090a1f248749104807f05dc0bc8b8106e214ec0be8ab90b160edc0bd8bc91862143c34c88291062428440286b90c6219cc2ce8c5d007e2f125f1d21d1afe162c1db817d02ee05e40bd80fb01fa2adc45d88bd19522b5c33e853906ca2f8c5c8833b0d3620a441890a1100a1ae431886730b3a317401f8b8c97c705dc0bd817915b6187c31080c517122df40558d768eef05dc0bc8d7f243a23944718ca915ae2e2c1b1924102da0c0491b83130c3e18845f18bab05be02ac85e877705412fae0bb817917d603dc6205269972633a62c583b70ce605f40bd803f8b5a00fa654c57d075249a25f6cd7f17da33a2399cd7f02ee05e43994c2181ee2eaa5f6c17702f22fb25d8cd7f02ee05e46548c2101f22ec2937c40119e549b60fa86eca163162c2be817702f642c28a0c6930d2218448a0478f8b7e1e3a3c4c789106949ae10f81eca4d32e4c36a52678bf617aa932c2750be9498e34f8bcb0249338613a844919c119063598640a06f0c442e090369aff05dc0bc810f1afd4986287867b09e1497e33085b2a4a309140d44c478cc216d22c6c58d0cf619e4623458d8b1a30aa81ed0e9207a49426ccc573207a023a6b0c5471b31310e6b0865e8297052c22482750eb20e8408d8da32209052e13a814b02920e8436d8da3188549765008a0302ee30ac0bc837106d22b5c92d8ca8a4a7368c36d84cb24a549560bb82df0c46307a927c177106a187c92a522d8afa0ea4322922ca3fb05dc48d891d02f20d7c1b28c2324b62b5a710c2e304e20e848fe86db249d1ad60bb817901ee247448d925b15ae05f456784490672162c1db816d0c4219cc9218c450d221674710869d106220cc40287e70d6a478a92dc57d0752191c91652598afa0ea492bc6d90dae184434952558d3a3112929c44724a34414927c117012147f613891fca49b188c5f1403f8b5600fa925c7df24931f3c253524782fa05dc562827518592f1e0bb8179185e03e45e34bc982ee05e45e4524582ee05e40bd8ae701f22c12621c48f022e44125f6cbed01ee310a921c0f70a3a3112920c17702f205ec58880f715e548fe047923d8dee1bf291dc2d9247338340aa523782ee05e433e86790e6530c60bb81790cee2f265e48c30a46b148468c51678a4a459a919c1f50311012e0b88175009548c6082922f8a4a050a916c73f0da9412e82580a2a45701648d652298926125c1e05227849607b2912c2cf2341488e1a882b0a4430d6413b821ca43f184434a521d8c1a1a84349521b878a183c6ad47bd81f60a4a3b7c76f0f7a0a4c234829708f2032290cc55b0da9485e2df8592a42b091c11b8330a427189c17a862ca4230a74907c18d052607bc906c2fd03d546061b9819723020652905c47d08d10f6e1e183da904f1c4c3a2467f88d2209c33f52098b620ffa903c6bf0bd1481617e8292a407127c06a46818b7a1a02639c58b02fa163c0bd803718e600fa82bd0570525414614e9050a403198431451ff8246) (ReplayFast.packedGroup 6 0xcec34e86f9106609d413687e7171a2de422185c71709047601f8d7f00c2019c07d817702f605e407e8adb05ce13340be8ab70dc205b433e853906ca04745c8850f06761a7441988350fce1be4221844904da2e145c685c716f10476033836500c200fc6bf80fb02ee05ec0bc80fd15b60b9c0be8ab70dc2162c0b6858f023a14342858b851712170c2e48b8d16f20cdc5b8859d0b3e2e0c1e883fe823b35fc030806701f603f408d8539007e05dc0bd817915b60b9c26686e102da15cc874817702f605e40718ada823705e40be8177156e110c2248b850b862e32033c06102ee05e46bf921d023603e4482890719522b5c29c817d158a144401f9245099a1b840b68c4100c235fc08d80f902ee05e490e8905120e32a456b853902fa2b14288803f248a0b9c26686e1184e019c2e38b790686010c88880a718261c2c2cd861d1851019e0bb817d158a05b4616924700cd046e0bb81791afe487446588cd19522b5c0308b810a7605f455c803f248a0b9c26686e102da05241808bc502360e541368b970b8e17145df92771791046e0bc816d248a05f455c8177170214ec1808bc506e2046c221811d24e22efa180c2750892046a0a4c17702f22e046bf921d119623346548ad706e201840be8ab9248a00fc370816d0a1e1434285814917922efc5e08bc50b92189413a8b9717420cf408c414982f2143c2868bc90b862efa08dc11b1b3104760be8179157205b42b38443177e171c2e18b9b17921be441a869c81cb168462e4067889240f42b9403f81ca01846bf803f01f205dc07d8c2f120e241428881790b1e0eec90e8ca917c62b5c5e4853918620d1c34f88292142019c1c692470d7616b42ea860880cf00fc6bf806101f603e40bb8c2f17c62f241a385110d3e20c44028829214205e490e8905120e32a456b8c310a7203940be8ac50b160edc08e838b0d7218c4339859d0b5a019c2fc8c2c823b00fc6bf806101f603e40bb8c2f17c62f241a385110d3e20d44198179243a24144838ca915ae1b74072816d0df204741b58bb0823b05dc483817b160a24140be8ac50b16494c61285b10c8503960308d7f007e03e40bb80fb185e241c0bd8b05120a14440bc8bf9243a32a45f18ad7179230c41a3869f105e1c740728c290c46304c0538d77167a1612033c449088e30b42d58c24807f01846bf803f02ee05e45e380fd171d01866bf858b076e05f40bc806111ca238c5e18abb00ce09c413a8b9517d604745f685ad172619ca08ec06100ce05e41cc817b15e61334071806100ce49d4399817902fa2aec1368b991afe2f0c13a8beb0b8e2f6428c83950e3643dc08e869c8237052438480e282331334173912880cf05e40be8061157605dc5c5806702f201845e18d7f02ee2e2c1b1817b15e6238c472816d023219d41808ca915ae1b742a38777081504660bc817d00c22aec08c808f0db605ec579811b22462fb208dc11b02f201845e1817717160d8c0b6856f0b1a0e8419a841c8b1b05e403088e311ca35fc0bb86dd1a6a1a0c56b456f82f605e40308af305be10763108baa823704640bc806102fa2aec08d808f023a05e40308bc30e660cec382811fa1ee1a6a08dc17702f201845c5817d157615f42c7806500d62f7c218806102f205dc5c5817d157601ac5ef8069173a35fc08d8ad7023a04645e185d50bca35843fc8bea823705e40bb8061171605f455d811f17be046c0348b9d0bce496208dc06102f21ccc08d81770abe2f0c19d86df17160d8c0bd8af311c623940b6923b1772496c205cbed05ce48e2186c73b02a9047e0bc80610e66046c0bb855f17860cec36f811917160d8c0bd8af302fa2aec47188e502da01ac91d8bb924b62fb4173923e82371ccc08d811d8cea15f41d4817702f235fc3998061178619e456b86d511c623945c9411b82f201845e1833b0dbe04640bb8b8b06c605ec57988e311ca35fc0b6869d106620d437c82d905ce0b7c5dc8bed1756496c56b85470fce131c926411982f201845e1817717160d8c0bd8af302fa2aec47188e51afe162c0b6856f0ace110c224843d18062fac5ef85c70b861ccc5cd81190d3a20d437c82e305b20b9c5ca8bb917da16b432141199afe15f40bb8179075219d433c8ad70bc21b5a030cd7f02ee046492080f7023a047c08d838b061a47f45f684cd00c21ccc92187e9029720bc38e80e280c335fc08c80f7023a047c08d91fd17da05dc0bc836515ae0d84608835f18460c240be8acf067201845f5844902962de42e48c37008a146c20588090f6a1022205c17d02ee2b3c224891d0afa0eec1d485f924ca16842ea8c0103fb1b5c36c81a518ae095a0a5c449008607ec3b086db012101860bb891d02fa2b3c2be81790752170c2f185c5186e018436b86d9008a315c69c411f82fa05dc6bf811901ee2b3c0bc86e30dbe2fac62285c30b8a30dc03080451a6504760be81771afe046407b8acf0afa05e41d4826d04ce09d45bc8c1117d6171408e85e324ad04760be81771afe046407b8acf04ea2fac0bc826d16f2171c61b80450b8a1ccc348858d1a8635646e2830f1bad046e0bb8d7f023203dc48d891d067249040b681790236159426084c7099a30fc61d8bed245a495456b86f9249e187c91b411b82ee35fc08c80f712362474920817902360b6417382df18462fb460f925b15ae)) (q (ReplayFast.packedGroup 6 0x1dd490751878cc2461c314852909391bae3758ca8a3c32e2c3fa517581d600f2736ce6d0c9943a687488428c8341644088640837b45d40de51d1848a1d8a8ddc60b230d468e844919582aa1bee37d8842a30f198431551858036397a8c1c6610c9945f600d8ea697f318ac31486a3093906f68d18d4b037a15ec0d5819504ee0dec5fc516b86223c228afc68d06f21b628aec2ab032d456e17a9162a2b30c3c1898f50a2831954314513780363a7208cc6e1023144a61c185e7233144861618b96a233446414a41e3a09e1fd40d081e2a223441c7b947a98cba1ea41f84c21881e308223fd1f705610fbe1f7847f0799350e14e8d4299b7336c14a4b99846a2e62883c5bf17852e661208b98a11b024c02e50698eca1cb281ec31105293f761bd82549e4f0c4c7e24e6d8ca20dfc8cc4e2185120a1c01d4db3864607b26a1c7f518e21d246a14cbd997a1fd23d3c2e71b650fce1f987a70f61375e23e879a9b8b05c40b980ae9b7301846d9cddf01c5076e0c681db052536663e08b869b2f1f1c2424d7f87da3f226bbc01d1cdd358600f8f409a8736cc6544d39803e3c1269ac6bf0d2934ce0da92329a5b134401e4ce199c21a72691d05f05263446387876a99d704f4674c34d19cf0d5c0f54751806e318401e41b9989e06e43a8880a99c320a43eb84f099b70404392877299a7135c26d8760999b0acc8d04cbd8e9232a614e818a98ff0ba41584c798caa16a25c1c749170531967df8f27061e3f7262fc1ad05d606a262bc2cf1b49314618781e0988b13948364c418356441c0d44c3f895e186a3d6c0dd0165090e12187ad1a2130ee17881d2987300dc1f381af18f130de16781aa986b11f414e90ee98630a746384c2f904e02ca616c7c308d130ae2ba85810851309e13d8330984b133c24e4c2380b6017c2968140984310541e04c1f8a9644da608c1290185300e141828900bd300675785c11d112fe68fb8330957705bc55d4bf3881e027c02f4bed801e105409b806297d716fc3fa4be399621a3a5efc2cb17b3093c0d64bc987f600ea5e3c37306612e761b98b9c96fb2f1c5e48b7d01f6307a5e4c0fd18412f1e5d08c7f01f2304a5e2c34d02812f0e1878bbf8fea413c3788d22977b3aac2df8e8897730c3c1494bb1858646540d54b9d86ea06b25cccb9906612e6e35f868c97330b145cbc1c303552e5602e835700bd2e4e1598b91838e06aa5c7c18b0dd71bac3a24b8d87061b5a10dc21b04260cc25c5c7490eea2e125c4c6bf0c9d2e1e3a38773170b062c0d7911905212e0e3ba9210970339f400f8ea296ff03bc01e4b7996f239b25bdc61d169246ec30d4b79803e399a5bbc3ed0f352dc617e926a969308248c34b3d862613ac8344af3862613ac8374ad784fa0952569c201047207a255dc6dd199904660b98118957305d4670483982de36e21e5c51b07951c7e0b9871e90431b845f9414986be0522180c1750601206e19a915c8ff300fc6cb47e982e6206a205c27508150476134811c8fa70bac8f5477d85be457a3bbc34522b11d8e8c281ac8ec3001c62847598dbe34b2030c4cd00c11cce22492648e13005c24d90b68dcf13348e846b5801e1b9a341d1832341192e0bb917c8c870dfc325461d8c22423230dc61122d5163628e87e88b0b14743e9457d86ae48aa2b9c55723c115be1c292188a2314ac65e450782fe317a282c451014510762fd85b488171124046870724c90eee28385750a090e6616781ac872b0eb41d7902a871313242cf865c858309dc12a41fd802208640c94149866a0b5437e411d8bb617da08dc27906f6069412a40e5876a0ebc158406781c60b043be871880c30b9c32e403f8afa05dc0bc83a91afe018403380fb01fa047456b80e5007e157c2b08537170e046c5c8833b0d3a20c4402925702f205f40bb8ab70baa17849328b8c823705dc0bc8d7f023a2b5c030806701fa03ec45d88bd0d0632a2072c17702f203ec07e88bb117a19d4654403f82ee05e46bf811d15ae00fc030806701f605ec07e8adb099a05f455b86e10afa05b41d4814907120d845bd839901ca2e4434e88330fce112421e8b8d170e178c8a086d681cb00fc3708d7f00c2019c07d80fd02ee05ec0bc8adb099a05241c4811d15ae0d7c5bf836116f60e64205876306120e340be8ab7117a15f40b683bb0752046c3f08805072a2e1420e8b790b8a2e3467080e50baa07f45bb441d808e07ea1cac11b02ee05e42e185c9072a2e321ccc17702f222ec45e850f0a162e4430d8b88872b05e40be8177156e0eec1d480e50bea2ddc2ea81a503d6095a0a4c17702f235fc08e8ad7007e018403380fb02f603f456d84cd117605f455b88bd0dc215f41d4814910160e645bc833704da102c2b3850f0a1a2e445c285c3171a0e542fa440b906a05dc0b681790ae61a7408d8b90873305e40be8177156e05b41cc8573088611245c285c717190e660bb81790731052601f8d7f00c2019c07d817702f605e407e8adb05ce05f455b86e102da0c045bc81490733143c2868b910b922e120a4cd7f02f205dc030806701fa05b401f86e101f605f455b817b15b60b9c1808b79023a2b5c26688bb117a15f41d48149172217145c68ce1072b175434186d686030cdc13686f8829300fc6bf806100ce03ec0bb817b02f203f456d82e7099a05f455b86e102da) (ReplayFast.packedGroup 6 0x2acc550818703f21d743af874f106206ec3ee85a1156a2ac429785c3229a017c0a14237830605cc0b8817504f608dc4238a9d020605ac86d857517891a460ff8db502e605d40b78a9f0d224c3c0b981ff02e205bc56d834d02ea2a7c4428db5030605b42c88bc705de0bac5818b1515fa310c57f878502e605bc58a8b030ada15a41cd8819162e1f7487c865e903305cc0b785710ada0e7c1cd85c510322c4a621c17302de05d454f8885073e0e6c1cb818703f21d743a781bb0f0b16946248b068d231a440ba81ff02de05cc54f816d1b6a05c456d91b703da09ec582856d0ad20e6c1cb8d5903d64b8417782e905d62c5457e8da70cea1e1458b8c430b3a16942d08b071626009c2f191c89b4f05bc0b98b03162a05c456d856d0ad20e6c6d38b170fba20bc857865f22aa16843188b130bc61b4a6d3c3570a5e4bac8a681450226031c2a692c88d2305d40ff816f02e62a7c0b68db502e22b6c8db8b050ae215b41cf839b163235640f592e1040e0bbc17482eb162a2c0c57e86911b4e171458985a1103317e440c865e9b4f05bc0b982eb15fa0bbc58a856d0ad20e6c1cb8b170cf2310c6c981b50586369a348c17302e205bc56d8357160a15a41cb838f0cea1e1458b86910fba48bc41480f524f91e160b9817102de2b6c1ab8571073e0e5c1c7852f0b8a050c58980f50b4217e43c2831883ff36d407381fea6330f2497a530f850209ec0f452e183da07ac13d8357066133a68bf81a883ff032c176818302e205bc0ff8ce9261e4b8498952e388ba4b8a6f6c3df1bd94b8629592e1013a013c2c881eaa5c304fc0a2834d19cd33a655b852b19d107fe067817502de07fc0158023159a2b1c0ba816f15962adc0068ce90a4a4b849884ce999d24532988c17502de14b42928ac9159e42d61e484631bb50816067813f0a4a11c20ffc18302e205bc9898ce9030607fc9888205028a14bc85a862ca623060c0b8816f26224c4e45e8004a6230bb498993110b223562988c201013a017a102c17102de4c420ffc16d05da05c40b782b103fe0cc45e3837b040a4c649884205840a079a98cc13d23de044a0ffc1ff0392064a98bc32103d94c4e6899312a62b0d4c1585313830605c40ba816f2626001445e805110994c4e0b8816f261e115c20b852d262322f4887530f830605d40b7930d909a0012689c1831a25480e0ab9202a617220c4428004a613365400f8db0a60f0df4927530186ae0cc413f9300a60b040c981c34d211d4c06140803698a30d4c0a2448d891a4b8255bc17302e205d40b78adb00462ada5e3c2e9178d1bce18786f318a14bfe350921d0d1e153428f84fea5fb093c8e352fb8012039c8f652f98182031c2958142a5ef147c2a683c08f7b1ef4234529f84924a7a97acf231fea13ac7fd52f39df63ddc2758f6e803300640ca4f059f323e842758f04a5e3001c9524785900a1e12673cce702154b9e19a92e6a5df1174304477f8efe210a976c52b02814bae2978d5902854ba62968142a5cf0b743aa52e5816e05023b4c76910854b8e14480a2a5c3183c23a52df86f609f419852dd8896113c2e552db8a3e133c2a483c0a5b342742db52d78c4e0d5415852d581ce0ac2969c001089a4b462288038a59f134c966c663257935d66ba862aa59712546ba52c9892213f2963c1811f014b162cb92c38d4218a2960c4590b9514c609b8530a57f03ac06b52bd8ce2138406b80d525770df41684c7f869231fa95cc6290c4e19441a982e9017e0ac295bc2e905de18a295ac32b06e6036a959c32f06560ddc08652b189a64abe2a98645096d4ab6094810c9f0b0c4c7c252ab85d20bcc06b52a98bf617a2953c1af171d467e85b83d9099e467a7dec10b0a9e04427becfbd045e3df2952c18100093ed6114822f1f694a8e157819481671c540594cc58a8a331255cc6e3157120e636e8838a29317048a44bf3800e2fca6a0c6df1a812a462e08a90875706041d5411d88760472950c12902154a7e11c8330a53b15dc27f529b86960ca294cc6a10d194a5e2df8beb0de2314294ac2070a0d4a0e23e829d22e74a0c82f4243a2e6090a949c009221d4a460e6800b032948063059200a51f1a842e9528d8bf616ca945c3fd21c94a260e385b6a4db16fc93652878b7e401a942c6a10b9936666cc920aa5071c4c38a874524231dcc9084683a2e61a0a940c3ed24ff128c839476d8c5a189c14b865505221db431f527d8f020c6293bc17124ed49ee23e83e2a4ef05cc05851098f861e8c8845275859609340d652718946119a935c4a30d0149a687b869ea0d341a409352658c16198431343e38fda342c82383e2a4bb402c2e08fc0a4b713ac80552598d42172a92bc20b063607aa92ac5fb0b6d48e631491a92471494e23c905ea49f0bac168524d870a1b62923c03d0072491614281d28c8316f43205243a09a16fc82c515f8d42457c90e52418d4218b291fc01b1cb948ee7e685bf204548e626c8672a3d70a748c3d1eb0fe945de30591869a530c443f78d2919ad40a68bb84669a2334441484fd1a0523f4c2de8fd0a05317042df9028a46f3f1c2e0901ca45b3f3c2de8fcaa45713343f452198b7a3cea620c1c7188131e614b8c790c5541461889050a41f1f2c2544af3853a11f457951fd8a561272866d0cd0cb530be617818aa3f3154c36b51eb8e92)))) (q (q (q (ReplayFast.packedGroup 6 0x8c0fc8191040a23e40ca84ec91f305bc29588f88ba3028c97184570ba113b60c8802b0062008c0fc81390376075485b816f09da23e60a28357178913b6067852d0a4a04cc23884ed109b0a0410e44ed82de302c6028c07181a42d46044205805600bc01181f905da04e41a98c510b02081415843d785121742102c16d03261d7c8e6837323e50646015802f00460bb40f7819106a6064c158419183de00ac018802f004607e406782ed037605bc0c883d7069a081460a8c1d1826075c60791b909da30621ebc02b03f206ec0a291ad0a560f5a102c16f040a248c4928004840b0d340b78c49069a0e8c0f781910ad20e7c1cd839703ae081434e882f0e9e21340c38d93036e0664168860d0c52191c347484d82de2fec5fb8bff23722ff4276c3df1a7a07d46c6420583de06440b783111b12061c47b88f9000900ae0fc80cf05da04e40dd817502de00ac560820502660d5c1a6835b06a62afc5628ac3109a136c276800d001600a424e8abd1c46061c6c983111b1124060db91cb0d3921360b78175109a212c002816f02ea2b0c565800d001600a45678abd030e359423e8d8f0c1e18b247ec5690ac619ec442c46309dd08161bd816d028a46b496f83310a5e09dc2e8402b83f2033c0dd817502de22141028ac7005613b2102c1450a5646b41f383d5040922161ab834d157e075c562420582de05d4566814523de14ac5658471262107e6003817502de081409c82ed03f2221409781bb02da05bc04e859106620dec47e890703ae240247ec16f0376001c81f8c4903ae23fa442c16f11f623f481f47dd8792376a0fcc17502de013c57b413982ea05bc3ee813903f22214003809300fe2afc10f827706ae2c62442c1bb03aa04e40fc888502ea05bc09e8357157e23ec47e8023000922160b78009016e2f1427683570502013c0178195043907e609c87dd037607540b9817502de221454f8aff009e025c1ab813d1a4a087209cc7dd02e605d40b781ef02720d4c0fc8883110a2a7c04990db027907e61a980b725ca04f4296842c82731f7409c8007012613b209cc1f902722b22276c17502de0816425930c827307e40dd852b0a5a081409c83d715610816296852b03f206ec0ba816f019e08141eb884b109a2b2c5668005001a00ac9888ac687af07bc0b78023005e00c40c883d7159e13b431783c9121a243c002462f922e245400244ed9212242c00241f98fba06ec0b9817502de2a7c581809715a22c140eb8b0106f618bc276852b0a5a2c340fc8b0889db05bc0b988851106436c09f41f982de05cc1ad8b17110a220c5ba882910621f5c3d981f902de05cc1ad8b170ae215a42b181390a4a2c4433d8d6f09da11f4203462f82da050c198852b0a5e0bbc3174ad1869a16ea567cd3b03ea362a564c0e7027d2ace417877905452ac62b6856907360e5c0ba816f027a050c05280b7017214b42978ac315962b245688b75105e1de43e382a30912061c1e48abd006a2b1a3eec7dd01ce1f745598023156206ec567809d162a0bb42c8816f1886075c624c905120e0012621c16f17892c565598acf013a1f740118b1906a62c525e2c8fb11fa001258acab3159e1f74011809d162a2c66176816d02de0cc41bd8b18962b1f745598023159e014404e803102de0e8c1ad813b162a2c6648088ff00092c560dd81d504aa060458a84db000a0f641e2849c962b4a942ca862c959f04f409f83af0b02028a559cab10fba0bb40dd81d502ea05bc55f8b151566033c09e813f159a0e8c1d7834d06b614ac2928ac515a22b2c1028acf03ae118c33d8ac11c221fe412d4b1582ea05bc57bc84d109640fa559c0e70fb92ac63ee81bb02ea05bc1ab88191096213486f81d502ea05bc09e922f0286029405b8acf0a5e2b0c5688ab1211e2b12558c56907360e5c2b1867b0d3a20a441787d70ef20a8418792608fbb05cc0ba816f153e1f7440cc357009e1d7c2c081428fbb05d40b78173153e06ec0ea8571073e0e6c1c7856302da2bfc3ee8b0503ae2c0408d837b04f6096c12a8afd0baa066440c833106a62c0c0c381b70e9e35346bc883d10060c5435d91531632178c589481982de05cc57f81bb05d246fc58181871af20c3c6c447dd837607549814785869a0ca23afc04f18e916ee2dd813c8d23014497442378a5e17420ffc1050a4a07e665f8004837707fc0b981750d220df46da81bb1ab207b40f5820b04ee05b419882eb05de07e411b884705d2060c86d8037028a14443aec52f0c5d08de03b8c750b024bec0a241f984ee05cc0b88175153a01dc63081f8837736d434881ff02e605c40b681750376082c1068203178e1d7411b8a9c8ebb040c67585bba2720024063423782e205cc348837d1b6a06ec101816d04160cc417581ff15ba0bbc57b8bc715c62204103910f0012009c57485a50b7236446b9829d1b9907e60b8817315ee2b7457485a501a24b8c2828af10b7637b457641bb9b6a1a441be81ff03060e7c1cd839702e605c40b681e9046e1d7c03b878511022b7c3ee9257178e0cc457182ef05d62bdc56e818703f21d743a781bb0b4a312457447dd86fa05ac2bc913c8f0b01dc1be8103069a16440b582ef05d60b0c2ba8579209609748a6841d23a600123afc1ff0ad20e7c1cd839702e605c40b68175153a2a8c081834d0b222f1c17782eb154e) (ReplayFast.packedGroup 6 0x467a1ebc03f07ad2b2601f92de958f00fc97b4ac5807e4b6a561c03f178d2afe01f8ce88ae300fc2b84abd807e4c0255bc03f18412ad601f91d08b0700fc2c14ab1807e2e62557c03f16f5086e01f821a955700fc914420f807e083a554c03f23bd2a9e01f91cc954b00fc8f44aa3807e4852550c03f2319240601f918091fb00fc8bf4847807e45e23b1c03f0ec51f6601f909a805b00fc0164799807e36a23c5c03f1b011d7601f907c8ddf00fc6b845d1807e433a2c7c03f0f310f0601f83c0866300fc198458b899a4492237c1ef251d0ede0fa86ef24650ec639290708753081c0c9417d88fa41ca0bdc10d065105e6200928e807f00fc6e4417783ea44b201fcde702ee163c2c588fd007e17420bbc03f02fa05dc0bd875d01a605e43ec807e82f305dc0bd80d3056600fc639800b001206bc423403f807e1e2c1e28179000211bc6d741798f160edc0be8177075205ec069803701aa071c480403f8f160ea41d8803f02f20cb430a8329078a418a423c01d108d1bae14e86ea908f35146a388470dd505e60bb8179021923f63c5817702f623f425980d491fb23f41db8177075205ec83d490189660b4247ec78b078a22460c0907e908f351414e8d468fb30694639478b8f1642c23e9c00100711e2e0bb817b01a60b3c3aecde7003e36723a6c0010006166a2e8c3ff0ba11c36061829708f243ba380c611173517460be817b007116ee29781448ae315b40d68381066115b60d58279035915a60df823b0351141626a84db08e513c681983fe89db13441ff4471831e18b2211c31507e30c4477a43d7899e14a41e0439b874a0e8c158439786fa035a11bc5430dba09d42eb90a483ff194436a41f985aa0a3415041bb8a7e19e435c819d906e1a720b6c3d9093904e626485a50e1a023a025cf2924b6400a015c50d00471e543ec84f0804300840658022804f0f7c211402380462adc0b8816f11764c4a012c27b04b500860dd8023004205c40b9816f15b60344578802510fe2204002402582e205cc0ba8a9d0ae215b40038025004e4b8c56e8ae915ea168c0158adf03f207d42db8d3e80574b8c57a85a3050214145768cc107be20243c583f0804305c40b9802310fe05d454e816f15b622040dd81d500ca024c03b807915c22bb406890db000a2bc40058025004e2b7457483df1a7a35ac6c681f515be012c426870106b20d443898af915c649dc0ce802110522dd2011cabd00460df40dd81d502e605b401582e906a60cc4982813905022244011837d00560d4c0b682e9066204e4144828109da00248a691ad046d04e609c8abd00460d4c0b9817503760754982837d02da0ba41988ac1260223f209cc35305d2002c00482b080572af40118569073e0e6c1cb817302ea1f4c09c819903020f5c1a6835b0b7600ac4238aa715462aa45508ab5030e07fc0db8aaf0e9a19ec6af402b88e20f5c1a6802301a2055c01545bb87ae0d3409c87d3157a06ec0b98175034a16ea238c3d706b60d341d787d3027206040cc8abd037607540b9817508e2046c2ddc8fd004a2ac2238c023157a13b42b4839f07360e5c0b981750ea2000c0ff85d1154e2a8c5548aaf15422ad40c3867b120104e655e84ed004616ec55f85bb157a008c0b98175069a0d6c06881570056211c42281ff000a32fc2958471155500ae3e98abd09da008c0dd817300ee01e4558800d0016009465f80270a5614b409c817300562a9459145bb8fa62af427681bb03aa05cc0ba83d7075e0d341ad8fdd0ba223f21ebc02301a21d743e98abd09da0df40dd817302da48c42dd8331112200248a691ad0a5614bc23883d7155705cc0ba8aaf15522ab45558ab508c619ec90e8e109123226c448827b158309e401b475d957a13b401183b5075a0bbc1758abf0ea24534295875c957f055c09e800925f116ee08185ba9563226c448c89115620012552c173159e075c5938b2507922ca247ecaa51546075c55447d3957a13b4011837d037607540b683570fa64c040b681bb03aa008c1be84ed157a0d5c3e9923102e605d41988281155e15a41cb80090a22453409e8aab0a5e03d40818ab5155219ec34e80d110522ab43eb88fc8fa70ed410e800b0fa52af60658022920f0f0c2e685d30a5a115420b44ed8046032c003817302ea241c04984ec920f008c1be816d120e013c04e8051157a0cc41ad85d2957b06ec0ea8023120e0274982804f000e0df40b9889b157a001444882c304a92af68178ab19116075c4474891911a075c448489b9132226c0024907800e05cc0ba84ed908e2114002413982e62c7c5908b1d07be3792015c17303ae2cfc58d8b2b168e2d0c0c38ab0804705cc011816f0056001c985402b8056002c276402b837604e4011816f02e6075448388f915fe00ac98548f986ae0872015c16f02e605d454f802515fa009c583800d02da2b3c47c8133069a0d4c58281131606075c0c38b0103f246e45898b0b08ba00ac58692db161e2ac61ef8d8c805705d40b78173153e0f240158b0891f305cc0b78175153e009c5838009229a46b447c490782ea05bc0b98023153e06ec1d7828115fe13b40068009004e453456791ad160e23e62958b0907922c32276c16f02e64c2c011c0e70045081613f821c83f30e7c1cd85a321ea33020c8c37b184d00ae22b8416804707e46b1802b005e)) (q (ReplayFast.packedGroup 6 0x4442cb90d50d56052c31382f5026e14240bf869d105220d485089650eda2dee5008b2903ea4bca594c1831f9d1db62cb8627030205fc0c1836516264b1c6e18fb71ea23f4c0fb876d0df2238c0d985cd0086251443785ad24891db61b285970a7203ec35c88db0576118c3b64b1382fe07d41878f5c92cb05fc0c18964894b049c58a8b3f0a422d0c088888b0d5605fc0c188ef14122a0407d84a5153219f44b2cf1303ea3c02252c6ab0296298c59f852115022c545a181110b2e435450488ef01f614c42318a730c4e0bd42ba817f0c8a454436a856f07464b540694127962a2cfc2908b430222222c2cb90d50d56052c31385750a12049c4778a6314122a041a180fb024a14c4252872709d2118c33e911314e62a6432286d50ade0d740a88922824f2c5459f85211686052c4b2812713f6296c07d867b0949259658a8b3f0a422d0c088857f0aea232c471867b156e060c58944a5962a2cfc2908b43022215fc2ba8ab71c59049e4458345167e14842cb86ab0296189c17a85750a1205fc09384a512ca0ac41d18b290cf619e448d8a8506c603dc36a81250c8a1c9c53591130a820542594c17f0b2e1aac0a5862705ea049c252896505620e8c4458345162a2cfc2908b430aea142450089050cee14ec07c8a0d024a1b5439386310c8a1f2c4ff84630976129a252c4a512cb02946a044a58aea2c5459f8521168604440bf85970d56052c31382f505620e8c0b5888b068a04dc284896524c6165c0938b15167e14845a1811121aa129450084eb1c9512960c18b271c6d049e4458345162a2cfc2908b430222165c86a86ab0296189c17a81370aea14240bf81830b1a20a441987cb0e5e049409380a501520ac41d184a5140203dc48d816b12ca2c4e5948e3a92cb00046df44a58002060407d80f91136312406689ff0a6a118c25d84a5003e3e8a445cb3f0a42165c86a8b150d5604dc0a5897312ca2c4c4454b47979616325a1c18316852c4e09b86ab12e62c544608347167e14844b585970296189c17a850902fe060c33a92350d1a16341a4837910660ac4194872f014a2c4c086488b8306222c4ac8b4386924aca445c96b1182060c17e80fb0cf604442c68f1f1e7a3c4c41488330606118c889872f12d2312c054888b019a23ec29d8150967f1aac09b85d296532c9c720830f1c592c9e18a83111c552c9637c81b3056a2e3a58ac6ab026e14b42e94adb82ae042a3d8c01f009514c60c18adb1e2110be46d83c911a504de35583510296165c0bf862705ea0ac409b84e5085e14c4591442f86a215fc2ba817f030610bc55b821c885f10bc2e3814b02fe0d442cb862705ea0ac409b80a5162a1ec258dc00100751ec613f828102e2165c27284750a1200042088d4114c62a2c43b86e308921f7c539803b0b0213b42bf8575188e12da217c5c70a5a04dc27283510afe15d40bf8183156e213410e83a704c209dc2174137963604dc296852111c504de0bf83510b2e052c31382f50562029458a850900022c8c09b805d0186236c46980310f62233a58dc17f06a2165c0a5862705ea0ac40528b150a12000408a80c316362a04531852114722c8c02e8031144a1ec626183c90fd612243e387b0964705fc0c18b229637350458ac3510aea14240bf81830082213410e83a704c2039413b8283014a1aac2e5852d0a4210bc58a8a79150221bc4c983470eb2112434f80f510620ca440292350bea17542ec86d715092c561a88183008242740bf884d043a0e9c130827705061aac2e5852d0a4210bc0b8814b01ca0004061859721aa02942848b150eb2253c531887713362a2c22486e3163627a40cd8b25021a1f7c0668a728fbf14d423184bb1b2e1f7a592c59721aa06040c18329246a3c1258dc99b10ee033c0658a7300fe0434491846300d2398258ac59721aa00040c180f501f603e41948c49246a032c593442f8b0215d447188ef1092230c4738b1b089249cc41886f7100a17d42ea85db11ae10bc032808e829705fc0c185270a52052c0208b1506a22c8e2e582830439052e28f848d0a5614a4293800102fe060c2e985cb0932188c911835105060e9416982f105e60ba410e805d1646238c477887f11d62c6c266814b24e52c8e2c085750a12165c0c18171164a2ca451c8a8115261b842668b3f06520cac07a810d0cea2c8c3464b3f93d2253c54081710a1206040bf8d190222282459392f31e0a0ce41af81250362424a594c5750a12060c1a3869f105e20cc857872f024a03d41948d19164e278453e86e70c6218d436a8a84964f03d40c080fb1e0a272c0cf8930964b00040c188ad116a0d1c34f88330e5e049407a80fb0652226a591cb1d14a22c7e03c85e1085d2c7629b843700552c6e0c186750cf60cac4654b198302060c2f28256962f19d419544c189821e5258ac5290a4e174a072c17f01c92c4e0c18c4b0246256407a837722012c4617285a10cb92c2e17380e2961309d40474b0782ae0352582c10d069a0caa581c31b19cd2c0607380d495ff06fc0e1833095fb14bc1ad814095ef184469a4af588e6307c23b4aed8d5618b2570c3ad05e24be256fc4cf096d2b762ac807915a12b6e79e83111e352b46228842a959f0304061829708f2419a508c44d08b2481a507ca0f1422166a0c8c349066100fe01f8190959b00fc94f4acb807e) (ReplayFast.packedGroup 6 0x49c2c085750a12165c000818306960c0c2e58b230cea1a34020805d06f20ca407a810d06122c7c20488d711de14dc1a08ce088131db42948527024e142419f81250e5a1cbc3d988330b1a28e4528843708110c263b6852b0a52147c09385091502238c1a0915681931db429585290a3e03242cb817f03060444349892d14020c2424c8f4506263bca184c17f12c9049e09383091115049e06481270b2e05fc29185290a5e26e423a86a30d5e4bcc18181108613049c2cb83090c592596211849982fe060c7ae91591e010c2606481270b2e05fc28f852b0612268c24c81110d260c3c1888f008613049c29588c50a4e147c184492d8b2e05fc088869325e519ee2f091988933268c46289c30b2e26e4088869301f619ec78f40c98eda1264064888b030624b414e8ecc925b03240c18fb09117049c445859715d9222e09385270a5214ac28f88c511160c2618485d2911726e446289c30b2e060c4d18693022203ec33d8f128193049c2cb80c90a5614bc31647fd8eae1c9407f43098b2e060c1a583030d1a0de4184476d8d56222a0fbc17f030609fc0fb472b82fe060c0fbc34b0439032635581270b2e03240fb4727800200bc02e40c981920a1c35581270b2e06040bf872703a60be4314472781921aac09385970b5a18a2298c0ab220907de2e581218a4e18b2064c6ab024e032444585270a3e04840fb89c3118a24b41a38171036206cc0da87270e5614c4181472b824e270c36f85090b2e06040c186750d1a1a741bc8831106a201437c822712ee095c2ea85e30be626f2393c127118a060c1d383af06060c2619480f50ed907de090888b0a3e149c064850903ee06c40d981b50ba616042ba85090b2e00040c1834b16460c0c020805d0cea1a34140837906620ca42e580f5021a0c2414e829b0ffa04946a087270e5628e454087b7215e2594304924d0c6219a432c8a9292cb17542f185e11336259452847fd8b9616042ba850911de234c471869d105220bc3db90af0ffa18242ea85e30bc2230c46b896584522c923fec5fb249a18c4334865911d50c262e585090302060c18488ef0dbe0d0434e90f71fca17ec12b88c30456089c6e790bc8613172c0b8833f024a1cbc84288330b1a0c242fd8fe4861306040c18257133608ac1138dd1217907de2cb8183129e22fc1a081f70ba60d2c18186750d1a1a741bc883306521cbc07a81248607060c95941f7808207d40fb89288243222c28f80c9024e165c3498111024224b44a788bf1262251407d867b1e3e0a744b241218a4e174c0d981b10a3e049c28481210ffa270c46289a3068e2c6418183088ffb0484293851f036206cc3fe8a09119628044fa834102e21b7c2c0850900021a7c6a08759106a010402280f90df22164624822718ea01dc4be47fd8a3e04442cb86930a120cd4184830f0622126476043098222165c34983090ffa1b7c58c8b1511c52c6636f8171217a43dc842858d062a048a3fec8ef150205c407d8c4b1af6424a090c5270a3e06c40d981210222165c34981270ffa270c4778a0915020a7407d8f188ffb06cc0d8851f0222149c09385090dbe1ff40b883471632268c4dc80fb0cf6163478f883506061be258cc6df036a06cc0d8818103060a7434f8829106220d43db88050df2089c1848a0113ea25f458982c104ee175403285f3140a2c644fc8b258a6e0c2e21b842086130c241858f1e8ffb147c09388c51196238c14e867b1fd504862cb8693024e14241ae83a31646010409087fd0dbe2c9446288cb11c60d0414e8b158cf6375458a4b258dbe14240b88347162b49a485e47fd8222049c28489c311de2824540833f053a05c407d8d7b21260492090c1110b2e1a4c09387fd138623bc5048a81067e03ec0908d85062235ea3fec111024e142436f87fd118a232c47183410cf61a7441a86f91baa0c3c6c14b138302060c13b825692cb05fc0c1894f117e04dc6a080f5061e01040fa893112521dde1a58329074e08723b6c1271356270c1a385090cea0c7c3bb858d12aa20cc591872f00820492064c0c903021db444585270a3e259414e8f8692cb049c28485970302270c46289b9068e1a7c419872f024a01040fa895516460d2c34989a3022219ec784488b824e0c123b6c0c9024e165c07a84a5053a0c3c4d1862d03060cbc2cb85270a3e1a341bc83290a630d2c2e944a583023e1a182c5970c5903260c08ec7024e000424c80c883ef0d2c591414ba4860a4a09bc94f0eb222fa093cb15167e049c91a83490d56165c0a5800102fe189c17a8d0f0561049e59f8521162a052c0008183024e12940fb81370cf6238c1828313062a045c6878eca860b2cfc290814b094a07dc09b867b14b62c54471812716860444445859721aa05fc0c1853108221d6423e8f0b03ea3bda09bc1f7162a2cfc290888b1686049c25281370eda04442cb90d50d56052c3138a0111960c140bf818325e607d4787430594020004275811701f231242b786450c8e035c0738ee883ef2c5459f852111162d0c09381110b2e43540bf8b7b0a12222c25283450d3a20d458a8b3f0a422d0c088812712ca1b7c14b817f03062c4c9638dc31f6e3d4418281f716491db608888f3150a283407d867b12c904de2528b15167e14845a181370cf219dc5004137911612941a286df024e2c5459f85211686))) (q (q (ReplayFast.packedGroup 6 0x1b740c191130e764b9c4208e030d722c5c4ac4043850e0a241d782611252370442788f70e7201a437b808f0112110c0208043127246b445f4dc58d5a0cc26e0c289050e213c8ea88f69b7b03241e0800101aa45ec30482871b63170c8198dce9b5b30140c09163257a19ca6d5c4390dba150c3d94531898e14c26b2c43f0a2635926cdc6dd06de449a6cac4e105f619ca6c3c2f9223a074a3d9c51309861f843d987ea9acf05c45a58b6516aa2d1421f86dd0a7e146c1b290c89a6f1b7429f843f2191344687486bd86d61af2595cb3501f62caa30bc6170b35120e21f83c90156120a686c53f0dba0dac31c8de1219133f636e853f0c7243225a3c3710d7104965a3812498af154c4134a9f88aa0f020bec3ed02f92a763069240904f183494c47138252451a388c05d22ce017a387c219081e4a3a37fc44d08b602021fbc4af015f12d41e0405782ae4362026d0d3225e0d340a240199b62365400c8d670e2636b400b83c32549006654e80190e1e1eec6cd80190e221bfc3898dad015e361c0c083c302e205d46868401009a34dc02b857a803302bc6c3927708f21c4c6d680a500320f6a057c3f7035605cc0b882b31b560a7468880ae87ef2a744138dbd08f21c4c6d6846102e605d40b7800d216e00d401983f7155a2ffc54f4827859e06ac0d78826953b36c42518dc1261230dc0d78a9d1ace315c4138d8698af4c246d884a318ae370254ecdb10946370498482cf093e4432058c4db078100660b9817102ea3714058829708f2006467e9033006a00cc2be8a9c904f05cc0b88f130316209c0574f13853a36aa788c52d078136f60b98171205202c2389c0211b621c4c6de84791b2a15c600480e7018e0ab415385709b7b0084389910d093e119c3dd90470e2600240738db1079a0f9c1f6803d1b7a071c6ca47139ace36c423e8f110e261e7c01083cd07da36f45c88d95803e3652788c47d24ed3c0690385ef04fa3f7277bd2750ada0cc277ac24d238d3b2e2a485029d83115c2e74ea589d63f1a70fc587214d206e0a3849f01b51e0e198878b1c3d0c5e19a828d10361e0c18b4e0384d60cf41d04d3d811a380c69e4e618d3a43ac2424e4186ea211a260c17309812b0e1a48ac28e53029c19f877d0e52048a71dc685216538de2a5844b07812ace5ba80ad156523f613c83b5074e23f2448c3c3112138b611d81a68f2f104c3cb4e2b87460ebc12a4e29878641aa708c22b20a537b600a92a28753081c1d481eb03d2065c8d582791885379e5668c6a9bbb301416386509bb7471c164838101a5375600480e71b9d37461fd80389b9f00f401b845b07fd373689a84fb18660c9c28881109b9307ac0f48321063608d41984dc3896640226dad13b018536be26a80c29b5302640404da7850e0bac1984d9d8152145c4154d979ab608726c9c6bf0bd5159e07b8122876701a41b6855f0ace0eca6c8c1510e6a363e87b858c804f10e40134c198dba0cd433e909e8eff151c03a85dd23451da684487690461047608e807506da306215fc6b90efe0afa092c51d068e04926c6c3690a8a05526c4c3830da92c9e7148b271c5936162e592210b9d360e1b988469b030d3c19843f182160f149798a03123a239407b8f0107e23bca6bdc54d09f935e68f18707161135ce2ac855101a935c617c833090470d1c4114d6f82e214746a9858c9ad70a1c2d791a49acb130c1e490a89abf16ac6554d4787461a9c36b4d4587923b8269fc66d078134f61b181529a7701a4133808e9a6b05bc21e806b19d1343e2318535249533ae2a880da99d315146314ce781ee15041e54ce18a4e32fe22983c098e7001c216835700b9314622085f4804f14f40134c4b87be12a2623cb750156145493c882e96131124584453185be14c238dc71b21ee2dd2621c34906ea0cc23ecc24503da45b41b987d88ae315c40694c2782c6055c03e81ed231e0cb2610c4dd089a0f0260fc6cb0bd130764c48a4b0bb229524f0ca4713c2471260cd11502a93056000803708b600f2609c6010b6d303e30085ec981b055c0694c058192000417c82ef05f630142bc8aa501ad301617d82ef01ae303417d82ef1809303617d82ef09a6035a605ca1308b621924f0c9e113720a345004c098aa61a32603c92b030e254a602c0c917960f025ffc555096d2ff646788df07be235a19cc33901ee47fa5fdc07b205d2fde06b8bcb8aaa034a5e3c287019206040bf84d505ee0f0430081d2978b060492746fb82a21bec35c4b9b8dc609cc3aa4b998a82151c53b4b7b82fe02dc1584b4381b603541b9911e967f060c197837516092c9600f801b1d492b5e56b85e8962b165c58a49c38306270c963439b81ca06040bf81830736095a58fc2ed06fe0b4258cc9dd07be273258ac4d709a211ca576c5c30d19270e00f8fc292cb060406a913301b524b62cb84730a9211d2471d0f10319120e2318ddd0905222e06485990002017405c812921851db60bf81810192000401782f701d6074c1e0827f0e5b112c02f46af8b2e05fc17992d68d47000450080f9189114be22984550b6512664a4894b0b3e24d2246ca4d07be288a1cbc39702d510260c1815f021a021408584f906ea049e1a7832a81931db429385290192049c2e94309941a17744be40c98eda147c24680c8860712cc2b741278eda14ac29485270a3e) (ReplayFast.packedGroup 6 0x6ec8d78039019a0434197838722e20a8416ac7b11e090afe2e3847903de0f141e18287035e2a9c198884703a60ccc1058111035a46840b5917107e21d7c15092f500961e941f583e907c2294c43388d912261b7c022880e85432a0c50188e5150e292448e82a10cf2150c07b8d90849f0be432385e30d9a06b40fccaa7011106ee0e987d9043905b617c82870c120e842e384d9078641043398169078a000c02183c102da0294060802f0d9614cc2e383c50b2a175414382f90c5e093c19982170696074c3478fbd077606ec51d88d5146a27dc07d875883770f141dd81990c6210fc0fc8649034a00840dd83910542143416a87e710661a7c4ce836f15350a865018365150d07e621f83c507760afc36f851903f21a7c1c7838b105e20cc3f3877905aa26ec44f82a085ab0f141e192f507d6012a15fca9b13d627145058a8306d60b54146867d057d093e36585330c6216542ea828706620d7439e8ac9049e0e041ba865301121a3c7de8549030a1d7c0fc89eb10f2271447882d5008a146c41241f98a3207e442d88cd008a35020fcc33b0d3e20a441790a10ef242244e481f913dd1d7e4d68a3b121e28d44fb8c5313a51cf61ae86cb0a6618c42ca85d522f617bc2a8854b0ca60dcc01081bb1476218c4c3890f146a27dc034873c83771d7c46388e511e2238447a88cd068214340dd475f887e146c3af80451a8229d454d84bd0c2d1d7e43c885b10da21f41a381ba8c5f165450788d10092011442f4169878a000c1ab852b06620f040b680b902d21d7c01c4169884e05a4129808487430f141e185950006010c2e9862d0a4e1364820849d0742105c05c805100710e861e283c30006149c26c849d082e0304017805a809323446a08a26808718842e28049069e010c17c82871b0e2e7419840438086000c1d0862e8d57138401e462f80860f0c00183ff0c5e00ec31780430786000c3558d951b9d1aae14492ef0d56012402185950cca1b2c6e2837306ea194c2a885ee8ce305d43f34049809219c4355c6ab078119c602183c30b86012430f89290c5e17140f586210006065c35086711fb63d8c7dd8fff0622256c4d28187126519c6024862f0086000c1e183ff00760a24350893b0ce64bbc3658dc50c3e19c42e185c50c421eac1bd837d0bde152c08988a3132a26ec4a38a3512da297448e8a8704ca0cf416e843f0a26130c55d493b85f60bbc5fb4929809218bc02183c307fe000c4af89291275257e17d895e9277012435583c10d421ab430480430c4219c431785c51276000c0cb83c50ce63714365896115920df42f7854b02264bcc51a83c914b9258602487ab0c5f171431082f9050e361c3398dc50c12093c31781ac927724ec4b08187136a0f244d6496192ce0f244b0493b92820f2449d495f80060f0c6e749378d821b1433983b50c11228e1e283c325ea0fb4025489f9376280c14689e28f57010c00183c300920ffc2ca8dcf00760bec6ca828925de371436686ab015e194a338c043078601241ff8621135227cc33889cf051a1eac17c82871b8a18242e28bd91b0d1eae1e183ff1352000c0ca89370b8a257c0c38f548ce3010c1e1804907fe000c89f862f12520bbc3d5462f85de18841438dc50b8a0b2c6c3404980860f142bf857709a6138426e86630ce236b40248a19113e27cc0b982df01ae2c5c3178287034a18246e289830b8a1a842ea835d06fe257c27e8a2b04c6287429f8c188093198c27084d30092035c317c6711b3501266d686710c42010c00192cb09ba138426c84d3097215dc2bf83c5050e18246e285c30b8a1a840f58d8709fa093c0d6837f06fa17bc0898e1f15fa1d84451896711ba18bc51889fd14ba012407c8b269147339c51a88a312c223544fb80fb05be0cdc6ce4ce782260f141e1843f07924bd448e8a6d12da280c54388e50dba339a6d6c6710cc6137426c85770afe010c31083c5078626a44da8dad050e18246e285c30b8a1a844d68d8709fa0f2412789bb035a4bd41be81129b5b138433884d301ae366e58b81a904fa0dec6e24b1789a64af24a9c2cd0c39185e36e90c88087188430b80430002187c8514929851200ea3d5c2cd1b891dfe4e389af1206110c4bb474f980e061c47d897512c6110e1b6877e8087185c0bf8181180a0224000804308860e8627083a088873014064867307821914323855b01b506de32380d68087185c0bf8181180a0224000804301ba06dc1d0c4dd007906de602861f01ba05fc0c08089000236c2021c6171b5a03240db84e1078212d402141b78c2e36b40db80c917ee198c1e041b79b5a19240214089850e074a021c5971b5a194c3188c050192198c30f83c10a660b346e2828904fa010c42a89b71366271c44989770976032c1b7890323aa1dfc39b89af0f9e152c25384631371010e6e2827d050e0a2413080c9078214cc2e2817f008625d44a8899f10f622e419e818705ba05d4065807f124e0db48ea8069222635243aa40438dba3714143828904c203241e085330b8a010c6038953132224ac4c68853111e0cf425d82dd02ea032c47f83710742449c3d5874f0952007c0db40438dba371414483af04c203241e085330b8a05fc0c1836f1b7a032c010807f00860b740448443067a061c6cd86f90e9e210c0db9089045608bc734444391f64754428408985ba)) (q (ReplayFast.packedGroup 6 0x29e14385c7057e18242ea81bb066a0a7c6808cf51a3a2f9468d843f0dba0d9431c853f014e2fc465a8339008201141ca8c3d15aa17bc03c80a2853f0cd416f869f105220bc850871d053e410c5f0429f8efa2f9c1b286790a7e1aea0ddc2bf1782337c6658cd919ba331c19f86dd0a7e1a7c21f90f70981043e15f82870bc2178c2b791b3015a13f40c2810f03760a7c6658cdd1852334463386df19890a7e19a829f0ef61de4397882f0d3e30f45f280a70acd0a7e19a82df05460a7c053828d176d048e2ea838f024506ee5b18b0d168a2cec6298b608247171c0918aef1ace2d7a091c5c7057e05cc09180a71de23b740dd83071a3a337c1898758860f029c0b9830706260fa2183cccb19b234dc66341bb8c5e0c1c1ca8cdf06de319a091cbe70e7a0d945e040d985422a7431682f91b06390405691af065e03d40c2884706ba0ddc1bc860b0ce615fc8b185d502461d7c0dd8055057e1cf406c8b6516962d7c69b8b5485430be430c81f8837732646458c1b1902326c28c8547087e185a091c2f91b06211c1bc8e410c6219cc8b1857f09b2015454e82bf015a06148d7832f01ea048c0dd80d9192e326c31c8c7683772d945af86391675048e5db8be10c722f9a06cc2df067e029c09140ab850e171c30482f9008611e431683d5153a182c3078d950ce6458c2bf8577070e015406c80aa8247426409140d9908e360c1bb80d8815b06b40e9405586ae01540a280c7002a06ea055c479018a0afc055833b054202b45a08b59071603d407d850116ad02b619d8479018a0afc15080ad067e0b7c38d8ccf105603d407d85011a090a86056833f05421c6c1c88ce319ee0f242448ee107423b5a1c8c0ad067e05c41c88cc9072612147778edb07431f24189873102450e4e2318cf90e5203d42804391887e0e4a150c0ad02e20e441508b5116d20e4e1e48d692152128476f4391815a05c436f838b1046350407a882f0a021f1c24483c908062d343ef8b4e867705c423c82bf06762cbc59b8b2d16661b7c411843f079220bc41987e70f8e1284240433b88f20afc054833b07420e441c9875918fa03d407d850119390e866498c7b192215bc3ac80f7182d0e4e1c888230eb220bc07a87c70a0212242428b7d0792118c2b78cfa872332941c7c56f2366036219dc0a902e211e415f86dd067632446438c9f0a7e359219dc6dd0d6202a423c80c510461d646a0882f21ee03d43e385010912121419d838f080614fc260433b991e118c64640ab88f20afc1f0839123660e8436e853f01562e945d68ba315c62e8421f833b24d21302055c6dd072605cc055871b17b635945e843938dba11e415f8aeb15d22be4573843f07922dd433c8de31aa50e461f083910c7214c41d04391976a2ecc5728bbb07222e7a1c3c2f9008611e4316860b0ce6458c6ca860f153a0e1c06b835d056611e4143833106ae0314553820b0aee1b54423857f0b8e0f540f784fd0f4a0e4c3d583f10742120c1b280ab15cd0fc605680a916550e4e77f8f1d1a2e3afa1c3c2f900860a1c23c862d0c1619cc2bb857f1b2a183c54e860907260fc48d9838706ae050c8fa820d0fb219f21c3c043050e11e4316860b05f2458c1c98a9d0ce636546c185c70c12175433e9227070d1f663b0821c870f11e406282b3070e1eae7788edd19ae3b4a1cacac9042e0e5233ece1f0bde2b24105811a87e3360c14384fd0f490e1e23c82bf00420e1c05680a907e22cca1c3c479057e0e841f0853f070e422441e871d0cfa10fc5d280ab15d51e96089837d06620d5c0884055809e015401c439385f2010c23c862d0c1619cc8b18d950c1e2a741c985318ade0362241cba517564c645d143938aee15fc14385c708f20f5430484fd0baa1f741c985310f561e94241880e8f571f643d5853916ea20dc84447d9901e1c6c65087d91911203e5b58b530fb3118c1e48ffc8a631f741c9880f0a622dbc651839119f514c63d58b75105220bc850871d211214c43ec480f8fba1e9469547dd8a1614542898d048fb314fc5b347ab8f562ccc59a8b2d08c61f741f847ab82e61eac2b0843f2112320c642883d08c649223d5c6dd070e432429c8c9c8f4b1e94844883d0e3a1eac0b985310c2e10fc64347ab96d20a845b68b5108c61f741c347a58a7214fc68f4483994a33fc693817309050e4e1c98c9316b61c6c6834393872632446818b59195e344429843938726323c5ab871b8e3614c21c9c5390cee422441d883d21ee1c7434e8b750726038c597475f82de05cc586473d97aa2f845f38d37179919f65748531174518be317835f06ca32da317ccdf06d6329a1f8cb2f165a34dc59c43e9867e0b7c41543e197522f5c5f48af107222f3a1d0cbdd15f62f4c5d78bf507230f24623424f887e093a1c7cca118fa2ea45998c830cf202a46a2438b815a1d621c3c53f0c2d0afe15f83870a2a145c5ed4387857e2f5428e8d00857f144c28c851b17c90a865ac843f16a1093e1e4840683f3356c2cd818103a505a6021859502d218b20b6c31f0d1d05a61d082f909b219cc0b482cd059e07e20b4c2870c120e8417c84d90ce6093c0b6857502d200bc06982a10bde0e0403b821b18e90a8603c842a82d30f140b682f909b219cc2ca82870c120e8412786530086147c38085750b8e0f0c82081690006017415f83a317be) (q (ReplayFast.packedGroup 6 0x1a8454e862705ea02a40e083c30b9606442388aa703fa16dc22984170a4248d41bc882683830d44101833106461a3c24181ec83231a842e5860d0c4e19b4932818f078602a454e82f5071607042db83fb0322086c20b85750a42457a0c8c60d0d42189c2e583c5153a0bd4054866d038216dc1fd83a100060d441d3821d082a014c55b803703221b243478ac30589070605486a10b961834313866d078a000c54e82f50b6209fc84e8415081e014c55b83a1007206440e082c487171a842e5838b0436084c55b912b0a9606421c5c6a10b960d4410e909d074e09dc2db85eb21f611342e8929b2469063e1e18a9d01520d4430686a10c4e0bd433a80f50716172c1ce83db090631ac0c783e909020f842ce92650b6e086c1988417109a098428485750a5a1b642ea90fb244642ec0528065090e1a643ac883111d220142f94487951a35e443c418f86a2163c0c783e089070e0c01644818c1a1a843138a9d05ea02a41a8838b0b960e741ed83e907860e540018c6b07c2111e10d83f1909a00ea1f4cded154e07f48d68379070a042a1f0c3a706f20e1410e805902150f6e1e186a10c1a1a3c41383250a42086c20b439d8d4218343138a9d05ea02a41a8838b0b96000c22b840f08a60e743478327213a00ea1cec5cb08a6103c22b858700060e742c7803a87ab176c55c439d85ea1b0c1c1867318d64b621c5c6a10c1a0a0c3c583310d261a3c36386c90d8613cc19c85870c0a19ca19ccd3f0c1102a630686a10c4e2a7417a8675251e173422a838b07860f141d08339078e15cc2ad838507aa1a4c91a8417078213fc02084b909c2137433180f5020a035c65885ff0662008419983db024a289c5328a5314ea22dc38585170a7a10e4054839d17e10f6e46e88f111c2234446c86df0a2a1a6429e84391aa50f5619c928f07160f141e383850d421734306862708aa0f0c0018a9d05ea0d241988607050e0a241ca803a878f1a84306868f104e14842a7810909fd0ce630686a10c4e4a3c2e6845507160f141d08a9d08aa1a8430680db01aa13841e3868f104e0d2456185210c0e17fc1e084f906710f1e17a837f0c8e357c89f81c10bf61b621d0c4d307424abc41343a18a4215241e0439589ba0ffa0c8c827243a1b240c8438ba51e1a842e684550c1a189c54e838b104e1484046866d0b560f040e0854f0727152406d438f8a2a12248758698870f1c241ed82b0811b4a3c1c588270a422a74350860d0d1e0d2404684610b9a115431382f50e9a41e419d838f070d0e2e94786a10b9a11543068627153a0e2c290854d0782134c33183918b36060495e438ba51e1a842e6845505ea183490e834906f20cc430385ff0716457c3318306811b4a3c35085cd08aa18343138a9d05ea166c064808d104e48741bc83490662181c2ff838b0782198c8af438b8aee24da046c60d0b3603240c0808d093e41e43a6928f0d42173422a8627153a0bd41c5868f06920cec1c78329211e0ddc06d438f89f2041c1e084e101850e1e22a8329070e0ce41ba85ee8717127c306928f0d42173422a86270a9a4b341e043878a42152c27f42c589c2036c2a783c0854714f421c86df1add023694786a10b9a11543068627153a0bd404682c50a420a8c1e0854d0d1e0d2419d42a38d4218343138a9d0cea12e427084d3070e0d4c2cd8a59054622ac05488de870f2a7430686a10c4e023417a833b99e20ac2162c2f50c1a209c90e837906920cc4072859a811b4a3c35085cd08aa18343138a9d05ea0ab416284b9011a209c90e83790662181c49b830787820b2e064859a811b0b1425c8a9d055a029494786a10b9a115430686270a420f042a4808d14b2166a046c455097214841e085490a9e13e471b856b0aca183433a84c3098e0b2c34c882f106220cc3e386f70e5e121c1e384170082161418392e50d222c845878b5d155a01ac136808c860f237c2cd42cb85ea33dc53990971abd0b1654e82ad014a0b2c052928f0d42173422a860d0c4e19d418385210782134c16243398c120e9c8638328860f2a7415680a50d421734306862705ea19d4413921d06f20cc42ff86d90c8a0b12165d28f0d42173422a860d0c4e2a7417a85770596209c36489370c0e0cc2165c6a10c1a19d42a482c58b360a8e52c8a7312d20d1428a8e6083831a843068579038213e42a6868f15860d2484782030b9a17fc30390c683830bd42bb8827243a0dfc3608ac3227e0b4430381c10b6d0a8603084cd1bbe441214fc2cb058a0cc2127ca91062a1ff20fcc323066106e62d181b8837709e41bd81a504ad05a6094805a82470f140c18dcd000902ae41e87cf0951029e289824e80ab010c0b48055050e029c26984d909c2137433180ab1b0d036631c86bc81570a1c3048577153a02ac06b81a501b1043e2bb857f09f9036614386090c5a17bc2cb85d30afe387c3b0907f082d031622387948157178c8d981ac814f0a1c17c80a680ab05a414382f90156015425c80a7814e19ca055c28705f2357c053c60b03f1015614385c702d2182417c804301560a843168a9d0c16183c33991630afe15dc6ca805501b2031415f80a71932322c5988c81192e2e9c36f83470d3e05cc21f88330fce14fc29e8c9b0bc23252053c2870b8e1824091810f014e2d945b18b4b15de2d7c5aa8b450dba19e429f843f1add) (ReplayFast.packedGroup 6 0x302c4848a2908862602183c4c3097a296217ac42507810b2e1a5821b16450b1628c851b11dd05ae13c803a81531a8c07d80f71235012637186e11511000e30686a1153a189c17a80a906a2000c024828306620b141bc882702d6152c227859b0302032415fd2cf078105ae0248a9d01520a0c30686a10c4e0bd4001835106620b145618377059605ac22e838706f2209c191818f0b8e166c19d85ef1b2e032405292ef0082013c19c9265057e152418388cf11b6230c46b88f31192237c217843909861774686430782e235045318a2514a228e46d58a9885972a7405483510c1a1a8431382f500920a0c1988003058a0de40c785ab0bde4692162c6a10c1a1a3c09b86c30d8e0b143368605060d0b1630485870ce5063e1c183750d1d05ae30686a10c4e2a7417a80a906a201242e3816b00022c8c02e8b7b01a505ae30680030b350126001860d0092166a070c54f06ee04240b540498d42172c3068627009219b4001926505960f1c54e80a907aa0e442ce835105ea06041cf833b0b6e029422983c10a6604dc19290fb031e020c1c780e114a22a2c43b89e9133601b40cd85db1cf9063e0bf818300a6213209bc6930a9a1a3a070c675026e20c440280e110ca317452540e18cea04dc4188805105e1c74070818f04e60b120c7c8e714de21cc52f8171087a063a070c3510f222dec3c58261058a22c453782e301c10b1621d85f8826f49cc162882314b604dc46d43d58cda167435085cb06a20bd4306858f20f2166c19d909d014a01040298ab700b21b24347832507c23504461884911ae0f5447343e194a22a2c43b899b07ab01b46a742cb8c1a0b2a1e3c44b1c6e174441343918c1a1a8431380490cda000c1c8859b073f1a842e580c90b6e114c5508c5707810e46024859d0006183435086750b3624f44a1894f127e252421d853d031e0b141cf8831100a17e21c7d07507170dcc168432586ea00b2108c2e3189a33020c8c3850109031629e90f70189012630686a10c4e2a7417a80490ce6456c0018390826f041c3c840498d42172c0018a9d01520d44306862705ea198c02483310d861a3c1918137156e365a09bca9d0c1a1a8431382f5015201241a883310d861a3c192882709ea15241c740498152080c1d3860d0d42189c33185cb0092104420683c10d821a3c41384f92535012605482771b260a0413f860d0d42189c33185cb00062a741a882f500921a4c34792350a9a38dc322864721861d742cd833b01ea0294041813714de264450b8a4310d6250c2ed85a300da3ad209bc2f501ae2dec09b81910eb2298c528899b10ee2a2c25d85170a7a0f520c8c8e717fa233c46188d70bb6168c807418f89760642024c0a904ee364c140827f0406084c1d3860d0d42189c31885cb00062a741a882f50092063c0a3859b067603240528329082e03d489a844b08a6084432492b101a62dec1f04211828e01fc5378991142e290c43589430bb6168c0348eb4831f012435085cb0152080c1d38003153a0d4430686a10c4e0bd42cd833b014a0ca407a9135031e1d6410886451232040c46f421181ea1a8441383c7020e0e2a0c7c6a114e6248c95883c6809302a4140827f04ee084430686a10c4e198c2e58003153a0d4417a8675031e0ac405283e90d161b04323859b01920f04024844b1036111c5318a51133621dc5408a8b097614f428583d4888f03d43ac844709761454162882f10621f1c402848508c629e450d8cc11289111e48a810311b50fa654e80a906a21834350862705ea084415880a5226a03d413b8663000618c42e58827078e13cc0838e370b360e2c1f0c3a10eb2294454c844313350e8647988c30886235a1c5c9230eb222ea162c5150d31064636f85150589063e0548203074e4a6a001ca9d01521834350862705ea0f0c1e2818f03220124001838a873b15fc2c38416871f0bd4306833115860de441386530ce615fc94e438b8d261a3c2a684ff0afe160429086730b961afc09ec2830c1101261ca84532581000e30686a1153a189c17a80a90382000c1a8804906ee2a9c2c784468093064430686a1153a189c17a80a90382063c00183510cea01241ce909d074204f42e582bf05060cc45618c4306ba0de45ce80d31b2a472401d86310baa4b8c03283e907c20e3c2078a9b14560e2c51f440f8a8e465435b43e994d2276c48b898f1282151c0cd82650ed10f861f088bd11a223d446a84c3087e20e21f0c3c507860f841f48117081e11f400f8e46881f0f0c72143e987d2007c79043e988fa007c79543e1878a0f0c1f081171e0e11f478143e1878a0f0c718847d1c690e8630686a105ea07041ce909d078a0f0c00183510742209c1bc8aa707e10e8629084ff0af2105a1cec35104320ac2024c1910c1a1a8454e862705ea02a40e0818f078a000c1a88675055e0ca484783a706f2087402080490f22103c06183a10ca63652024c0a5071e05bc06980b700920e745328a9b14761b741edc5471ac90e766a088dd071623521c7c917124a243c485838b89860f241c742c58f2a43dc34c41918c1a1a8431381910bf619b493283c5058a1a4c34790750a9a18f492680da818b05d425e80c4858b02a40c886a1031e2a741a8860d0c4e0bd414183310cda49941e2837906ee2b0c41382c5072613fa162c3c50aea12dc06d41918c1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7e7da8e82871f08ac74a438b814200040c0818304b209e437f803a86a3165c0bf835321fe0ac20bdc18306922dec0bd42238dbe05bc0c081830d3a20a441a91130df2054c130806504460d421b2c18301ea03e4194834d11bd0d461988e2b13210d1e5068633140d0cee93e8754864b18cc31b89ec860f2a5c31c89e6859703ac1e0429981d6035211bc45d0bd1041e1ba8e2b0651021e35080870b2e023c34740ab83020e2a047c1811685021e2cb80010cea18c432990b3020e021c0478919124e14fc36e80ab122a12ec11b868918920d9435c88410532152c0648e370782243421a84510a2619c442542378976249c29f8597030619d434a891b069e0dcc194850b08c603d427792490fb502ae083861f2165023e0438107216630142cb86530c6203242cc8675011e0354270823701560b2c2a5861f14ce430c07a833a859718c42cb8653216630140838087011e0dec06a84e1046e02ac0c186750d2a0d3c19480f506760c9211bc37b0192165c0c18675086a0f042a58695069e0ca401f8ac901ea0cec547844910f502ae2cb865321663014047837b02de041c31881830cea02ac34a834f06522b2407a833b14ee2a1454784bb0a161b8c68740ab8b2e11e423990b301aa13845cc816f010e041c31880c90cea1a242a58e370782113c27f80f506760d4453b8a0d151e144c25d83630dc60ef2047c1070d4a021c08390b3180a165c3298631030619d4055808f05960dcc194833101ea0cec4a88285046d0b2e8598107010e02ac06485970d2a152c14c83c108a208de03f825e833b12ec1838a16811f021c85981070156023c03f845100ca188460285970ca618c40648675033a08dc90f854b07820a6627080d4846f2e640b7818306e60ca419880f505020cec0a789c7133e2a3c4ba873b05ba0db43718e02833b114402182890cce0cc41e083730a96487a055cd93089e17ec021408f84be021e0bf90b3020e188460285970ca618c406481830cea02ac34a855d069e0dcc19480f501aa13841e0808f0bde0214043877f02de2e6419d8a55133e47141b6807502a2444c39d819d12a20b7411b85c512ea1d3c6a48e02846f0b7452a899f00ea0db42f7817f06720d1c14d8e70833b17bc1b9833104c205fc6c18da712ea0ce419e8d5d033a39c2043c0850bde0dcc198817f123624644938911120614d447f8087238a0dbc2ee88f71b06369c14288fb123e212c19e817500da08dc14c8e70811f06040c1803f159202049038258810f2444493843504c223fc1b785dd0d7220fc37b8805010e212c036808e810f0a240438c4f123d02ae2cb8653059a02aa0cec2990ea902ae08386892166188460285970ca618c40c081830cea02ac0ce816f17320b2c1c786dd06e22d1c42090a10e7605540328f0104b20e843bf835b066209841cf844313f24b9c49e439f92fa4b9c495438f8c6205fc0c18a0d14aa271c479895106c60cd41ad82dd068e17145648975133e02143a7807503ae39a21a3ca5502de06040c19207151e2e6c889815500ca01d412c899e8597067408390b3180a165c32981830cea0d1c5068a5511e60d6c1988da704fe09e4903833912ea267c042807505950d1e5cc85970ca618c40c1833b06e22d1c07a88410e760554032811b07422c0457e419da166041c3108c050b2e194c3188001030619d46248919124e22ec488890306ca14fc1ad86b9066242840ce88f71b4e09fc13c8285240e23ec042833911fe212c03682cb83ae3a3a0cec2610dba0d9401092e68157165c32980d5020e1a2431880010cea02ac0ce82cb0a7e0e3c1a386310302060c33a8371168e03dc42089f90e76110c0aa897d00ca3c0412c438f8cea18c4165853f015603542cb865300020cec1a3cc4906ca1ae441f86f7122206040c18035006223dc4258081087a09c47808259011e01b447f419d820e42cc53b892714aa067425d83258c3e299a0cec689141a03dc1b18a770a82054439b87cf0c620f9425440ab815629dc4938a0d14aa28a42a0836301ee0f7c25e815109521f3c39b40ab864a0b2c05589f1033a2422165c91913fe067607b833a8157000425e819d189224441b283df01561ae20cec4bd06762d1c07b883d13f21f3c6254107a166165c3298631019219d4347868d06e6035427082cb1c6e0e3c083839f064a0d1c0ce8a2514e6248c52884bd07be02ac5a343479176237c1928bfd119e2d1c25e80aa820f060c0838784864b157c192419d871e03242cb868d2166194c347837301aa13841658e370c6219d428e839f033a0c962b0853f0a860c9450b419da166165c347868d0ca60dcc06a84e10596032471b839f0a3a0d1c0b8838f0dba18c433a83d5033a2d1a1eac91912220e44484439f8b2e060c229875d09f20ca494d8349073e0e541e8862c873f16ac2e6438f8192165c34690b30ca61a3c1b980d509c20b2c71b8631030629dc4938a9914aa15040b786df071e0ca494d833306920d344ba89c711e614741c88a2908a600d44a882dd030e2acc53383d123060e521c8c4bd07be10e41c3438f8dbe032471b8a5509f2041c3ae83c111e628a421a851d097a0f7c1c3d20f0f250d464868a3d06772e641b886fa867330746cf85dd0bb62a3a192ca431222295425e8838859742cc60285970d1e194c1b982cb0ba5021e043845108b6) (ReplayFast.packedGroup 6 0x2a240c085ed132e113450f82991292066c2d28fa68533112c000844d07b2161c2cb818102fe074c07380e517f106e615c85870ce6060416885d502fe0a644f38875057a17b44cc844b089a173c51181b9129609fc0e941b984ea066c16b81b8857b00040c0818304aa0b0413c85cf08a600ea15cc181030611441a085ec8533161c339818102fe0a642d082b90932074c13f82790bda112c2e742b98302060c22684530bda0b042e7429983020b442ea843502fe0a6442b91e3100642bc15c82e105ca268449781d301ce039215cc4bf0cbd0a6625f818103060b6c31b8eb71f4e3f5c32e8229103a20148f185f710a6098412a42738092035c2ea818102fe27745388a6f05b609cc4a181d304fe039c01a802f04c209e44b480e5142e21ac4c889b70b3e05d48f18367067a4202139c2db14de175421a85a104e617dc14c85ed132211340cd81b9142d0a6640090f7101600ac8e083850302060c12a82c104f625a4435829913fe0d7c1804299805619d4343810314e6163446f41398b0e19cc0c0802b070a0b442bc924d0baa05fc03284250136074c1988333077a477403b83d5027229c44a18a6f07d221aa09cc04907c204e44f38a8910ea0a640ba827305ae104437e82b9057a1292208c8050e650a660c08d791f3e05d413982d702fe06d47ad8b09056e48f209cc435053204e41f48a4a85330b940c0885710e618dc2d082731c2e3e9c6618fee827310d414c845302720fa450f413984e20f7c09c429985320fa451b429982ea14f425f8579086a032433a830b08221a1427f8461085e18dc4f2829913d110be25f924b094e14643e58a8b102a2c42208ca7907d316846bc43e1809210d433a892f129624f44a4884f097e18dc29e817507c2114c49c8299129e0c2c342894486170c2c2868e0887c324d424c83df20210f560ab802a877b1094041845d0bd9026e212823f0136020a1c7ca6f10d629cc8f188df1b1e20021c5c3fb0b650d960c0818304f236a412a436384f2095a14cc5190dc646c2036c29911fe01b4425429980ea01ac429411d980a06040bf811c829b11746028001030205fc05d8d6d011104762d680888177000422e808788b200ea022c3df0f5100ae1b28299029a021c2cb818101b603541bf82ed05a21afc323804508ee02ec1bf86750d0e00ac228825f071601fa015c3d5022610d40008335010a047422e84590b8a017c015891b148e286c4378a3312d60f7c03580471c4900ae042838f0056248448689091222212c370850d02ea0e42015c3e100561b84503848d01fa35f208ec38f022610d408e845b06c612fc53e8921140e26645268a8901fa176c79b4363809202140898183077a246c5008a4714f221bc4c98a3306c6176c0358d351d622ef4289906c877b02140158911123e212c47f817b8bb601b4755411d809202141c7811307c20fa408e802b121a2424488891f11fe14342ed8dff072100ae0b7802b13f228b407e83630a1a0ef2015c16f02f625f44c280fd00550fa60428a7d124226640bd8a4c87ab10d4225845308aa115c297833507aa0f8625f84bd14450f560248085071e044c1f08a7d12420f5452643e1810a0e3c089811d07c22424488891f109623fc2cf83df00da3a821f0c3d513f221944c48a4b142603f4034859f1cc50f560bd897d10a603f40358e5e82f705bc1b6807518c6397c2738ea6823b246c5238a1b14f204744c940bb8b2e1a4c0bd8628808b021c06d818106fe035417682d10c8e0a64342868b008a02ea08ec59f02390e7e2cb8626871f150429e8910817715e4064859702fe13fc95c810a808b021c345868501b606041bf80d505da0b4432386bf06ca0a640a6867508c2388c8b08045071e0e7c45d88ef02de150447586e10b0e15e421a8001030205fc25387cb102a45543c988c50a3202ec07288d30eba115c29786e8873f165c0bf92b8871f032400084bf097a23ac51180b908b6114c388813e808b10d41c780450a8203dc1b181510e6a1cdc87b87cf094e12fc2c68a92808b05c421a892112461b8425f851d249614f4488844b089e1134228825f121a247c484884b00ca167c0228d4e871f05c44828a071412150437084bf0a3a492a1b2c087030218c406d8b1f01a90d0613d825485330a6406d40f18c5603c435743358302060c12b825904f6020218cc001030205fc92342999b8e021c1bf80c903020b4406a86c10595053604380c90302036c06a837f05da0b44360814d05320f0217fc229045a3e92112c22503020bfa0a6c0870302036c1bf80d505da0b4435f838b132205341d08223044a0bfe1c78e72844b0604114822d1f11088e0c1839f258d053604380db06fe060406a82ed05a21afc1c589911602191c53889190b2e05fc33a822305fe27fc0a680f501ee237c57e92b8829b060c963836d02fe05344db82b106a60ccc1aa88df063229cc3c4858c829b0db4370816f05c20cd418c87870f021cec3aa822502990bfe2cb817f0d0e31fc31442239232021c06d837f0302035417682d10d7e0e2c4c8836d1602191c538817f0cea0bfc4ff86870d1631fc5398a6b136e143c1a0853b06ca0b8411142ff886a29c4370891902de05fc1b182ff03ae25a491189b705c20f54198826101421bf443586f71a750f562cb83590c510e2e0c081830716095a1d0c09900fd)) (q (ReplayFast.packedGroup 6 0x1a940b641d78d4e1a3a092c23f2129025604680c9064a0f04075802b07c20e1407a808d01920c941e084b901c206040bf81830cea035c16886310d7e191c12c84470832120c2ce8095014a0ac463f92230666351c1a98003251e2aac1ce8041024a195c40b90f70eb61a6c4b9899b1412098c0eb81fa824b2a4c09288ea890702340648325078218240728481892a000a04ac08d01c20c941f0802b03020e1406b82d10c621afc323818304b203241e08481012a29c424184e3091a125477283b91ca9120e046832501920f0426b8002812b18c404680c9064a0f0425c85970cae025440a88ab114a1f2c29e84a709520f7c44e84d70c4e22a471d8463115912064cc8095111d11c60c1822f045a4b1a20cc02b07c2035c0c080e1070a0b44323808d064a165c20c86a10c4d10660c0838505a2191c06483c109ae1062223c18107c20384015838501ae0b4432392c48887142c687442f85124bba20cc5b306310fd6051803887c302340648325078203841f090b309c2199c26e831887c300ac04680c9064a0f0407083cba57e0e2e0c092ba864b00ac2cb81830a9e156c192868d06ee0d3c0ad832882130604076cb251f51038608480e1011a00ac06480ed058b056c1e0410981c20eb4046802b01920b1419280ed07810386046802b01920424350800301c2135c2ad83c0821304241b1c00100790d7e18383c0864b165c2a7855b0d290c1e26b803c82130bac06b40e1875a0e942cb81830d1e1a340848328811b0234183802b089e11742fe86a10b2e1a3c1bb85970302060c347868d021203841628083062f0ebc12b43078056023492c92850b2e060c2e4868f0d1a0ddc084929a858b060c88142a18302060c150416b800206040c185eb0bd210941c0844d08a205ac12a42bd88a6173a150c07d04b10a660c0837d223d09ce139830714e109ce1928a770c6a2772136c37d178905ee0c0818307020d8a04dc09b1512168c511409b8b42169450f409585ce0a82046c09b011a191c1e5838b012905261fa83d8812b026c04683cb005606040bf809508a60b1c0658c150207074c13f85ce812b0254046802b0002032c01c40958796026c046864708b616cc01580cb182a0bac18c408d805602543428687020604448e0809900560e1404a86850d0e040c08891c10b2e026c3288621180a0f2c35f80010cea02340a48b1306b2020c198844d085d05260a485cf0896235c4328a4b13f2275452389af02e209b437180fb04e505264b7895711822564428895512d61b8c13a835f02e203ec18b408d80560e1404a86850d0e040c08891c10b2e026c32886bf0b3200040c081830832020c12b8b1304f2187c01d83fb0119040e04a86850b2e026c32886210d0e30141e586bf00560e140c081830cea0d6c1988261020609648e0825f01ea27840ce86e302920a0430f82bd238a1724162828d02ea0a6458e817b132212ec4c6428d90ae0a3442c42c5936e21544d589b3097605d458e41498cea0f2c04a86870b2e026c3288621180a00ac1c2835b0662098434286bf0206097c8e080f50302060c12c89e1058a0a1430f83e1033a10d42cc81490b3a023215ec86502ea0af20cec25f1496279450289bd051a47120a4c6e30bf21ffc40287d7033a05244d9419d8a16067422181750ac622144354443857a14dc3f0414990d227ec4ec817502910b16602838506b60cc4050828a820700ac04a815701ae039c57e40958b2e026c3288c050d7e00ac1c28183058a040c8e080d7088602543c28692812b15e4064859908e2025422344718af203242cc800108e2017c223c447027d11c62bc80c90b3206040c1844b0106095c1d78141088f02e486144438056040c1c285790192165c0c1835706620a0494d81410d261e444458b228207165c0828102858b0f2c16281af0002172c2298457007510be13f803a87c300d406b42c587960b1422985ca858b4b7404d83cb0c620f8422b80d7005e25244a18939127a24d445f86e30a7a0b140b8839087c3026c1e585970ca23014000818102fe00ec1f0866103a50f86000803b04fe17321e5c09b0056165c1e5814d0ca10f2e06583ca87ab165c6ee4287850e02ea1e5c45d0002116401c438f8302060c13e8256808f011c205433d80020c02081c1030d250c0617b803881371a8404d40c585d6031209cc82d0cbd031617b80d68137026c6028597255618a204dc579005649342ea83850cea04e43008301067a4704032842501360cc435283cb0b3a10d422980c50f221732062c38f018a21cc424887710ca217437181710a3a163429e84bd1aa503166bc88e71516292c50f851d0b1a1b7c062433d8af200ac9268139070a18040c08183067a112c22985ed0b6e09e40ab8254867b15e4015924d02720e14300833d07aa0cc435285ca87ab09dc13f8c0f089a304a1e5c3fb08bd0a664e88a3713ea0a644d5433d8af200ac92681390c02173a180c451057201dc2f642bd93aa292c4fc89af05331b8c139c35f062d04e60c0800102fe04e422e84590373022401d4139830200ac1c282d10272035c8e08e2301ea161c3398579249a10d40c18675009209cc15c81b913ca2a2443982db0c6e12fc0ba8299236a09541608a4b04f225bc29e8949057a287c2298a37163a0f2c53c810511cd0af625f83df0b4a1ea214cc5870ce6) (ReplayFast.packedGroup 6 0x18061758d828bef148471b45dd89ae338200cc0191b75176e3068bf88b4b18348af45998cc2182c31383552375163611a90ac8b0b071433785b48ad7134c1e04567853a39c212ec25904f6451412e455f87020dec06943db8abe220c44e88a916e622e41ed88a08acb0b6417389e68ac70ba416845619c1e0fe430f85b8811b15442a985ee805700ac046854918ad0a8e350818e811b0234151455f82de05cc4414237884a08dc17a4537899e36ba298c6df0dc22a4a297c5510aa617a215cc001007602ec04c82b88a37113c2f74519935e17744bb45158b9e114c01c45138a8e0552287c0e70289142e6b185d289eb154421444c188ba3b0224cc4f51d3108960c0817f03060894738448586a64b9217fc02f01a507de268845b078102b623882ff1fa9028e26a80d2813725dc4d7807512050236051802b0192165c0c1808d015a013c04d84d108b60f042a4855303ee1a540868359211e00c4069409b8146026c000803d090a126418c409b811a02b40278053013e121428580930056032426a8727078215442a981f7098217142f683390136407a285c02b0192301426980af22c5121604680ad013e028c01580c90b2e12142db85b3005e074426983c10a92154c2858694890b1714015808d015a027c06481f7090a0f02285cd8301a514268e28223131113060c081830982096227ac22b1d0913be0c081831cee08ac74344e7943e176c50940ad8056000405684c789aa134401c449985d6034a04dc09b093113062cb818103060b040c786c70b8a17a2112ce690456399a111c2250445106642a8c0b051a47121cdc0e702810bd6040842705e902b635080ac86c706040c18e7b1d6a08ac74640ad811a032400081f7078202b422a8c0308b217f43028363067a47221b1c0ad0002023406481f7078211540c0817f180617f430281d3239102b60fb808d156e172a046c0a30192165c0c08183015a171c2e481f7011a0e6c1b183c125ba02042f6818f05810e6e1b1841883ef00ac2cb8549181102361b184c1015a17241cd8001083200ec0c1817f015a17242e3802b0b2e060417b81f704fe04dc347821d03a60e8c04685b2883302b42e480c90b2e0a0422b872b0831130605685c906c60e6c0648597000200e401e845703ee106609b83c0873700ac064859708a62a8460483c086c702b42e3802b09a6135426885b3000205fc0c1831900720eb442640ad830605fc051802b0192165c92c85c505062c8c39588f907460eb409b86930d1e0d8c056845d25c60f0404284d50bc2190c06943638bc62c4a056c5970d1e1a4c09b80a300fe042c01580c9000206040bf84ff09660b4436c85fd0bf60f0405684d50ea101b6036891110ca01a44c440e1920a2164034897c814700ac06480010aaa03841b1839b25c6028c22b841907c30f842e5441981c20004064802b0aaa0d8c1cd80a308ae4b8c2e7439b81c200ac2aa80c908320e6c015448d8b8616ca051c3c109aa028a242c4cf09a60e7a241c47d0b11106604f83c08147028c1428aa4868306040c1834087c305fc0c1835910990f2e2cb862a86c700ac1b1839b899e000a1b1c0e10056155406480990781038601580cd01c1022e0458d4f0e0a287c52f8a370f5e1faa192c8551a9e26f2170c8872456252a070c0e10fa50a8e01580c90d42000c94785cd099e2a7a108c2bb1b7104fe134827510a503860158555019213441e0845308b24962046c6450db101161c08256805703240c0802b011a038419283c1008a138426e80d706fa1224168404580560384022861b071602340648325023f4afc1e04045864a023406483c107c2047c0228495014a00ac2cb80e1064a023406483c1079606dc31884b90c4e1a143f4809594fa29842858a710a6a118c09f4045814a00ac04a859701c20c9404680c907820f2c0db8651019618c425c88ab008a135c45486270d0a22b429a84630a1604fe25384850f8a1f32022c385019622cc37088ab238203241e084b9000222741b18039063200840e7804515ba0cc417088a51a8e224c29e8351116a0e4428e887e823f00ac1f080950b2e0384192808d01920f041e581b70ca2032c8e086310972047c09f88ab11660b841088045913a000401c831900f2167445284390089084614b81718b2e135c315413f852e00ac04a85970cea0384192808d01920f041e581b70c560b7c1c2859701920f041e581b70ca2032c8e086310972000426b83630072439418c81cf01c601e409f859d0662368c6a3881f0cba0a8a08fc02b07c2165c0708325011a03241e083cb036e194406586310972123420c84d7023e26fc44982e701c6368c40f865d0b3a0c6208fc08d01920c941e084d7005602542cb867501c20f2c0db86510196470431884b902fe0ac463f80e507360ccc1a98355023e16e424181710982288c4a58211151113063d386e682e322cc447889d10fe221c458889902e211141b08820823f00040c0817f03a6167401c80790546195c2528817023e22d2151ca71149a288c47582a3152512963d38656883310644d9448d80560f842cb80e1064a023406483c1079606dc23c84190c5506de27081b68913199c18c448793aa25ec2ee89ec888f125491144198b2e05fc15886a50c4d025604a808d064a00ac0ab842a83f705d40b98844812b00ac0ab809482db))) (q (q (ReplayFast.packedGroup 6 0x2a602392d301f1011e07c80470ab21ea2023c0471cbe0fa4054802b03060cbc117897d01f2038411484510f4e1ef421543e98056060c19780f90f2608bc50080a9008e39743d580e10f7a2b42117c0470306050c91f802b008e0fa2054c0470056060c054824f003e050e3c8802b0302060c8b592c681fb01046c240a98056060c19780f90002312402380a913ea112c21587bd230a1e9a054c02b03060cbc07c9129141a0dc40b7818104b2179450287931402143422080fd0152216207ec02b225228340c1818104b217548178e2b08a200c401f842b13e2272c2a886e713fd02a60158183065e060412c80f90bca28148948a0d06e2175402382750056060c19780f90f26280429d81510e722014628404781f21e440158183065e03242cb8001030203f418784910f2610ac5008451089a112c4f883d913ea1f1405488cb008e03847158141017211d498c89fa808f00ac0c1832f01fa1e4418780f90f262804248842b08a2113c502844d0002112c1ec89f50f8a08bc2ea8c490a7602a4465850d10b209d43718175086a03242cb804712b20d5c0a081430172010423a89fb22364bd423d8ea6845f06040c1825912fa038411747c581f212443d4c42b089e47046a885eb04bd124607e802b03060cbc3c8830f01f2152c50087bd0f4e1244275917c892303e43de87a70056006c75740fd8f2203e40158183065e4b1c07e87930f522804189801b1d2103f607c802b01921ef428180f90192165c28287bd078200ac0c1832f08ea1f6c05487c5092203f431292dc81fb268c48180fd13711f160c1817f1e9112462cb84750f2200ac0c1832f053a124418988cb01723b32248c02b0306124476a47bd8b2e464a1f4c79103020c44732801b1e1103e607c87910056060c1f48781861e1f5a1f4c02b01f21e443e587ce81f300ac06487e701f2140c3de854d07d21f2406d43e981f2032401585030a9a060c19780010fce1f1462440f98056060c19780010fce31244fc87cd01921e0426a80f90aa60f041f4897d00ea1f1c117c181030608bc75547c7819213541e085ed178e02ea1f4c553000231244fc802b0302060c12c85e31b120e0c2ea8a050c8a0d041b28a0707d2216207cc7cd0056060c1978a0113f200043f38c490a8a060450687c706e209643e485d513961af4420873b01f11af60158183065e28043c8859703021aec8448677057618d45048f05140e187c23a40f98302060c715837100560cbc06485130d7a01ac07c8859119600c40178df302811e060158183065e00043f38c4901b61e043e487c68f031fc40158183065e27e44ff859708ee280402583df13e21f343f380db05da000462481810c8e281c3c082591c5600c4564811b0baa216450283e9926201ac1f447818fe21f340158183065e27e44ff859708ee280402583df13e2137c3d587a7019225f411587e10bda1b2c3c047f18f9a1f9c06d82ed0056060c1978001189206044b282d106fe1f1a3f3c02b03060cbc3ef8a010f9a1f6c8e08a0d0b2e033406589ff0ca6272c31c8f39204e13ac80d47db8b2e033423b47cd8056060c19781810fb61f742f787cd13f225f41848f9d1f961f861148eaa8fbf00ac064854f0a051f760c0818304b2157c56b47db805647043ecc0d522a2034a3e6c7910056060c3e687cf0faf0c4c7e747cf83063c3a3e6c79100560c3c3e5c3111e751f260c0818304b238ac8178ac90bd11f1e0158183065e1f164fc897d0bde0c2403a8eaa8f7b00ac0648eca8f57060c78787a983063a940158b288f4f00ac1dd879103060cbc0c08f05258e2804187916a8f4b2c644ea4795930a26341e489808f2700ac064854b0a051e467ef8181003e3e1a1eec0c9000242dc1ee84d1197d1e2600f824e8f0f17bc2844397872e03523c2c18121d91e0622c83c08eff0de436b40138026018a3bec31305251dee22685d0845f1dec117822d1f011dee73c822b1d111de61e084d309b2201a39fc0771aa1093e1278faf1e4e3c32127c24f0e7e0c547f0424f9e2e0c447984117822e093a3b4c45307fd1cfe189830f1f891a4e015873e8a2306d4349450b8a22142a3afc3c30056166a3aec3c5005631ba3adc5f10b9d1d6636a82550bdd1d566328755062a0c4478a47559f5a3c2a3a7c1f50e921bc468a44c9812631ca09cc59f099204e239ec60d0d4a18a2399c27920551cc613f8d708e5f11f44714729819601fa393c80d0e811c6e2a880808e2317fc2f5470b8012428a384c4a30fe11c160df8e2c8df7339406346f78692423a374c3751b011b9e25e8cfc8d930bc462141538a8a054a360c20903d51af62a281508d6f0bcc01646a395fe06a234fc56f0216044c2928d7a8d3b0bdc8de469b9fc61a662758fea8d270aec3754691862637da345c2b3254d1a263de80b48d0f0ddc03f44998d0e126473a46879efa08a41168f8e8d0b11e4001467d8c5218b426c913e8ce315641cb45b58c0616d2337c4d7158d19762a8842a8caf11642d5804284f709dc13d8c228c8707b45a48aa28c6f0b3c06d440d8782127420685fd0b9512ee1b78768888712ec2214633a5fe000a033c2d900cd18be24a8d748a13097c284440f86e2103a30ccad3155d185e13f90e68a270dc4289410f821e17da02ac5ad00a905a600781688c0f182c8c144ed889a13b20dec00b0379) (ReplayFast.packedGroup 6 0x49429e8331066608444f88b1509ae14044fd8a010f4e118c3d584a7044e1be43ea42118a7a0f7c01387d1095101e60b986e101b218c404185d5008e00ac0c1832f0bc201e43c98a0510b22804224822f088627c426b89fa833700ac0c1832f01b206445068647140e45444ff84bf008e020c36580c901aa066c1de82ca8337036431880830baa011c0158183065e179c2f189f901022814017843b12622c442d0882c8323036431880830baa011c032802b03060cbc2cb80010d6203f432680d11892151c0c840fd8106011c0158183065e036431885d500ca000432489ff0a7e03f40b28c4903230dc48d140fd805603242cb80fd0a0611da07ec02b03060cbc06480e38302140416a8a0080c31ac406c863101061754023802b03060cbc0648001043e0dbc1de85ef0bd6109c3c983c1140214e4844883d215e0184610811d0d5501860158183065e020c02387931402032421383c101b218c42cb8001140e193437784d5159612ac4f8889b25ea012c1f6806081b3020c02387910056060c19780c90b2e05fc071856f141a03644be917b077a17bc1b783c100f212e43c98859140205d413380fd139603441c589ff15ea0b4c60282e925e6281c1a3829b134503f60158183065e038c2b78a0d010603642f780470f26280429c897d019245ec1de83c109720dbc2f585d50f2203f415d82b503364224498883d023a42bc32d8a0681fb00ac0c1832f01c615bc506808301b217bc0238793140214e44be807910b2099c1de917b0baa019406484bb0f4e18d43bc8a0681b300ac0c1832f01c6011c03e89f900ee216421e80650002036414c838b04da226c6028931140e09c489140d98056060c19780e3008e01f44fc856f141a020c2ea80650192272c07e81910782453c4f8821113fe03646368026842300ac0c1832f01c615bc506836b00020334108889a832300ac0c1832f01c615bc506836b008e01f44fc807710b210f40ba8543010617a436e85d500ca116422a89f113ea1f7c500850d06161b9c26589ff019a226207ec0e302ca011a071c02b03060cbc07e8a0d01c636242a9896481c700ac0c1832f01fa28340008c490106011c064897d010a01fc1d084270bc217443c991b3140a12e450082690a7600ac0c1832f139625f41b680830baa011c03287910002055439b87390e3a1d9411882b5033624c401780e3113503f60158183065e000462480830baa011c03280c90d62151c1b880fd0a261ce439d876510821aec0c8897d010a0e842f584270f260f045008677141217144ac826304620a844ff80d509c20d1a150c0c90106011c21383c10056060c1978793140212b43d841918056060c19780011892011c032818101fa06444e585130e6e1c741bd896505a2033c602889b140e133458541918056060c197800118920dc42a386b1010617540238065019218e431a851313fe281c39d84d3108208dc1e085490d7903f60158183065e000462483710a8e020c2ea804700ca468a041c04701fa0a84041817b01b5020e0158183065e020c0c886d1141a03f44ff8309068e18e4602838b13950c26041802b03221b4407e82a103060cbc4fc89ff008e058c18483e520250c2650683090bae0e3c5024191808e059407e82a10322036a041c2a101fa011c2cb80830322194c2ad86cf066a02120c8c04702ca05ea041c63103060a8407e80470b2e00040c886530c9a05ec06580830e7e06ec01b40838056060c19780470542064450680fd13fe27e429e8065019225f4041830906de422441f87b9004e27c422d84dd0781064601586d7171a064214dc6e105364332150c02b03060cbc07e85970f262bd43d387b1140108860c08dd282f702141bd833481fb03f40bd84b10f4d05ee0158183065e03f42a98a0d008e019400085551892144c39d88410e721ee439b90af0e6a1ebc2a8822112fa0cd41d3857913f205ec2eb8a050c1216741bd89cb0dba0dc40b78549140214cc3c882bb056a1ae433b8a090b8627d432c84370a1a281c20f840719d216ac1f589f082f700ac0c1832f044225f407e85510aaa0cd41bd89cb0aa628340008c4906e21524299804700ca1af4420873b0a2503f602380c906ce0f0404c802b03060cbc07e822112fa011c0648001010205ec0668aa481fb03241b383c10056060c197822112fa2e34506804700ca0004228844f08960a8442c8a05189203f424787032226144a07ec17f030603f21b3c02b03060cbc110897d171a283400084d511360d9c4e5836b04210d9e0158183065e08844be837b01a20d9c19a4221808e087c11080d1010a0e8427a436789aa15440648001095e2f145524221843e011c0158183065e088444c84d5019a032404283a10aa20f02110c02b03060cbc4e58367008e1e44064859702fe03740b982d901a62fdc0b191f9141a1b7410883c107d2140c15d819b140224c429c84450966193c3d592f30456088484488430df20ccc0f9873112b111160c18fcd0456408a108c7910056060c19780c9097212bc25684cf09a6134428083dd140e27c4500863500ce11141088f25200213ac7fe44459e5e4054275900c84230b641f6821087d300ac0c1832f141a087c0c08f9d061217644fc844f140908be222859f17dd03e6946843081c30ac431540a9895e0b42023c04701f202a432e867101a9)) (q (ReplayFast.packedGroup 6 0x60c10e918a812b023c30f86210002031c04a85bb0fa6037c08e803c81f3018401380e382be020206fc051009e173a04acc05012a198418c4095800203240478c05004e02541e08673007a073c198816101b30434053c54901a902560c08b16811f009c064818106b60d3c08581110a9e0afa045c0d709120e2a030c08f011601840648001012a154426992d1078102560308c05011e022c01380d501ae0e2c323815b160e10ac12f844f02d5023e03080c90dde023c610408b80c21384013802b019200040c180d90aa203341e0844f08961144045805d02164b742e7834f0129022e064806109c203642a883c10896113c04583570b9d022e064850f0192018427080d90aa20f04227844b0b9e037c0668451086a0004602818102fe0104109803b03a61674045885d10d2218426180a6811700ac0ba808b2252038c13a85f901231c1c04840e394be2a3c50f891f146e1b742a387b28117022c082891f00d2265a06cc06109c2032407c83c1011f0364047834d01c503e607c800108a200ec22583d9089e15e421a80e700c2138401380f50b2e4b742e780df06b6358c31084730e6201043b6917706ba05642ce896501b60dfc010810514de2a3c50f891f132e21cc25e86dd0a7e01a41d98c62820b04fc2fc88090db61ed4048885d10d21fac43040f98002114401d844b089e05fc0c1805d25ba173c1ac820481c7009c0ad854b0219037e030861f25b9023e013802b0306056c95a80d880c3041404780610b2e000401e80df05d60bc406b84cf0c55037e047800100c200f40718143051215dc2c38027030205fc0e980df02ae03e206fc18101c6050c144800100c200f40bf81d30b3a023c25c80270056165c06a80d3099e12bc2569151178a02ac1ae83a30226043c315802701ea05fc15880a507b6037c3f98719152e2484889854702a1050e030800100720416075808e82072c1408940e380c2038c047800122e9038e03085b3011e15dc2c3802700560004075803906322fec17580d301ae055c25784310ade17aa047c061004e0324047815b078211443e98b1b05ee01840648027011e056c1e0844f0b6611442258b1b030205fc081408f80c20324047807b01b20f0422880e31635023e03080270192000404780d902160f0422784510b6600ec03080c9030205fc0e98319075e1db4287408f80c200ac064818102fe060c04785510782113c22885b31636074c072c3a7075e0caa04ac72b074e0caa047c02b0192165c0c180db06e602ac195864d069e4b742e84061804e03242cb86ef089a01842e883c10c9a056c04780d880c3009c06486ef09be018425c84d701aa453c175803302b22f14318802b0b2e193433d8049030205fc1fe81d301ca18aa024c04903f6009c00080a5018604140a187e9115622c445688a9012a21120a1c04914e229845448a7d10ea0256224844280c3009c06486ef09be03540ac914f09ae12e40158597000206040bf817105d20b44318864d1cda19ec2ea806106620ac413080a501860414170809505ca196c3f4881d116220142d085f281fb00ac0c183490655029e05383c907e5038e228833c81b3009c2a585590225020e0fa914880f700ac0c183a5075a0caa03cc02b0bd216cc33386d480ef09b401780d680c30d541cf40478a32271a013c047004e00ac0c18788808f009c3c88183258e0c3c0a14027808e00ac06485970106036403c80610d961b3401383bd078212bc0db81fe804f036404180610d9a1b2c0158183065e01e44e585d5008e01943c885970bc608fc50286e300f607fc60283310666009c0c8807710b205d407180fd12620b5c37e82b70fbe11dc3d340fd830205fc0e9859d1af1038e0158183065e011c013807710b2020c03085e3140a175420840278056060c197808300c2179c4fc807b13fe14f406c86cb0b2e01e436681ff13961754023806501920004624836902aa1ce43dc802713e2137437f83c080f700ac0c1832f010601842f389f90bc6281421d80d90d9601e44e586310baa011c03280c90002191450382db00f63124040854503ee27c41c488150f6e108203dc02b03060cbc06c806101061b2c064830301c501860158183065e01e44e580d90c62020c2ea80470b2e000450686530c9e1b74030836b180a25f411f825306620ccc03d8077019a01f442c889b13f217a4845811d126207ec16c884304e21be203dc02b03060cbc506806112fa01e42cb80d90c9e194c26989cb06d618c404185d5008e0194064800118920bd42a3807b211227e4420873b1b1901e606c86310106175402380650056060c197800100f20e3407e8a07033645440688a0d1892151c8d140fd81b200ac0c1832f0c8e03f4506419b80f20364041802b03060cbc2cb86550c9a066c89485e112fa09a4502419b8056060c19789f901b2020c2cb86550c9a1b2c4ff84bf00f218c42ea804700ca0324163821113e2066c0c880d50dfe137c1e0419b84c206040bf897d0bda099449885af03a5064604180470056060c19785e300ee281413a885880f3036431880830baa00ac0c1832f000205fc0c88a0d22a2191c4ff8a070336032c44d82c700f2179c2f189f9140a10ec5f7859d0b421ccc498407985ce05cc37084bf01b2020c36686cb0c62175402380650056060c19780c912fa0ef41e0807913f2) (q (ReplayFast.packedGroup 6 0x25c621872b0c5a316c2e9408b804216ac06484dd078201dc0158183011e00d41a585cc80ef009c045811300423014064800102b60f0426e84d300720c6401e866700ed022e0108c05019202a4058854f0782137404540b18192008406a80a98a9215aa053c17f1cdd023e078832a8093056c0134021804200d41cf40218092023c013815b01a2029c163863101920f0425c8061006a14c426b80a906a2008418c859d01b2129445588a5113a22d4058887e81b314c40308a4d11d629c45118a93016314f428e8390815300d488540a78192009c024815b0782023c000826d07160ba418383ca811f012401a80270192165c0ad80d70782133c313407982fe060c1ab804f10990126013802b030601e40868113069a012203cc0350b2e0354562862680930cac1b980d2808f3ef40134035805602a402380b10daa18c406483c109721b5c053803500c2009c0bf808f01b204441ad80790c4a037c5bd82b1066204942ff85ed095e0d0402440df805603242cb800105e20bcc1748aa503fd01e6064802b008e029c01380d902220d6c01a80a901620f0436a86d7011e165c31584d700c2165c257865107aa032c19885ff00f20c6206cc0d9008e02a4058802b019213f206cc035008e02a405880c9078200ac06c86d4811f00ac064808f09fa03662cb8b150956141424584e28163156c2a6808e8153011c053803500c2009c06485970152036432780b1020a15541ee83c109a213540ab87dd01be047c74d801d1fe5047e2cb803501b2193c0308105019202a42aa83c109aa009c02380b109a2055c3ee85ef07ba029c06f811f0272006c75c41398b2e00d406c864f020a02a42aa80b107ba018406483c109a2009c02384d502ae1f7405380df023e0ce42e187950456270a08fc1811f2e007473f40df80c217bc01581810306037c1118499023e04fc15d92c706223eac2388e80823f01844ea889713ce27644e68487087215941e489d10b92170c4ab89e504c604e2082c0d90152009c064815b023d02c606c80a9004e03240a1815b0162035a06cc0a9008e00d401380c90002041417582ed01b2056c1af41438aaa0f5a082c59703020b44068864c81b3165c174862a8153011c01a80c90b2e060408283c101b20f5c315814305d202a20a1c0a301b104fe5038635141903662cb80d8820b011c04780350b2e152406cc64d0442036a053c02b0306049a047c0270056060c086811306b60caa023c0270192011c04780d9014e0f02078c37317ed029e5fb8373014e044a06fc99f133218d44bd40d9811e011c06c84cf01a9036625c808f008e0e8c1d383a5006a009c2cb800102fe18ac1588c1101b20fd4023802707460e940bf80350b2e18ac15880a5011e0d7403080f500ca02141bd83830632167424683db0aca441438c8da32226207c32f8a4d02a6248206cc4d101a9023e0ac8026808f009c0ac80c900560e8c1d380350d2e01840138183008e0f04047847901ce036408581130b7613942a4854d09ee036c24e837b205a1e5c04285ef006246943c3806d067230047478ebb1d620c4433f40d9874a023c07380c90746011c1d38061004e0604374837306f2021406d85ef0962152424e810d0b7640b43cb8031234a01b404ac3391701023e2cb862b01ce1aba023c59709b603c201ac047180a025465586210c3e023c064803509ba0f0432b80270002158409f80c7006e05440a183a7020a037c06c4143804e00ac0c1832b0662050c0854151804e00ac0c1854f02c20cac1988111028702742dd413f980a32ac06484dd0782009c018815b01f216746028061005603240c0817f030604fc20b81051b0a0e9c2f6850900da0cac16886d3033a0ce46bc828d10a904fe07c892d180a009c015818103060104372813f06560b441c98112827f1674030818102fe060c895813f04b20ce43c3806d021e0c9204ac6210c3e023c0648047006a13741e08657180a018401381810306198460f84f1072a17242098095006203e412c828b06620584367806d06723aaa04ac061004e00ac0008183018e00dc8d6840918c20e9c1958fbc806b032426e83c1180a009c0158001030205fc0c185b103a600d41ca83a709e2031c209832b235a3ef2023c0c90056023c30f817f0c4230140308027000206040c190b7012a13841e0892d008e19840218c1f028606bc01781d301f20e9c13f82790a120cac2e78401082e1b940ad806d0226153419c8e591ce23a6461a8eb08287032427083c1000242dc0bf81830286105c1f885ce82873014013800102b612d401d809d01b60b3419840478192025427083c10c3e24b400090b700c2023c3108c05004e36540a1803b0b6e495414485c50b860cc40b0813f008e4b8c20480e70b75011e000803b0a66009c015818103060104372914304ba14240238109013639f47478c551d75026e03081810306026c0a8829d180e3b441148ec882a305fc7b94047800242dc030817f008e0544238899f13021e544c2898d180e262436e8d8b086e1eca0a8c001216e05fc0a882250f2a39aa0a8c18103060a746038e530456394209fc027005604fa0a1cd950b3a032427083c1125a30140308027005606040bf8183005e04740e780f906620584895825900da142408280410dca0c940878339027f0de434f410f8ace3962082c0c902fe) (ReplayFast.packedGroup 6 0x1f8c0c481ef1e5243741f684010eb6169a056c049038e02b2054c0771e7201240548f351e3232f475e8f2909462ddc3208479056615c2055cf39035e01240538f3b01563cdc92881a91e1e087c81d83111e3102b60248d311cbe007479440ab80921acc82c87ef10221fec0548f35035e06a40d5821f0566177a054c04900ee2e44159864109463ca2053c07700063ca423c85888143058c03f409b800238a204ac29d08fa419a048c20b03cd023e0de804881170a5c851407b9122012203cc599056246ea03bcf3300db183c1e280010b3501865c880499a723ca2023c2cf172100d694692a90caa18ea015c29d185d009e26d84d7007100862368c24802702740df80368003004c0008021004e116422e8038804f009c009809f0982004c22b83e0804f011c0158021002601840138181030610cc12c8339009200d41fd87d2806b000401c806100260f9c21a818102fe060c60a80350b1e09fc0e983ad00f60bac10e819d0832010413a80910be9012601080130002145201ac013000206040bf83a5074e37440e9402b802615e401586d7070a00d2023c021002601840138181030617a42f68383006a055c12a8279182900d6010802b0fb1008600980610002008401a845308aa115c01d80470bd217b41c18364808f004c01a845700420184040818303020964036845500ed00d6009800102920084074804700c2039c0098181030600d437f8031009209640368077812a00840098579004e00ac06486d10dae1dfc166811301b612cc27e404980c2009c01580010302060c2f485ed1c560e0c19582c10226042c02f91ee806b0184009845f013200bc01a85e90bda0e0c15c40358b6e01840c0818300ee126401a8a4b142624f42d180ad06c500d603b85b7009201e449a88f707da01d401a40798302018403c890909ce01d473e81b5014d01e61f685a3006a01d448f40778306060412c85b700c226244cb89811256168c024cea9203e106c8024047802606040bf8046806b13bc751402180c2033401381590196055c00985970302060c07480210ca600d412a8077009209cc6ca814d07f60ce403c801b1d463a5415d87a480f3060473e801d1f2901260308013030205fc0848339008f02ec3028088806b165c329801300c206040c182870bd2096419c80351b2a09cc07640358026028400081cf1791008603080130af200ac2cb8181030607fc36b814d0bda09541608279057a0ae2009c0270192004c023802101b603ac162402180c2023c01087c90bde004c1768047006a009c064859702fe039c07580cb0782157427b804907460e9c1b982b10216051403c83390c121e5c24e862c80f3004c065802700920dcc08582ed01ce05fc1d182b100c2008404787c90f0e17bc054806d00f200bc04d40498026009c06580e705da00d42cb80490216022c316817f262902a60108061011e1f242f781811701022e00980cb004e012408580470b2e023c0c082ed05a2193403080210f92039c2f780350cc2022c2be813d0b95022e064801301ce009c07583c100c2011c04780cb0aba13dc24e80490216000404583af028a0274209805e8117011c2cb808f0302004c17682d10c9a018433080210f9217bc01a800102fe074c8e485cc8093011c2cb808f0302004c17682d10c9a018401087c9019203ac1e08787004e032c2ae84f709ca039c2f7802b000205fc0c182fd01162b0c195834b009211e433081d323920ce404d810f20de3ac2047c01305da009c06480eb01960f042a68113021a022c2c8407780c2009c01581810306056c0ac8758808f01dc02380c9002613541e085490aaa009c089810d069a02e40a284b1205a3092023c0c9002613541e085490aaa009c08984b1008e01ec086834d16f600d42cb80e700ee127431483f91b2901de01380c9002613541e085550a92044c03d810d069a2dec024c0350609011e064801309aa02ba010c01300c2009c01580c9004213541e085550a92021459f81128043004c064802109be0f0401880f88043004c01a8061004e03240248021180a13841e08533008e057c07c8113010a00bc2a6896500c2021403c80650b2e18c4329817b007e17541998353011e1b7c05880d900ee242451489f10cf2103a010c0490026009c064859700421934054912e8043018401380ab00420574042402181560dec01040ab80260084176838b0441012602480610026009c01580c90b2e055c6908965167e1934054c54d05950126045807b00ca004c01a8061004e03d401580c9030613841e085330092057c08e808506ea0cd42f18c4306561754199834b004202ac318808f0dbe02c406c8077134e242451489350152257206cc061004e03d452a8911135e24f405489628163009c07a891914ee26dc4b48943015305bc0a7837105ba09ac706408f80c229445128a7300ef12f41084021a262009a009c021180a01dc04580270192004c26980a907821554086859117ed004e009807706ee0352009c07700423014009811d006a211c2e6408b8056060c07240138002004c01e404980c2009c015815f010202141ba8b3f066a15348b240138192008426e83c100ee00d4000803701160e5402480f10056165c0c1832b01fa0ebc1a6834b0c5a31841e880128093008460280c909ba0f040248077006a01842cb80850126))))) (q (q (q (ReplayFast.packedGroup 6 0x9fe0ab90ab226109ee13d8f7b0b7e3d4213dc5c10b7a3d32139c01f1ec909c60fa904884db13f4292810a84bb163492b912104b909a600583a884cf495c558876284c7098c7a0426585664362131d1111e91023e23c808e84c34184189901c84bb0cc412091c6848f1484292908c834341740d08cd6847b062c3a84091848a4bf404886a28027376c009833081230c740484237876a095a099c133022108be2e08fa084573e742de8fa0845317047f54227839242e2102c205245a16fc81242258dd63baa111c29d0ef908862e08d28842717040fa875305664522108c29d1d8d08162e0922c83bb16f469441b59cf200ac73741a3866208f435140bd817a142a0cfc3af04f5062e17b8ae08043147c0104013800e004a0a8c2f10c2d0496226865c823f09e4364402b830a00aa030c587046d00ae0308221003e00ac08f80011dc5025e04b807e823f06d40fd829d195214443a087470e8a1d2c38a904d024a00ac30a801f1b86388c08f80490566062c1478b710345047e23980d708f2047a015c02b02a104960fd81b519521d148268511053a00ac0a8801f1b86388c092418b878a3f0c06c916124a638e20a8c01f200504965dc804880af13ec89a8211033d00ae0068213003e00ac0ae81fb031601040a8402b9c8a07ec01586751bd237940928ee301ce00240c581b502ba01840cc80570f4646243a4906503120a5c0f78c3325f1062e0309004824b075414e847d22e60492015c02b0446084c00f81fb02ba05460da8e4503163b8c073876107ce05443ce87a30fca1d242d381890be208120c5c29d08fa062a015c01f044607ec7e081f51a661d1c3a18745207241340ee830f1fe2057402487c10f4206d402081fb00c2066402b8ee308fa00ac23380dd2405077614a81a103b9015e00480e702a20f9c6f98039050a074c57082eb00ad088e0308221803e4012109c01f1fe102c600481d116fd0186058806102ba183419386a100064874109868f07f619ba109cc6b048e0c9c9138149026e07448fd41b182ae2c1c58180e91545018603080010361084600280bd21a506c60ae80b100c244d427d83c501b2067e869852b00990186006806082c30024094908c80c3007c030415f89f2057c0864061833e00240ae80b11f823fc480180611c8a04a4049805d00b610040f780e7036101860fa81610bf6055c580849f00c1076e293849c833f02c400f867501ea08447718fdf053a400c7f880f51dc611f46f48fdf1bca067c0cd81da842300647dc8fb11f8e36dc0928ecc8317062c6e5874707ce1c543d6876082f705ec20e420b988a44ba058c01f016106c60498c390ec102c60d8800d003e02c2102c1ef250902c67f8804903f602c418781d508c2057410285fb0422391406c928b0b2a17ec230863300c24a14105834b093e423c886421183aa010430686330eee4a12102d031200d02c67f8815d016239140fd804904220572058c0071f82081405842118082084400484611f82039c30691890c664be419182a7029108467e092831dc5082e00186a10bf6127420a85ca840b039c049803711fa07440ff40b19692024c611820103fe03a405841ff969207e432141fb803e3f7a0fbc01f1f81067e14e8cbd033e31c20edc7470ee6076a0f3c0e70e2506ce0cd874683631d748014125853a11f40cd87470ee632a40c681b3036204920dbc00f19de4a840ce84e5070211a435b84791821066e3d087c1079e0f34233819b08d104961488293056e04920cec6e5210633ba0cdc5350a1a12f421f8022832347c408941838d42181c413925f1542172a0c0c0030d42316c2e541378d4218341938c6b026e1a3c36c817f8c1a0a8a0bdc623000505d635f851b1b2505c6227842a82df2b346d9833082d740e43b741618f1e401a0aec01f226d056e92a928d11fa0be48c48331159a1b1c933415584020cc20a9c2b31035054634283cc829f1834319414d853a1a2209ec579027905268c48331154642b20a2c7472421050e14e86f2827f092c0f441398936000a092c3370675047e06e802a823b0f0c002400d87860034002410f8bf61732084c23b1c29037e306863305fa037a082d2510d1645b207ec3c50f0903e68f290ac81e3182c05540ed853a0a42072c3c50c26418a06fc00308f21fbc6569039080211bc0f040018002376206cc001207d032600090e28173000466a400580020012058c1d1006d02be1fb910c815700046fa40a787861a4a047c2970e1501ee1e2860f20c501de073876080c3000c350847924de172a024c08f00f6029c02482cf1df63c8c0308f35009201dc0d581af1e3202bc24f910d01ae3af406e80aa815f3ca41f68077009205f483980af1d79029e79c80b11df63c8c79480a700ee128c15980b91e6a05f475e8009035e3c649408b8f08f2022a05dc6852501029e03b84a30092029c0d440b980ee128c02481c71c32029e0538f371a62007472f40a7814e01dc23085bf24323c3c30680030c6611e40f2817919e502c603b8f230092018479a8f29094605f475e9281015f11e42b840ab88fa00aa054c0d3234e035a053c08f00f63bec79180a71e463ca430580a9035e02ac79a83ed015b1fd43f6879b0e921f8c23c8c79031502ae05481c7009102a661b8048814f3bec0558f39014e3cec0548f37015a3cd43fa87ed0e92) (ReplayFast.packedGroup 6 0x98c70c8b9106962b22080c04d001a03d4080923b0b7e3fdc6ff8e01094619d430680030d4211e40cd92810ee6204c80f80c997260322080c0f50cea1a142c48e051c0e3fe4811819b242d0326148863f052e4502041c7c1059e055c31b856d093e342404140958ad2055c8908ef50f05020e0ab8083225d015e04a804d0192015a07fc09700990326912869307863d847ba80bb1ee1025e2b4825118be00343c5912f09e6055c042807f0216109404988f9082e4a3a04ace1b00ad020e5d8878a809b090c04a812b01060124026832f246e025c06480ff1f8e0eec18a8a031a521a6a07fcfd317863fb204bd01d1f8e05dc72540959ede020e09583bb009a029407f85d504a21a0c8d0832f00920acc04b80950096093c5018c690192402c7e08115010638f204ac097025603fc0248d31035e46841598683065e0eec0268101244a13ac04a80c914060c541898fb0812b051c7d880951f99051e2e083150e120edc7264101812e04ac07f8049009a34c40d791a105661a0c128810101920cbc62f8feb1f9e0c3c4bf8bbf25fa076410d895a82033fac13f8fce812f04ac07f91a10566489404b804881ff090c09583bb009a0cbc08080ff009601241278a03201603247e081151c7a441c724411584263f7a07fc0ff02020814095832f077601340b58049022a0f8c23c82cf0ae104563848fcd09d60c5450180c90e12045481181471c9905ae102812b00923f3c5e18fea820304ac080414783ea4a5a080c0571ea63be47b491071e8d03fe121823b0256013411483bb00ca066419781010baa09448d08049056603fc7d884eb06262cf466d8c690a820db4119830d0ecd03fe02484eb23420acc12885d5065e029418a8c69028e020e18a85c109d601940cc859319b61dc404187250f820db40f981f101fe473c118851720d10406026812b045209c411d82050202026c7dc4101809204040a3c09b1fb1045618a84eb1fbe3fa49358fe682030c5427585930e4a1f04080846b028e127c31b85930f8211ac18a84eb0e4a03fc08a8101028e0a247f88e45002e05ac65c4289893e128c72680db0566020a11dc243009a08ec04d8fbe84770134095822904e208ec8d08d3100920acc0d78feb04ff0c3c14a876b20aa48cc7274271865e0eec05c800f000a1d5497a8a0284773fac0248205178508a6026823b04524894145423b8d06015c04d8f5e845304ac7bb832f04523d147a78f471de6128c02b8ccd167908a60958f7708460eec9798229234201241598097812e3d92114c0571ed23dac359868119da127c2b786d30592036a112c0571ecd04ae0268243025607760ab82cf21b104ae0ab812a8387002434e91f7038637c43fb84d71b9d05f66158288825707740958b00809b090c026414b853a09c208bc29d1b31013608b804d1f81045e0268ee3022e013492e8f6520a23f7a08bc04d24ba3d947738d431fc101360268fc7029601360be804d044a489411d404d82fa4894026817d065e089402483bb040a0af427583151406045c6948ed8822f13ac08b80d91a8638fa112d22500ad05f60be9237044a3d2c14d8ece844b05f40a5d237029601341dd805725e63b148d082b31dfa3de418a832f1eae280c81e80d90ee60ec4717417d809a05f4024822523420acc7e68fcf09462cf47d842259f9a3f3c102870882fb013413f817d234234c402482b3035e08941148fe90e123faa112c30f052a1dcc3e08225094611ac3758eec82fb0814024817d0d323fa47f38feb062a49aa0bec30f0b2631043e0817d2046409c775829d0d222faa0bec4a308d64094776817d053a02e49368e4e84ff013402b91a10566012404bcf551eee3dd404ac4a31679013604a92250099025604b82b7056a00340ee812b22620acc04a8fd11d9e30c47d940959f9a3b347d88fb90946025211dc2051d9a350c7d84097812e489415a809682973ba46a18fe2812f025c15b9019203a3ba47f1829d0622052a04bc097009b49d40ab82cf186e00a431b8aff05fe12d404084291856112c27e8b950099025e0ab8205056e09fc11d809684ff00340ab82a3043e0ae413f913103560bfc38d42a382ae2ec40d482a3035905f681090271ff63bb4251817c857f024c003803685730acc15c82bd19ae3fa42418ed8857b3bb46a18fea85733fec3908fd8856f015c91282b584a2317c69891a10ad20a8e0ab829900fe04ac0178b06822f07d408b42a1853a49b214dcd431f650a66089859102190a3e2ea828a851b006c79f428b80ae3d92144c54b09f90a1e26c864c80af015c6bb4201840207a202bcd610486015a13dc0eb095e2c1a095c54909fa15fc25b405780ae1d74095405780ae3d347bd8f5904f6007c6948f4280af015c7a441dda25e434c1a68b9d0655015e6bb8f550b7e015c024830f003e2efc7a0405782560f1406c80571eee07746b04057878a015a095c12b1ee5098e5c882ef038e16e2095c12b1edd054e0a98100804b00240738b91038e38641648025006d04ae7a4812b1eaa012400f826282570a2c2df801d003e3d547378f4102ae0a1c095927b1d8504ae0ab80e70012436415982c9058615a4567812b066100a61678399186e0a242b680291bb60a320dfc0e7059e0e6461b81bf1bb64364146c15704b50a2e0068f6085130b3c6598c36850f127c25186371ee9)) (q (ReplayFast.packedGroup 6 0x396a009c085004a02d4016800d00263a9c03981c70bf6495404a818080e703d433a80731cae070c04786bf0c2205b45ef81a2811f3aa405d8eac80e70a7423e8b871aae35540cd4025810a02d4016800d0026023c75380b9017a009405c927b1cae06fc05c8e890fea49ec72b90590f7e47843a782971c4e0364372819d0b2a01cc5ce8126817b02e405e81c71722350c72b82b320b2478482787bf052e0bf40f5819d25f502f605c87f520b21d243df8d431cae070c6e481ef031206bc0d481e5036e4bea047c02d1d4e00b40478bbd017a00966a180251cad02f60168085011e2ef405e8d43037e395a05ec02d016a023c5de80c8811f02141338136810b00b4749802d010a02f40478eb304422ad4745408f80922ad4600808e817b02140068ab5029e000c35092fd06524a6c1a4873d0ba6173426c85270bfa17ec02a8dd5093902160168085009202e4753808fa0b21efc8268eaf04461df48e7808f1cad02e675785bd1d55021605a802d002602145de80df1d11021630680b9172238641bd86a1256e021205cc14f00060bf4191831d08f22bfc75483ed079a1e8c3ba9118816b00340168e96813717ec0c14091853a1cba02bc1ef05fa415a016c01d002700b400980571ea63db47a385c106222efc7a34057805a2ad402b402d9fbe03f404d8013005a4974694802d1f81020e019805e805b004c048900b1dc6002480180830c9609140828297005a039c58080c7011a2b7a041d0070b7a4164391904d0f7e020c12e80488123026c55a829d0122401a04dc013201502462de918681070c4c275846b02a60a52009cfdf1eca3a7404880831c322e441bd860d0026075404d86a10bf64adc10d85cc8137096c13e8277250902562fd90910b0a086c94240918122020c1d590028123004c04181d50cea37946f480b91fe21a14048860d0d420254024819b0e8e1dcc5c28297053a18a477187130386365435f8bdf0d1e0c7c0d140958d42000c306846101ea053c5ce832925360d24947928517e618a420a904109b201546f9849c812337a46f29287200e08b490b80912075020e04180fd2005020e00988911c8a020c0fa8095000611e43a982b30ee20bf490e84e508d21d3c3e14095a50e17ec0c09288810707d430680831a5e0a5c00186a10c5213643a9913f0566191c6fe8770810707d43068675250e37946f48ff100061a8423c8083052e0a743148ee309b2070c33986bf0e022f7c34784e503460d2c0bc907681070634041905681230c3c0cd4083861e06ca039c6290cfa136433982f9034e0e941da825a80273f7c7b28fc11122004c7f8808301363b8c04a829d01ea39140038b4925e211fc048825f1362400c74e847d1706051408b89b50f461c5497683cf016a01cc20080fb12f2018c0f289a481370f149788e44810701ec7f88083012b01246358245026e495c558408381ea400c771847d053a417c38a8773240a053a009c083012a38e40738013012f0ab48a5409581ce44846ed8085a3121634198401381ce448400940839f8200b400480e70122376c8908041026e2afc11a80a9034a1d42016c399059e039c890824101523724016800901ce448455e80c080af0a3c7b4404d80da0062023c4f30f1604ca00cc243003100a615392c28033015c00c92750052013200cc0191fc6006480180191f8e0064112804d01063fd480c85bf000611e45bb9017008e037a041c0b91c9607d480c85bf009a04e405e8ee90286012200cc01900af094462f8d312342013430680030d42015c04a815700fe021414284510f161e643478e190bc22b1c33e84472509006600c8fdf1f623f9c2df804d012e49d4014c0290105025e00184790b123fa200cc04d012e006412891a11a62015e306814f0d42015c37b8d930c5217f402a4019809a025c02480191eca3f04803830f0b7e000c06f8ff10172126c722814b1dc5025e0268097013502561288c5f1a62468430892751b261afc04a409b8032026c02640c9800611e4350906d195a139420085a5251e04f42e5409b9f82401c2df8de51bd203d433a809b1fe2164c342819a81373f048038f650172026c72282a11dc5020e0a78083075e0ca204ac5ff1b4e1e2c0eb40298ad203240ee802902ae0254002810b11f2358c48340c9863e1e2c14f8b96817b1a84001860d078602e400283d3017a4a3c92c815f050608742d283a3063e2f8a023c6a10c1a042402381ad035609340e2878b17c64872023c6a10c1a4adc3c59074803300640239225009a34c48d080578c1a053c35086010dee17342fd867c808f03fc00cc04d003249d402b8047059e15b4041c14f0d420ca404180c8808f18443af8fb90d0a04540238d7e80af013400c927500ae0b3c02391210e0a3bdc35380c9829e4a6c8b740838d4e053c1a4920080af013400c80570c221d7c00186a108f2032407a8675010604042df901f07da0456839849f02ae18da080c59316ee37e46fd819a81073fdc0419216819311e408490c524021e2c14b90d1171613946164019809a040400c8fcd019222447dc84a3029e000c23c8cf320e64a0420083e7022a3f22064c0f5001a3ee42518db70cea183400186a108f2066c9408773102603247e44101809a04040248891178648ec2df8ff70946053c001847919e641cc940840107ce407c08ad28f24b2) (ReplayFast.packedGroup 6 0x29e011809b006a02d402b8f408137008c05a804d83f63e1a01ac023016a03747634021851e3d0a009c01304d2008a009c023009a004c01582728027008c01a80130042003404d9189014e37bc56680ef01520bac07780090902373a053d1890012029c0f48239159a03bc11e40a7a3120024101816f03164bea04dc009027e4624101820d02de03bc887818b1be2373c26b91d91b69004e01180131f0e004c04d813f244e07bc17e8f410422415a010c12318d6495c19390f3014e18343508003015e1a3c08480210322477492c40a798d630cc92b8de7049203bc004860d0d4204e424082a70c521cc46e7409b81363e42009c6830025015e14e8056806b00d4011409b803a02ea01ac035009b0a2c0158028806b17ec0019259250a056c1068c5a804701340118035002a00ac7b24091805600547a4404d803e008a01ac0d90047008c0de804c804702f47c0822f01e23e6401a86110d7e02ac7c686850046209c7c884e508ca1eec823809123223e6a048c6bf0135008e117849f0d7e008c3038f9a804718443a68f870c3a0b3430d8655056602ac04880231e8102467c68f9107da16741e6879d0f461f943ba85a9052203b40d7829701223b1a01acf991f3e00d42518f90806b3e7c7cc80a700061a847c68f9108f249fc1f383ed1f3617ec0879255251a49640f781af039a19b429383c71e8200d4393818881e30f14349822e81c7024c0ab843301c60bd421280e58172384a05ec0e51f0602f47bf40e58b7e3e7205ec01f0b7e3e0202bd22700ae04fa057c1390006125c3508493081a045427c8826815b00747c940918c5e375203dc1a103f500a603d801718b202ba00bcf8700f6005c3088f910ebe01ec7c6809101ca3e640148ec70d0a2e0c88440298c221a8433080bd240200a40e08c3281233e347cd83ed0eba3e640568ec70d0a02441e681ef0f461e7c61987170eea1efc0a68048815b0fb40018479079a1e7c3df801d08d239e427280830292199401440179f2201ec1158017015a03c47c640ad81ca3e648f591871d8e0a5c90091bb0d5a11e4685879b093e0f9c303910d24be47ec1bf8da6802f02b41e191eb002e3b1a056cf9b1f1a0fb45bb8479230e0a5c14e8ec70c1602b431581af0cc6375205ed18901ca19840a780f9005207e203dc185009a3e1c0c2804d02663e44115807b028604dc05e8f8c826f3e7c7cc84a3026e000c0a7847906464a048398f9b07ce007473c80b1029101ee0c2804d02663e7c7c8822b1d8e01ec7cc8b830f861a149384133826606140268f9e802f005c8874133830a013409987f50e923b1c14e818d03de05163fa8775241a0a4a099c133030a01347cc8143878a4a4a09ec01d1cf104ce0c2804d1f22162423c800901ce031c14b9186825b0eec05c80e309f9049e1a68dbe8167094c34340998782026417a40118022045c107915d00a9020e41383792439008e00581170165005601181fd003e073400a85831f823f7c8fa82970106402c92e8e0a8107020c093812b8c1a1a8400191f503fa086487e85d30a4e0aac15281c9093a01542bb86c7104e1a3c3c584fe808b10cc040819f0089049e35081fd04321c3c2e681c90c110476107822704ad038e049842701c5008e0fd8269004502ce553915d0165045e0e5908681f70d4c6df4083802207f410c8413010640b206ec01f1dc502ce1988aa7044d01861ba80558662083c113402383ee002c08e801f1fe2007c722921b00464a1c00a913703c60bf418790031dc6012423e820a8047045c059801b0016005401182fd061e3a7406e8049042e1a9c002890715b5008e00d8675002a40148018ee31bd23a746f2868500aa402482d87730e2a1e843e0860d00061a841f783cf2416119c91c8403080a128414b905f004501563428ee300c2015414b8d2280ab18c402a40618d7e1844005804904f6055c0b6806101ba0ffc56c878b23520bcc0e58dce81bb47cc024405580aa4022059c00b002a073485f929103de0a5c00d8127250e412437982fd016604ac07d40b383de3a7c72a8ea323da11f470880dd01661d5a095d19d002a47ca093d291039a05ea02ac00b032a065c8d48aa704a6015208bc01f0342402a08ac6c50819008638086bf0a3e0084143849c82130e740ed4015802a0f146924015a52a0052082c0e7059a4be40ac80d2802b141c10c801480ab182c36685ef0bd6113c2e280550c5103fe366869e802b07dc28381ef01fe00542e0801b206e3a4c3fa86f11522078402482fd011d005628382af01fe005400d8eaf020a023c0ab890121b1041600a80e7042e4be2080c015055208540cb408fa25e055c56d812d011e13f207dc0fb1e5903fe07f81010c2200542838ded055e1a8410b86290e621b0c347890106ee4362080c60d055e1a8491c800281ff07346f640a184a6028207ec37b21b103ee865878e81bf2b342f740d9803e4972064c54f011d02f600b8d12808f0eb402340298c1a00a205dc013036902e60038246816b090c009400f801e3042026c04d002502be0c280128033006400940958a4213f2030c58100c100b6016801316f1023e2a48b00810b2fb45f980ae80e70c6c360402d8026007414640258b7a401a009c013005a39ba009c0fd005a3a4c042802d004a004c55a8c011a863a243fa91e10e9e0a5c71381e71a52))) (q (q (ReplayFast.packedGroup 6 0x1a841dd8058801f001c01b80390b62073c03980271ad6003c1f38023078a02a41e180410802177404b833101061c4c0b4829703de02ba041c0a5078a02a40648059878a020c7828a7b14fe22bc438827508920b9c2c5400f800e00dc01c80a500460f1405483c30b2a010400780c3018e02442d886270156016435083bb1e0a29ec53f88af14ba25b4438826f0892029a055c3c5008249641dd8f05146a29ec53f88af14ba21c42208275014f0b9c262912481230544093402780e60f1405480070b0e15dc2148091004e00e401b800f09a20ff40e991e7072d0246003809d0126029c26b83fd0066003c06191c90121029e1e280a9002e024c0118007092a09642bb857f078a0f0c00780c309fe01442408f05132a28d452e8a1d07921262039c3c50152005c0718073208a02f43b08c2b0dde035a039c00700e600f401c80b105e210bc38980c10123206402885ce80e70e9403981d105e20bac8e9871321c101ce01183c5015200b4003803700e60a9c060881900a24a3c03bc3bb1e0a03b2025c8e31f15005e01183c50152005c0254073854e1c4a01ac2111f0d005e01183c50152005c73c802d00ee01cc1e1800701d23e34048803d07ce02b405382970e2600d405540a7814e0f3447187a303de1dd40f582fd05263e1a053c47908fa003c763409180e603a40488076806b001c03981150b2a0b1c32880e900ee0e94091841d0291005e00b803481230e9417c82eb0246035a03bc01700e60eb41d2832d1ab101ce01183c50152012c56983c50152008c039804b002e3c141dd8007008201dc104918f012207ac374802d069a0d24541805b11ca26ec076851d006600bc50e88af09960b7c053407786622b340f680ef02860de406f85eb089e0efc675842a80e701cc03b8ad3159a4c5c198407780460f14054804a802f008c1e280a900ee00b406e801716922b4c0b740dd80ee00b4011800701ba021401440dd81d201dc016800701320bac17782e9006e43cc06c80a5027203042ce881901ba03c40c389c10fe62252078c8890fe6253206ec88d0fe625c206cc007007a0f141e180d909ae176a06cc5950c55033e4da8941030e259a04cc0e9076a0e941e2800701ae034c5ff8bcb0afe134c2678aa9154902162ca82c7022a2e2203bc08501d201da042c109040207fa03bc023078a02a415f876102a623f40ff82c7229e053c025c017004100d604c824b021203640748152804707ec0ae8093006a012c01180cf01b20214822807f0ab230ac214844b089a01dc8b44085878a02a40038085059a06ec12b80dd057d0216049808502c6157c04090d901b603ac61584b5156e45a2042c3c50152038c0038257043602140cf40e3874a08da06cc0930b2a001c04c8109058e03a408a814b171a193a067c093078a02a46d0843302fa44bc07c81e5036210b422584f48133024c8228c2700fd02461d68109231d008e025803502ba024c1e2812d01220124011832f0f0203c2011c13f244e0824011409184f6038a025c04b005600d40ae827b01c60a2a025c02b051600d40ae804b21ca137461f404b802600d402582cd056601240ae800701321864048830f0ee21bd40f7821f085a36fc82280d902ea14b46b983c08133024c25a80cf01a20afc03f809904f202e405d8af6809700ac01a815d0126001c0258157095e053c25a80e901ce033403f809904a6067c05c83310d521c020a7c2bf029e1d820abc02b0515053e1e185950d7e2844904864e80971874145403582ba024c1e280a9029a054c07480eb029e05540ab8bff009600ac01a8f651eea128c15d89de8097004c1e280490096098480d404b82b601240258eeb204e2bcc7ba404b878a0eec15d89df13c6128c025415b878a0f0c7b08ff11fea3fe401584a307764bd45364155878a020406d8551096d054e04983c501520afc3b0814b23ae035c062814f81660b420a5c1650295053604983c50152039c15f8761027a13445ff84b7029735cc04040e18b2a04dc0704149878634b46e74147878a0f0c2ca91fd093a149c2948063244618a20a1d18f03da0ddc1984139878a02a400380e7027204f40a18bcb23a60bac01c809d03a5050e1e280a9000e475c56f8039018e027461d413da21a4c1c580413981ce0f0c6ea8df10aee134426b800f072d04de2ca862b06aa189a099c3c3000e027413b803b024f1da402f4123876a0f141e1859505e22aa438986290a52309208ac3c305f20bec33586691b9d043e17c82fb057d04260038aa30412049c0f540f986ea0c5c19540f18f62280a077c1ed231e07a41b9815481db26ec4a3818712d90376073819e81b3024c39440bb817602f617682eb057d02ee1b980070b220cc41a58dbe81670dec1be807e815f3d0481a8f8c8157004c7638f8d1f3e120c7c840a9837a0062053c33f1bd5026e009859280af07bc6a6404d861e3e1201acf99002a00ac7b7402381660cb2009c02304d2004c02b80350099015e00a801302b9013609e8f90806b008c05a8025840e15ea009c023016a004c01a822b003e00948054035804604fc0f7824b231e489c05a8013006a0c846d08d2105020cc400680e9160e30348a882b30c02499c2768df1009a02d402b8ec71a2e3d0202bc2731a2e037201ac023244e004c125918f065a058c1b990d9006a026c053805704e5) (ReplayFast.packedGroup 6 0x1ce0218085012a0f1405481d305d60262023c00f002e000c0218085012a0f14054800704aa011c2bb875901d601cc1e1803d072a453c2b180d8808f0f141e1863d008e0ffc06280e9007902560078003002e02542ff85ec812b014413c80eb026502160398043001e000c1e280a9000e02141d383b5013a073c30185b505a200ec2f684dd07f6067c13b863d00b6036c09882c4810b010c0078003002e0f1405480850bda0e0c12a4047878a18f405482d10662036c8bd91c10ade011c1e040858bf6000a03bc38506fe034a039c043001e000c00b80e7027201442f6860300e60e141bf90d880e7039c1e280a9000e01cc01e83fd0c7a035c58082d105d21c4c8e04073878a02a400381d1027a0cc431e81350a6d00e601c85af006d01461e280a9000e0e0c12a809d1581010e01183c50152003c00180170bde17a4715827d1fba09541c090d907020dd41e280a90b2a157c06d80eb096e15242ba81130d2a01240a08f050109003e001801700460f140548595001e014403b804300e639e48ed805d22f6152c2ab80db05a20dcc34a8f0514060074127407380a2010c03980eb001e000c00b80070126109c212807f02c60f0405c80950daa346494d919706510256028804300e603ac001800f0126039c03b80070bd6020c0a380e0810735b4339404380a2003c0018023078a02a42ca8041008601940498427084a01fc04a85eb010612bc06680d107820afc3b0864f0b5a476204ac5d5078a15cc35f83bb1e0a21c4048c40b14f5020e049807f0786165400385eb0ca619340658d6d072a1d82021c07700a201240078003002e008c1e280a9078616540038e1f00f201742ba857922f6152c2ab8d7301b62c042f5864d059a1274041809d066216642ca864d078a010c346862d065e3c1424280859406247407b88e481070f140548d6d23a606e202ec00708560e5c2c084510896017203cc007096a0494215858108a2112c01c805d80ba2e541cd4077874a005c02883ad0652003c0018023078a02a400380e900e618c41638115010a0eec7828a7f132a280c4f188af099a0d8403340739ae6054c8ed839680a3003c0018051013e02740498add085602342a5807701d235ca028c00f1b42003c001800700e604a4028805d22f6435a039c00f00060f1403983a5074e01e41bc86c701fd01e62f5844f085645ec046854b00ef0a6406d40739c3e003c0018017078a0f0c003807700e601e402e813123fa01f4226877b24ce13c203ec301007501e622584150b8e17442f540739c3e016c02f8131089632ec2e8842b0bd645ec039810280ef387c0078003000e086c02f805b156e04bc2ab8711066101ce2ca857315d901460948007255a152c028809f222d014602e807f1975003e0018017078a02a4003821f0042003c028842700e605849568095090217da039c0170046012400983c501523e1c7c0830f04ca1bd2028c007078a02a400b8021001e03f412a809d1c3e00b400383c50152005c010800f0006179c011859504aa0b0413c813302d2016c01b803b07f6041c86080b70d2a0162010c38115ba01f42ac82c10e5a10aa007c003002e008404f809d0126003c21540218006005c1e280a90786008402885750aee109c2a5849d005a38ac08983750656095416083b504f20ac434280ce80a3005c1e280a90786001c0288e1f217610ac01d80390b020bdc13c811b01b612740e9807923b5014601080030bce0f14212823f04a6014417a8073025a020c03b8330810716540b6407781e602f40694073802e044c08180bb0f1603cc06940518afe0392010c0030bca001c010841500ba2bf42e540218006001c1e280a9002e067c007802104a6179417a916919a6014402d8afd0b9901462ca85c92426086a010ce2b08561604225814100b9003e2f283c50152109c2978fdd01b5000e00b83c50152001c001800f04be30ac049804d00fa00848b4819f0896095c21480b319d50086007825f0006013403e801707860f1405480e3012630ac0118021000e014402d8bf3025e10a415885770a96127408980f90f161a1413c80ce80a3005c007825f078a02a4001804d00fa038c10d8375022605fc0be404d84be024c615807f0ab210a42258da122d1003e01183c50152000c00b8045001e39e2022c3c50152001c04980452089000e07380028067097c007c2590096262c00e83b91f29000e01183c50152001c039800f013a024c73c8003007a06bc0e9859d0066012e7c8841b1f3900ce016802704be39e40528a15114e00cc21f83c91482012c4d882df003a1c7a025c0a5008202fc312804c806728bc028870d0181009e1e18f8c8007003c0498023078a02a473c802d013a027c0138073014a0f0c003804107ce0ffc2ce80330006100402880c101860a5c23c80970c461894198835d00963e346e5826b00ee22dc54a88f102e60b8c37083430f1901de1a28d4111da0464440404d91b23504529404b878602ba019c1ef009e0304061829708f2012a001c00f012600cc12f8023078a02a473c802d002e001c35a8063009201dc00183bb065e3c145018a49009a470a03bc3c5015202fc9478059878a01da007c02700e60f1405483c3000e00e401b800f03a61da470e400f80e6001c01c80371ad6029401183c5015201042d8800f00ba017c094821b0b96)) (q (ReplayFast.packedGroup 6 0x2c002800f0016026c3e080090c6239146f48de500260a5c385847908ce11a400880170a1a13a420184bd070d003e011800b0056402a005c023002a3d92004c06d004600548048f65057600ac805801d00123b8c00d82fd06263a740478048800f001c00786f1052e015c0054005800a3b8a011c023004a0002011c0b50001008600a8000803b0a7400740138026461a00bc0130f3500460098cac801f004c638400b8026077a004c01320c1001600991ea8003001400080091f3100060008005801a3e32000c001001e0012000c01300023d047cd800b022e3e441f680111d8e039c1578507018e030423c8abd06ae16247cf8003020900460098dd6801f004c0068f8d24363e640e68f911bda49ec7634009a43600167a0800180023e647c8800f000600747198e79001207bc0fa80048013004c93d8ec701ce002400987f507c61d2423c86fa801f004c0008f991f2249ec76380091f3a00a47c083e3000611e4719808b24d900067c380031c66000401a80130dda004c0f781f5028a3e02003c0130fe9001609f8f808007001c00280070006045c0018011001e000c2c18015078a02a41ae80171cf200840ac816707020df41c2802300ba17bc025898b14ae275c5228f810c7208b47d440239cf20f148ed80cd17fe17bc25c84d30096293c52b89d7114e18d40334021801e0f14039802f0042000c00a83c50152003c00b8e790b060f0c003802301b60bfc06990d90146064c01884b700a6013c2ba8549021a127401680370bde009c0258a15145e0f24520402d878a0f0c2ca8695005a280c52e8a35143a0f243aa40239cf20e8c01f85ef004500be010800f002e000c8ed80d5005e07f2010c003002a0f14054800f002e39e42ca802101b60dec1bf83730066097c2f5844f0856152c0168995123a01a443840338bde00ca010c00f000e131c8ed8003002a0f140548e790b2a18f425b8549004200b401b808d0067012c4c5886700d2244a016c69502263c12010ca49123a01ac43840178126058c05980db01460552007c00f0126005c0508003000e083c02a80fb032d005e0078093000600b4010807f009a058c00b4021801e00b4615809300ca000c2c18015078a02a41e180070082008401980b307060dd406d90d909ea1bbc21a844b089e450c8b481cd01ea00e47cd8f9107da3e3201cca2110be28ac4f9890b04ea151c69e40338006160c1e280a9023900b604980030b06411404080450702005e0808054801f000c2c18015078a02a473c80330006003c0088595059a1b3432985ef0bd602340b8400f801e000c00a83c5015239e42c185951c5600dc02a838307020b3432984b5002e044c03c8f0514922474035887105fe07f200bc3c5077613f4098810a801f165401686bf002e00dc0078694802f00b435f8003002e05d42f78af70e0210ac1a7808d12a60152016c003078a02a42c1802c806f000c2c183c5015238ac030400f8006160c1e280a9001e00b400b8e2b07020152016c015006639e2007c3c50152000c00a8e79001e005c12f80238096244c037898a802f1afc0ba85ef0a9610aa007c3c50152000c2c183c304b238ac02a82cd21b204aa001c3c50152165401180170006003c021804700ca00b42f785e904fa09547ee838106ea194c05184b5006e1a540c785230bfa0f0201bc3c5006e09b41dd4037878a044c7828a4900e22472016c04300061b3401b809d000e1b2c01680e90662027c02886bf008e01940078023078a02a407380eb078204ec01c803b022247047828a49132a01d448e403b827616541a58349069e048403140398b2a14845638523007618b2016c043005a0b1c0218003005a001c08a8039001e01442f685950ca217ec0a4402d806e027400180430d9a0cc404b804300061b3401b809d0662001c01c803d013e1b2c1e1802d007617742cc8395026d00b602180030d9a00dc04e8331000e00e401e800f00a217b436586bf008e01940168023078a02a402c805b0436018a02dc5950b8617743164059825e206402c40398006003c02885ed0bf600e201dd223233500e6001800f00a217b402186cd008e01941e280a90b2a022417582f90ca2034c09191c0806f000c00780510bda010c1e280a907861654003803b08b2016c01c803707fe0e5404484d105d6194201dc003001e01442f683c50152001c710807d007617ec0e9405b8006003c02885ed0786116426f85fb07fd014600180430d961b340238065002e0f14054800704aa09e413b8051013a00ec02d805f09be114c78840478086003c0018023078a02a40208e790126411421980770d7e011c1dd8f0510e101de001800f208a08fc0498081078a02a400385e900ee02f406582bf0072074a03bc003001e17a4049808100860f140548595000e194c32780cd021e35b404482be808f17541e286bf0bc60eec78280908087000c0078043208a094c11f8093000e05340a980eb01d20cc402385e90106051c09b40478086000c007904504a608fc0a980e9066213240758093010205340b28433002e001c2b78047078204ec91a929b1b7d011e129823f06621a9426483c5078616542c0845309fe12748a187f9023e18b2021c3c50086011c1c2807386fe01dc06d80eb0c79011e0398043010a02540078003002e0f14054800704aa17b4023809f010d) (q (ReplayFast.packedGroup 1 0xa002c1bd0041000e002801500063f047b2802b00f6402a002c00100063f047ef806d003236941598d4b043e001a001c00d00063fc47ef806d2006) (ReplayFast.packedGroup 0 0xa01b400c8001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33116 : (runProg 6 (evenMask 217) (s33116,get4 s33116 0) p33116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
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
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h68 h69 h73 h75 h89 h99 h101 h115 h117 h118 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s33116 := ⟨⟨⟨⟨⟨⟨(R u65 Z22 65),Z3827,Z7768,(R u65 Z22 65)⟩,⟨Z1124,Z4534,Z1124,Z1124⟩,⟨Z1924,Z5203,Z1924,Z1924⟩,⟨Z2872,(R (R Z6615 u37 37) u101 101),Z2872,Z2872⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4052,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1241 96),Z4702,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2157 u58 58),Z5610,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3131 u57 57),Z7106,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4200,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1476,Z4923,Z1476,Z1476⟩,⟨Z2344,Z5800,Z2344,Z2344⟩,⟨Z3376,Z7410,Z3376,Z3376⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4382,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1606 96),Z5062,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2478 112),(R (R Z6320 u37 37) u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3589,(R (R Z7570 u37 37) u101 101),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u11 11),Z3864,(R (R Z7807 u37 37) u101 101),(R (R (R u3 Z113 3) u4 4) u11 11)⟩,⟨Z1149,Z4576,Z1149,Z1149⟩,⟨(R Z2001 u37 37),Z5247,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R u122 Z2985 122),Z6710,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R u68 Z398 68),Z4086,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R Z1330 u58 58),Z4735,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2201,Z5642,Z2201,Z2201⟩,⟨(R u122 (R u118 Z3189 118) 122),(R Z7139 u99 99),(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩,⟨⟨Z692,Z4242,Z692,Z692⟩,⟨Z1506,Z4960,Z1506,Z1506⟩,⟨(R u112 Z2376 112),Z5856,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3439,(R Z7444 u99 99),Z3439,Z3439⟩⟩,⟨⟨(R u3 Z953 3),Z4422,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u32 Z1642 32),Z5116,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2646,Z6424,Z2646,Z2646⟩,⟨Z3639,(R (R Z7611 u37 37) u101 101),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1185,Z4624,Z1185,Z1185⟩,⟨(R u48 Z2044 48),Z5303,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6991 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z506 u73 73),Z4130,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R Z1385 u11 11),Z4770,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2249 48),Z5704,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3249,Z7201,Z3249,Z3249⟩⟩,⟨⟨Z720,Z4288,Z720,Z720⟩,⟨(R u32 Z1532 32),Z5003,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2408 48),Z6080,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3489,(R (R Z7493 u37 37) u101 101),Z3489,Z3489⟩⟩,⟨⟨Z1022,Z4460,Z1022,Z1022⟩,⟨(R u96 Z1658 96),Z5141,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2699 49),Z6485,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3704,(R (R (R Z7652 u37 37) u99 99) u101 101),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4014,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1201,Z4662,Z1201,Z1201⟩,⟨Z2083,Z5414,Z2083,Z2083⟩,⟨(R u122 Z3080 122),Z7075,(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R Z588 u11 11),Z4168,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1426 32),Z4907,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),Z5738,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7256,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z766,Z4336,Z766,Z766⟩,⟨(R u32 Z1574 32),Z5037,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2458 48),Z6164,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3533,(R (R Z7523 u37 37) u101 101),Z3533,Z3533⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4494,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u3 Z1772 3),Z5172,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2821,Z6561,Z2821,Z2821⟩,⟨Z3759,(R (R Z7704 u89 89) u99 99),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3831,(R (R (R Z7774 u37 37) u99 99) u101 101),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,Z4546,Z1129,Z1129⟩,⟨(R (R Z1948 u37 37) u54 54),Z5215,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2891,(R (R Z6624 u37 37) u101 101),Z2891,Z2891⟩⟩,⟨⟨(R Z374 u4 4),Z4060,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1247 96),Z4710,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2162 u58 58),Z5616,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3141,(R (R Z7110 u37 37) u101 101),Z3141,Z3141⟩⟩,⟨⟨Z660,Z4214,Z660,Z660⟩,⟨Z1480,Z4928,Z1480,Z1480⟩,⟨Z2348,Z5823,Z2348,Z2348⟩,⟨Z3395,Z7422,Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4390,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1627 32),Z5066,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2482 112),(R Z6357 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3596,(R Z7584 u89 89),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3873,Z7829,(R u68 Z181 68)⟩,⟨Z1160,Z4586,Z1160,Z1160⟩,⟨(R (R Z2024 u99 99) u101 101),Z5261,(R (R Z2024 u99 99) u101 101),(R (R Z2024 u99 99) u101 101)⟩,⟨(R u122 (R Z2994 u114 114) 122),Z6934,(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨Z472,Z4094,Z472,Z472⟩,⟨Z1350,Z4740,Z1350,Z1350⟩,⟨(R Z2214 u11 11),Z5658,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3194,(R (R Z7146 u37 37) u101 101),Z3194,Z3194⟩⟩,⟨⟨Z702,Z4254,Z702,Z702⟩,⟨(R Z1513 u89 89),Z4972,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2386 112),Z5864,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,(R (R (R Z7453 u37 37) u99 99) u101 101),Z3452,Z3452⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4432,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u96 Z1646 96),Z5121,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6448,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3656,Z7628,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z267,Z3978,Z267,Z267⟩,⟨Z1189,Z4632,Z1189,Z1189⟩,⟨(R u48 Z2050 48),Z5309,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,(R Z7005 u99 99),Z3035,Z3035⟩⟩,⟨⟨(R Z510 u73 73),Z4142,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u75 Z1403 75),Z4775,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2259 48),Z5715,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3253,Z7223,Z3253,Z3253⟩⟩,⟨⟨Z739,Z4298,Z739,Z739⟩,⟨(R u96 Z1546 96),Z5007,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),Z6115,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3496,(R (R Z7504 u37 37) u101 101),Z3496,Z3496⟩⟩,⟨⟨(R u68 Z1027 68),Z4468,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1723,Z5146,Z1723,Z1723⟩,⟨(R u118 Z2780 118),(R (R (R Z6502 u37 37) u89 89) u101 101),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3715,(R (R Z7661 u37 37) u101 101),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z308,Z4022,Z308,Z308⟩,⟨(R u32 Z1210 32),Z4672,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5537,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3087,Z7083,Z3087,Z3087⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4176,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1440 96),Z4911,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2307,Z5744,Z2307,Z2307⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7265 u37 37) u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z770,Z4346,Z770,Z770⟩,⟨(R u32 Z1578 32),Z5045,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2464 48),Z6195,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3543,(R Z7535 u99 99),Z3543,Z3543⟩⟩,⟨⟨(R (R Z1091 u69 69) u117 117),Z4506,(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,⟨Z1819,Z5181,Z1819,Z1819⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R (R Z6571 u37 37) u99 99) u101 101),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3763,(R (R (R Z7710 u37 37) u89 89) u101 101),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3855,(R Z7785 u99 99),(R u65 Z67 65)⟩,⟨(R u118 Z1134 118),Z4556,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1967 118),Z5230,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2930 113),Z6649,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z379 u4 4),Z4068,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4720,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u122 Z2172 122),Z5623,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R Z3155 u117 117),Z7117,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4222,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1484,Z4932,Z1484,Z1484⟩,⟨(R u48 Z2352 48),Z5827,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3415,Z7427,Z3415,Z3415⟩⟩,⟨⟨Z930,Z4398,Z930,Z930⟩,⟨(R u32 Z1631 32),Z5071,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2487 112),Z6377,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3616,(R (R (R Z7597 u37 37) u99 99) u101 101),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3877,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1173,Z4596,Z1173,Z1173⟩,⟨(R Z2028 u99 99),Z5266,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2999,Z6961,Z2999,Z2999⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4106,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1354 u89 89),Z4747,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u75 Z2228 75),Z5681,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3211,Z7154,Z3211,Z3211⟩⟩,⟨⟨Z706,Z4270,Z706,Z706⟩,⟨(R Z1518 u89 89),Z4984,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2399,Z5872,Z2399,Z2399⟩,⟨Z3458,(R Z7460 u99 99),Z3458,Z3458⟩⟩,⟨⟨Z990,Z4440,Z990,Z990⟩,⟨(R u96 Z1650 96),Z5127,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2674,(R Z6457 u99 99),Z2674,Z2674⟩,⟨Z3674,(R (R (R Z7635 u37 37) u89 89) u101 101),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z288,Z3990,Z288,Z288⟩,⟨Z1193,Z4642,Z1193,Z1193⟩,⟨(R u112 Z2065 112),Z5337,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3049 u115 115),Z7040,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u75 Z557 75),Z4152,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R Z1408 u89 89),Z4782,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2273 112),Z5725,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3258,Z7234,Z3258,Z3258⟩⟩,⟨⟨(R Z747 u11 11),Z4310,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1556 96),Z5019,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2432 112),Z6132,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3515,Z7511,Z3515,Z3515⟩⟩,⟨⟨(R u68 Z1035 68),Z4478,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1749,Z5155,Z1749,Z1749⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6519 u89 89),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3721,Z7669,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4032,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u32 Z1218 32),Z4682,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2131 u73 73),Z5550,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u122 Z3094 122),Z7091,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R u68 Z606 68),Z4184,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1450 96),Z4915,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2319 u37 37),Z5765,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3328,Z7292,Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4360,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1582 32),Z5053,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2469 48),Z6208,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3559,(R (R Z7540 u37 37) u101 101),Z3559,Z3559⟩⟩,⟨⟨Z1096,Z4514,Z1096,Z1096⟩,⟨(R Z1843 u4 4),Z5186,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2840,(R Z6588 u99 99),Z2840,Z2840⟩,⟨Z3771,(R (R (R Z7733 u37 37) u99 99) u101 101),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3860,(R (R Z7799 u37 37) u101 101),(R u65 Z71 65)⟩,⟨(R u118 Z1140 118),Z4568,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1977,Z5239,Z1977,Z1977⟩,⟨(R u122 Z2975 122),Z6668,(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨(R u68 Z386 68),Z4078,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1309,Z4730,Z1309,Z1309⟩,⟨(R u122 Z2181 122),Z5636,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R (R Z3179 u54 54) u58 58),Z7133,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z677,Z4230,Z677,Z677⟩,⟨Z1490,Z4936,Z1490,Z1490⟩,⟨(R u48 Z2362 48),Z5836,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3432,(R (R (R Z7436 u37 37) u89 89) u101 101),Z3432,Z3432⟩⟩,⟨⟨Z936,Z4410,Z936,Z936⟩,⟨(R u32 Z1636 32),Z5097,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2520 113),Z6412,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3620,(R (R Z7605 u37 37) u101 101),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3881,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1178,Z4614,Z1178,Z1178⟩,⟨(R u48 Z2035 48),Z5287,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3018,(R Z6973 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z498,Z4118,Z498,Z498⟩,⟨Z1373,Z4757,Z1373,Z1373⟩,⟨Z2242,Z5694,Z2242,Z2242⟩,⟨Z3234,Z7168,Z3234,Z3234⟩⟩,⟨⟨Z716,Z4278,Z716,Z716⟩,⟨(R u32 Z1522 32),Z4990,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2404 48),Z6054,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3464,(R (R Z7466 u37 37) u101 101),Z3464,Z3464⟩⟩,⟨⟨(R Z1014 u4 4),Z4450,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u96 Z1654 96),Z5133,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6464 u37 37) u101 101),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3684,(R (R Z7644 u37 37) u101 101),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z293,Z4006,Z293,Z293⟩,⟨Z1197,Z4650,Z1197,Z1197⟩,⟨(R u112 Z2073 112),Z5391,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3074 u58 58),Z7049,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4160,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1419 32),Z4903,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),Z5732,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3262,(R (R (R Z7240 u37 37) u89 89) u101 101),Z3262,Z3262⟩⟩,⟨⟨(R u75 Z762 75),Z4326,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1560 96),Z5027,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2436 112),(R (R Z6140 u37 37) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3525,(R Z7518 u89 89),Z3525,Z3525⟩⟩,⟨⟨Z1046,Z4486,Z1046,Z1046⟩,⟨(R Z1761 u114 114),Z5160,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2796,(R (R Z6540 u37 37) u101 101),Z2796,Z2796⟩,⟨Z3735,(R (R (R Z7689 u37 37) u89 89) u101 101),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z335,Z4044,Z335,Z335⟩,⟨(R u96 Z1232 96),Z4694,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,Z5597,Z2136,Z2136⟩,⟨Z3109,(R (R Z7099 u37 37) u101 101),Z3109,Z3109⟩⟩,⟨⟨Z622,Z4192,Z622,Z622⟩,⟨(R u96 Z1457 96),Z4919,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2337,Z5781,Z2337,Z2337⟩,⟨Z3337,(R Z7402 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4372,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1602 96),Z5058,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2474 112),Z6293,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3566,Z7551,Z3566,Z3566⟩⟩,⟨⟨(R Z1117 u54 54),Z4522,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u68 Z1860 68),Z5197,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2866 u54 54),(R (R Z6605 u37 37) u101 101),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3794,(R (R Z7746 u37 37) u101 101),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R (R (R Z7769 u37 37) u99 99) u101 101),(R u65 Z23 65)⟩,⟨(R u118 Z1125 118),Z4536,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1937,Z5211,Z1937,Z1937⟩,⟨Z2873,(R (R Z6616 u37 37) u101 101),Z2873,Z2873⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4054,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1242 96),Z4704,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2158,Z5611,Z2158,Z2158⟩,⟨Z3132,(R Z7107 u89 89),Z3132,Z3132⟩⟩,⟨⟨Z647,Z4202,Z647,Z647⟩,⟨Z1477,Z4924,Z1477,Z1477⟩,⟨(R Z2345 u101 101),Z5805,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3392,Z7413,Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4384,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1607 96),Z5063,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2479 112),Z6345,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3591,Z7574,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3866,(R (R Z7813 u37 37) u101 101),(R u68 Z178 68)⟩,⟨Z1151,Z4578,Z1151,Z1151⟩,⟨Z2002,Z5253,Z2002,Z2002⟩,⟨(R u122 Z2988 122),Z6712,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z403,Z4088,Z403,Z403⟩,⟨(R Z1333 u58 58),Z4736,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2203,Z5646,Z2203,Z2203⟩,⟨(R u122 Z3190 122),(R Z7141 u99 99),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z694,Z4246,Z694,Z694⟩,⟨Z1507,Z4968,Z1507,Z1507⟩,⟨(R u112 Z2377 112),Z5857,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3446,(R (R Z7445 u37 37) u101 101),Z3446,Z3446⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4426,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1643 96),Z5117,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2647,Z6428,Z2647,Z2647⟩,⟨Z3641,Z7617,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z261,Z3886,Z261,Z261⟩,⟨Z1186,Z4626,Z1186,Z1186⟩,⟨(R u48 Z2045 48),Z5304,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3029,(R Z6992 u99 99),Z3029,Z3029⟩⟩,⟨⟨(R Z507 u73 73),Z4134,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u75 Z1394 75),Z4771,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2253 48),Z5706,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3250,(R (R Z7207 u37 37) u101 101),Z3250,Z3250⟩⟩,⟨⟨Z721,Z4290,Z721,Z721⟩,⟨(R u32 Z1533 32),Z5004,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2409 48),Z6098,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3491,Z7497,Z3491,Z3491⟩⟩,⟨⟨(R u68 Z1023 68),Z4462,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5143,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 Z2774 118),Z6489,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3706,(R Z7658 u99 99),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4016,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1203 32),Z4666,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2084,Z5417,Z2084,Z2084⟩,⟨(R u122 Z3081 122),Z7076,(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4170,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1430 32),Z4908,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2292,Z5741,Z2292,Z2292⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7257 u37 37) u99 99) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u75 Z767 75),Z4338,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1575 32),Z5040,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2460 48),Z6168,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3534,Z7525,Z3534,Z3534⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4496,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u3 Z1774 3),Z5173,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2822,Z6565,Z2822,Z2822⟩,⟨Z3760,(R (R (R Z7705 u37 37) u89 89) u101 101),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3832,(R (R (R Z7775 u37 37) u99 99) u101 101),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u118 Z1130 118),Z4548,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z1950 u54 54),Z5216,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R (R Z6628 u37 37) u101 101),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R Z375 u4 4),Z4062,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1250,Z4714,Z1250,Z1250⟩,⟨(R u122 Z2165 122),Z5618,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z3147,Z7111,Z3147,Z3147⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4216,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1481,Z4929,Z1481,Z1481⟩,⟨(R u48 Z2349 48),Z5824,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,Z7424,Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4392,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z5068,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2483 112),Z6361,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3613,(R Z7588 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3874,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1161,Z4588,Z1161,Z1161⟩,⟨(R (R Z2025 u99 99) u101 101),Z5263,(R (R Z2025 u99 99) u101 101),(R (R Z2025 u99 99) u101 101)⟩,⟨(R u122 (R Z2996 u114 114) 122),(R Z6935 u89 89),(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨Z475,Z4098,Z475,Z475⟩,⟨(R u122 Z1351 122),Z4744,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2218,Z5661,Z2218,Z2218⟩,⟨(R u122 (R u118 Z3201 118) 122),(R (R Z7148 u37 37) u101 101),(R u122 (R u118 Z3201 118) 122),(R u122 (R u118 Z3201 118) 122)⟩⟩,⟨⟨Z703,Z4258,Z703,Z703⟩,⟨(R Z1514 u89 89),Z4980,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2387 112),Z5868,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,(R Z7454 u99 99),Z3454,Z3454⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4434,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u96 Z1647 96),Z5122,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2671,(R Z6449 u89 89),Z2671,Z2671⟩,⟨Z3658,Z7629,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3982,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1190,Z4634,Z1190,Z1190⟩,⟨(R u112 Z2058 112),Z5312,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3044,(R (R Z7009 u37 37) u101 101),Z3044,Z3044⟩⟩,⟨⟨(R u75 Z544 75),Z4146,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1404,Z4777,Z1404,Z1404⟩,⟨(R u48 Z2260 48),Z5718,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3254,(R Z7227 u89 89),Z3254,Z3254⟩⟩,⟨⟨Z740,Z4302,Z740,Z740⟩,⟨(R u96 Z1547 96),Z5014,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),Z6120,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3500,Z7505,Z3500,Z3500⟩⟩,⟨⟨(R u68 Z1029 68),Z4470,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5147,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R (R Z6504 u37 37) u89 89) u101 101),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3716,(R (R Z7663 u37 37) u101 101),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z309,Z4026,Z309,Z309⟩,⟨(R u32 Z1212 32),Z4674,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5543,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3088,Z7085,Z3088,Z3088⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4178,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1444 96),Z4912,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2314,Z5745,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7270 u37 37) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z774,Z4350,Z774,Z774⟩,⟨(R u32 Z1579 32),Z5046,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2465 48),(R Z6197 u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3553,(R Z7537 u99 99),Z3553,Z3553⟩⟩,⟨⟨(R (R Z1093 u69 69) u117 117),Z4508,(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,⟨Z1820,Z5183,Z1820,Z1820⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R Z6572 u37 37) u99 99) u101 101),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3764,(R (R (R Z7711 u37 37) u89 89) u101 101),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3856,(R Z7792 u99 99),(R u65 Z68 65)⟩,⟨(R u118 Z1137 118),Z4558,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1969 118),Z5236,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2933 113),Z6652,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u68 Z380 68),Z4070,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4722,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u122 Z2176 122),Z5624,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R Z3156 u117 117),(R (R (R Z7120 u37 37) u89 89) u101 101),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4224,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1485,Z4933,Z1485,Z1485⟩,⟨(R u48 Z2359 48),Z5830,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3417,Z7433,Z3417,Z3417⟩⟩,⟨⟨(R Z932 u114 114),Z4402,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u32 Z1632 32),Z5072,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6397,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3617,(R Z7598 u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3878,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1174,Z4602,Z1174,Z1174⟩,⟨(R (R Z2029 u99 99) u101 101),Z5267,(R (R Z2029 u99 99) u101 101),(R (R Z2029 u99 99) u101 101)⟩,⟨Z3005,(R (R Z6963 u37 37) u101 101),Z3005,Z3005⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4110,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1360,Z4748,Z1360,Z1360⟩,⟨(R u75 Z2231 75),Z5684,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3222,Z7157,Z3222,Z3222⟩⟩,⟨⟨Z707,Z4272,Z707,Z707⟩,⟨Z1519,Z4985,Z1519,Z1519⟩,⟨Z2401,Z5879,Z2401,Z2401⟩,⟨Z3460,(R (R Z7461 u37 37) u101 101),Z3460,Z3460⟩⟩,⟨⟨Z991,Z4442,Z991,Z991⟩,⟨(R u96 Z1651 96),Z5128,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6460 u99 99),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3675,(R Z7636 u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z289,Z3994,Z289,Z289⟩,⟨Z1194,Z4644,Z1194,Z1194⟩,⟨(R u112 Z2067 112),Z5362,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3051 u115 115),Z7041,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4154,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1413,Z4854,Z1413,Z1413⟩,⟨(R u112 Z2274 112),Z5727,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3259,Z7236,Z3259,Z3259⟩⟩,⟨⟨Z748,Z4314,Z748,Z748⟩,⟨(R u96 Z1557 96),Z5020,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2433 112),(R Z6136 u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3521,(R (R Z7513 u89 89) u99 99),Z3521,Z3521⟩⟩,⟨⟨Z1037,Z4480,Z1037,Z1037⟩,⟨Z1756,Z5156,Z1756,Z1756⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6520 u89 89),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨Z3722,Z7672,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4034,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u32 Z1219 32),Z4686,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2133 u73 73),Z5560,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3103,(R Z7096 u89 89),Z3103,Z3103⟩⟩,⟨⟨(R u68 Z611 68),Z4186,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u96 Z1451 96),Z4916,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2331,Z5767,Z2331,Z2331⟩,⟨Z3331,Z7399,Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4362,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1599 96),Z5055,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),Z6209,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3560,(R (R Z7542 u37 37) u101 101),Z3560,Z3560⟩⟩,⟨⟨Z1100,Z4516,Z1100,Z1100⟩,⟨(R Z1844 u4 4),Z5189,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R Z2862 u54 54),(R Z6596 u99 99),(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3773,(R Z7739 u99 99),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3861,(R (R Z7801 u37 37) u101 101),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u118 Z1141 118),Z4570,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1996,Z5240,Z1996,Z1996⟩,⟨(R u122 Z2978 122),Z6672,(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z389,Z4080,Z389,Z389⟩,⟨Z1312,Z4732,Z1312,Z1312⟩,⟨(R u122 Z2182 122),Z5637,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R (R Z3180 u54 54) u58 58),Z7135,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z678,Z4234,Z678,Z678⟩,⟨Z1500,Z4941,Z1500,Z1500⟩,⟨(R u48 Z2363 48),Z5841,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,(R Z7437 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z941,Z4414,Z941,Z941⟩,⟨(R u32 Z1637 32),Z5100,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R Z6416 u99 99),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3632,(R (R Z7606 u37 37) u101 101),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3882,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨Z1180,Z4616,Z1180,Z1180⟩,⟨(R u48 Z2038 48),Z5293,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6981,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z501,Z4122,Z501,Z501⟩,⟨Z1375,Z4763,Z1375,Z1375⟩,⟨(R u48 Z2243 48),Z5696,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3235,Z7169,Z3235,Z3235⟩⟩,⟨⟨Z717,Z4280,Z717,Z717⟩,⟨(R u32 Z1523 32),Z4995,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2405 48),Z6061,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3465,(R (R Z7467 u37 37) u101 101),Z3465,Z3465⟩⟩,⟨⟨(R Z1015 u4 4),Z4452,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u96 Z1655 96),Z5136,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2679 u115 115),Z6465,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3697,Z7646,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4008,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1198,Z4654,Z1198,Z1198⟩,⟨(R u112 Z2074 112),Z5393,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3075 u58 58),Z7052,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4162,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1420 32),Z4904,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),Z5733,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3264,(R Z7241 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R u75 Z763 75),Z4328,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1561 96),Z5028,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2437 112),Z6148,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3528,(R Z7520 u89 89),Z3528,Z3528⟩⟩,⟨⟨Z1051,Z4488,Z1051,Z1051⟩,⟨(R Z1762 u114 114),Z5163,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2797,Z6541,Z2797,Z2797⟩,⟨Z3737,(R Z7691 u89 89),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z336,Z4046,Z336,Z336⟩,⟨(R u96 Z1235 96),Z4696,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2138,Z5599,Z2138,Z2138⟩,⟨Z3115,Z7101,Z3115,Z3115⟩⟩,⟨⟨Z628,Z4194,Z628,Z628⟩,⟨(R u96 Z1458 96),Z4920,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2340,Z5782,Z2340,Z2340⟩,⟨Z3339,(R (R Z7403 u37 37) u101 101),Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4374,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1603 96),Z5059,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),(R Z6307 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3569,Z7563,Z3569,Z3569⟩⟩,⟨⟨(R Z1119 u54 54),Z4526,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u68 Z1863 68),Z5198,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u118 Z2867 118),(R (R Z6607 u37 37) u101 101),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3821,(R (R Z7747 u37 37) u101 101),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3829,(R (R (R Z7770 u37 37) u99 99) u101 101),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨Z1127,Z4538,Z1127,Z1127⟩,⟨Z1942,Z5212,Z1942,Z1942⟩,⟨(R u118 Z2878 118),(R (R Z6621 u37 37) u101 101),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4056,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1244 96),Z4706,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2159 u58 58),Z5612,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3134,Z7108,Z3134,Z3134⟩⟩,⟨⟨Z648,Z4210,Z648,Z648⟩,⟨Z1478,Z4926,Z1478,Z1478⟩,⟨(R Z2346 u101 101),Z5809,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3393,(R (R Z7415 u37 37) u101 101),Z3393,Z3393⟩⟩,⟨⟨Z883,Z4386,Z883,Z883⟩,⟨(R u96 Z1608 96),Z5064,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2480 112),Z6347,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3594,Z7577,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3868,(R (R Z7814 u37 37) u101 101),(R u68 Z179 68)⟩,⟨Z1154,Z4582,Z1154,Z1154⟩,⟨Z2013,Z5258,Z2013,Z2013⟩,⟨(R u122 Z2991 122),(R Z6892 u99 99),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z459,Z4090,Z459,Z459⟩,⟨(R u122 Z1348 122),Z4737,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R Z2211 u11 11),Z5652,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R u122 Z3191 122),(R Z7143 u99 99),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z695,Z4248,Z695,Z695⟩,⟨Z1508,Z4969,Z1508,Z1508⟩,⟨(R u112 Z2378 112),Z5859,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3447,Z7451,Z3447,Z3447⟩⟩,⟨⟨Z967,Z4428,Z967,Z967⟩,⟨(R u96 Z1644 96),Z5118,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2648,Z6436,Z2648,Z2648⟩,⟨Z3652,Z7619,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z262,Z3974,Z262,Z262⟩,⟨Z1187,Z4628,Z1187,Z1187⟩,⟨(R u48 Z2047 48),Z5305,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3031,(R (R (R Z7001 u37 37) u99 99) u101 101),Z3031,Z3031⟩⟩,⟨⟨(R Z508 u73 73),Z4138,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1395,Z4773,Z1395,Z1395⟩,⟨(R u48 Z2254 48),Z5707,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3251,Z7208,Z3251,Z3251⟩⟩,⟨⟨Z723,Z4294,Z723,Z723⟩,⟨(R u32 Z1534 32),Z5005,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2410 48),Z6102,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3493,(R Z7501 u89 89),Z3493,Z3493⟩⟩,⟨⟨Z1024,Z4464,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5144,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 Z2775 118),Z6490,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3708,(R Z7659 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z300,Z4018,Z300,Z300⟩,⟨(R u32 Z1206 32),Z4668,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5459,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u122 Z3082 122),Z7081,(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨(R Z591 u4 4),Z4172,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1431 32),Z4909,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,Z5742,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7261 u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u75 Z768 75),Z4342,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1576 32),Z5041,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2461 48),Z6177,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3540,(R (R (R Z7531 u37 37) u99 99) u101 101),Z3540,Z3540⟩⟩,⟨⟨Z1070,Z4498,Z1070,Z1070⟩,⟨(R u3 Z1783 3),Z5176,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2823,(R (R (R Z6569 u37 37) u99 99) u101 101),Z2823,Z2823⟩,⟨Z3761,(R (R (R Z7706 u37 37) u89 89) u101 101),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3852,(R Z7780 u99 99),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u118 Z1131 118),Z4550,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1962 118),Z5217,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u122 (R u113 Z2924 113) 122),Z6632,(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z377,Z4064,Z377,Z377⟩,⟨Z1255,Z4716,Z1255,Z1255⟩,⟨(R u122 Z2168 122),Z5619,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R Z3152 u117 117),Z7112,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4218,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1482,Z4930,Z1482,Z1482⟩,⟨(R u48 Z2350 48),Z5825,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3399,(R Z7425 u99 99),Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4394,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1629 32),Z5069,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2484 112),(R Z6365 u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3614,(R (R Z7589 u37 37) u101 101),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3875,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1164,Z4590,Z1164,Z1164⟩,⟨(R (R Z2026 u99 99) u101 101),Z5264,(R (R Z2026 u99 99) u101 101),(R (R Z2026 u99 99) u101 101)⟩,⟨(R u122 (R Z2997 u114 114) 122),Z6945,(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨Z478,Z4102,Z478,Z478⟩,⟨(R u122 Z1352 122),Z4745,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u75 Z2219 75),Z5671,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u122 (R u118 Z3202 118) 122),(R (R Z7150 u37 37) u101 101),(R u122 (R u118 Z3202 118) 122),(R u122 (R u118 Z3202 118) 122)⟩⟩,⟨⟨Z704,Z4262,Z704,Z704⟩,⟨(R Z1515 u89 89),Z4981,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2389 112),Z5870,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3455,(R Z7457 u99 99),Z3455,Z3455⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4436,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u96 Z1648 96),Z5125,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2672,Z6453,Z2672,Z2672⟩,⟨Z3660,(R Z7633 u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3984,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1191,Z4638,Z1191,Z1191⟩,⟨(R u112 Z2061 112),Z5330,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3046 u115 115),(R (R Z7014 u37 37) u101 101),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u75 Z545 75),Z4148,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u75 Z1405 75),Z4778,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2261 48),Z5720,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3255,(R (R Z7230 u37 37) u101 101),Z3255,Z3255⟩⟩,⟨⟨(R Z745 u11 11),Z4304,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1548 96),Z5015,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2430 112),(R Z6128 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3509,Z7508,Z3509,Z3509⟩⟩,⟨⟨(R u68 Z1031 68),Z4474,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5150,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6509 u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3718,(R (R Z7665 u37 37) u101 101),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z310,Z4028,Z310,Z310⟩,⟨(R u32 Z1215 32),Z4676,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,Z5547,Z2110,Z2110⟩,⟨(R u122 Z3092 122),(R Z7086 u99 99),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R u75 Z601 75),Z4180,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1445 96),Z4913,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2316 u37 37),Z5746,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3318,(R (R Z7271 u37 37) u101 101),Z3318,Z3318⟩⟩,⟨⟨Z777,Z4352,Z777,Z777⟩,⟨(R u32 Z1580 32),Z5049,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2467 48),(R Z6200 u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3555,(R Z7538 u99 99),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1094 u69 69) u117 117),Z4510,(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,⟨Z1821,Z5184,Z1821,Z1821⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6577 u99 99),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3765,(R Z7717 u89 89),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3858,(R Z7796 u99 99),(R u65 Z69 65)⟩,⟨Z1138,Z4560,Z1138,Z1138⟩,⟨(R u118 Z1970 118),Z5237,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2936 113),Z6660,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z383,Z4072,Z383,Z383⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4724,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u122 Z2178 122),Z5625,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R Z3157 u117 117),(R Z7124 u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z671,Z4226,Z671,Z671⟩,⟨Z1486,Z4934,Z1486,Z1486⟩,⟨(R u48 Z2360 48),Z5831,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3418,(R Z7434 u89 89),Z3418,Z3418⟩⟩,⟨⟨(R Z933 u114 114),Z4404,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u32 Z1633 32),Z5083,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2518 113),Z6401,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,(R Z7601 u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3879,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1175,Z4604,Z1175,Z1175⟩,⟨Z2030,Z5272,Z2030,Z2030⟩,⟨Z3006,Z6964,Z3006,Z3006⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4114,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1362,Z4749,Z1362,Z1362⟩,⟨(R u75 Z2234 75),Z5691,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3228,Z7159,Z3228,Z3228⟩⟩,⟨⟨Z714,Z4274,Z714,Z714⟩,⟨(R u32 Z1520 32),Z4986,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2402 48),Z5951,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3462,(R (R Z7462 u37 37) u101 101),Z3462,Z3462⟩⟩,⟨⟨Z993,Z4444,Z993,Z993⟩,⟨(R u96 Z1652 96),Z5129,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6461 u37 37) u101 101),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3677,(R Z7639 u89 89),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z290,Z3998,Z290,Z290⟩,⟨Z1195,Z4646,Z1195,Z1195⟩,⟨(R u112 Z2070 112),Z5374,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3052,(R Z7044 u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4156,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1414 32),Z4887,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2275 112),Z5730,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3260,Z7237,Z3260,Z3260⟩⟩,⟨⟨(R Z749 u11 11),Z4318,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1558 96),Z5022,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2434 112),(R (R Z6137 u37 37) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3522,(R (R (R Z7514 u37 37) u89 89) u101 101),Z3522,Z3522⟩⟩,⟨⟨Z1042,Z4482,Z1042,Z1042⟩,⟨(R Z1759 u114 114),Z5158,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2787,(R Z6529 u89 89),Z2787,Z2787⟩,⟨Z3724,Z7674,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z320,Z4038,Z320,Z320⟩,⟨(R u32 Z1221 32),Z4688,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2134 u73 73),Z5581,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3105,Z7097,Z3105,Z3105⟩⟩,⟨⟨Z618,Z4188,Z618,Z618⟩,⟨(R u96 Z1452 96),Z4917,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2333,Z5772,Z2333,Z2333⟩,⟨Z3333,(R Z7400 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4366,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1600 96),Z5056,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2472 112),Z6212,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3561,(R (R Z7544 u37 37) u101 101),Z3561,Z3561⟩⟩,⟨⟨Z1101,Z4518,Z1101,Z1101⟩,⟨(R u68 Z1857 68),Z5192,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2864 u54 54),(R Z6600 u99 99),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3774,(R (R Z7741 u37 37) u101 101),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3862,(R (R Z7802 u37 37) u101 101),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1142,Z4572,Z1142,Z1142⟩,⟨Z1997,Z5241,Z1997,Z1997⟩,⟨(R u122 Z2982 122),Z6696,(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨(R u68 Z391 68),Z4082,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1315,Z4733,Z1315,Z1315⟩,⟨Z2184,Z5638,Z2184,Z2184⟩,⟨(R Z3182 u54 54),(R (R (R Z7137 u37 37) u99 99) u101 101),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z679,Z4236,Z679,Z679⟩,⟨Z1501,Z4956,Z1501,Z1501⟩,⟨(R u48 Z2364 48),Z5852,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,(R Z7442 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u3 Z942 3),Z4416,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u32 Z1638 32),Z5110,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2628,(R (R Z6418 u37 37) u101 101),Z2628,Z2628⟩,⟨Z3633,(R (R Z7608 u37 37) u101 101),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3883,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨Z1181,Z4618,Z1181,Z1181⟩,⟨(R u48 Z2039 48),Z5296,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6983 u89 89) u99 99),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z503,Z4124,Z503,Z503⟩,⟨Z1378,Z4768,Z1378,Z1378⟩,⟨(R u48 Z2247 48),Z5700,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3236,(R (R Z7194 u37 37) u101 101),Z3236,Z3236⟩⟩,⟨⟨Z718,Z4282,Z718,Z718⟩,⟨(R u32 Z1530 32),Z5001,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2406 48),(R Z6065 u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3467,Z7473,Z3467,Z3467⟩⟩,⟨⟨(R u68 Z1018 68),Z4454,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u96 Z1656 96),Z5137,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2692 49),Z6469,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3701,Z7648,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4010,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1199,Z4656,Z1199,Z1199⟩,⟨(R u112 Z2076 112),Z5394,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3077,Z7070,Z3077,Z3077⟩⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,⟨(R u32 Z1424 32),Z4905,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2285 112),Z5736,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7246 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z764,Z4330,Z764,Z764⟩,⟨Z1572,Z5030,Z1572,Z1572⟩,⟨Z2453,Z6155,Z2453,Z2453⟩,⟨Z3530,(R Z7521 u89 89),Z3530,Z3530⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4490,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1763 u114 114),Z5164,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2807,Z6543,Z2807,Z2807⟩,⟨Z3756,(R Z7696 u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z346,Z4048,Z346,Z346⟩,⟨(R u96 Z1236 96),Z4698,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2145,Z5602,Z2145,Z2145⟩,⟨Z3121,Z7103,Z3121,Z3121⟩⟩,⟨⟨Z634,Z4196,Z634,Z634⟩,⟨Z1466,Z4921,Z1466,Z1466⟩,⟨(R Z2342 u101 101),Z5785,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3340,Z7404,Z3340,Z3340⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4378,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1604 96),Z5060,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2476 112),(R Z6315 u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3572,Z7568,Z3572,Z3572⟩⟩,⟨⟨(R Z1121 u54 54),Z4528,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u68 Z1864 68),Z5200,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u118 Z2869 118),(R (R Z6608 u37 37) u101 101),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3823,Z7752,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,(R (R (R Z7772 u37 37) u99 99) u101 101),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u118 Z1128 118),Z4542,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R Z1945 u37 37) u54 54),Z5213,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R u118 Z2879 118),(R (R Z6623 u37 37) u101 101),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,⟨(R u96 Z1245 96),Z4708,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2161 u58 58),Z5615,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3135,(R Z7109 u99 99),Z3135,Z3135⟩⟩,⟨⟨Z654,Z4212,Z654,Z654⟩,⟨Z1479,Z4927,Z1479,Z1479⟩,⟨(R Z2347 u101 101),Z5816,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3394,Z7416,Z3394,Z3394⟩⟩,⟨⟨Z894,Z4388,Z894,Z894⟩,⟨Z1624,Z5065,Z1624,Z1624⟩,⟨(R u112 Z2481 112),Z6353,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3595,(R (R (R Z7580 u37 37) u89 89) u101 101),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3869,(R (R Z7817 u37 37) u101 101),(R u68 Z180 68)⟩,⟨Z1159,Z4584,Z1159,Z1159⟩,⟨Z2023,Z5259,Z2023,Z2023⟩,⟨(R u122 (R Z2993 u114 114) 122),(R (R Z6893 u37 37) u101 101),(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z471,Z4092,Z471,Z471⟩,⟨(R u122 Z1349 122),Z4738,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R Z2212 u11 11),Z5656,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u118 Z3193 118),(R (R Z7145 u37 37) u101 101),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z697,Z4250,Z697,Z697⟩,⟨Z1512,Z4970,Z1512,Z1512⟩,⟨(R u112 Z2385 112),Z5862,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,Z7452,Z3451,Z3451⟩⟩,⟨⟨(R Z984 u115 115),Z4430,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u96 Z1645 96),Z5120,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6445,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3654,Z7621,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z263,Z3976,Z263,Z263⟩,⟨Z1188,Z4630,Z1188,Z1188⟩,⟨(R u48 Z2048 48),Z5306,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3032,(R Z7002 u99 99),Z3032,Z3032⟩⟩,⟨⟨(R Z509 u73 73),Z4140,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u75 Z1396 75),Z4774,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2255 48),Z5710,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3252,(R (R Z7219 u37 37) u101 101),Z3252,Z3252⟩⟩,⟨⟨Z724,Z4296,Z724,Z724⟩,⟨(R u32 Z1535 32),Z5006,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2411 48),Z6114,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3495,(R Z7503 u99 99),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z1025 68),Z4466,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1712,Z5145,Z1712,Z1712⟩,⟨(R u118 Z2776 118),(R (R Z6500 u89 89) u99 99),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3710,(R (R Z7660 u37 37) u101 101),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4020,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1209 32),Z4670,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5535,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3086,Z7082,Z3086,Z3086⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4174,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u32 Z1432 32),Z4910,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2302,Z5743,Z2302,Z2302⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7264 u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u75 Z769 75),Z4344,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u32 Z1577 32),Z5042,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2462 48),Z6185,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3542,(R Z7532 u99 99),Z3542,Z3542⟩⟩,⟨⟨(R Z1089 u69 69),Z4502,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z1818,Z5177,Z1818,Z1818⟩,⟨Z2833,(R (R (R Z6570 u37 37) u99 99) u101 101),Z2833,Z2833⟩,⟨Z3762,(R (R (R Z7708 u37 37) u89 89) u101 101),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3854,(R Z7783 u99 99),(R u65 Z66 65)⟩,⟨Z1133,Z4554,Z1133,Z1133⟩,⟨(R u118 Z1966 118),Z5222,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u122 (R u113 Z2927 113) 122),Z6640,(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨(R Z378 u4 4),Z4066,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4718,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u122 Z2170 122),Z5620,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R Z3153 u117 117),Z7114,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z667 u73 73),Z4220,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1483,Z4931,Z1483,Z1483⟩,⟨(R u48 Z2351 48),Z5826,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3412,(R (R Z7426 u37 37) u101 101),Z3412,Z3412⟩⟩,⟨⟨Z920,Z4396,Z920,Z920⟩,⟨(R u32 Z1630 32),Z5070,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2485 112),Z6373,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3615,Z7593,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3876,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1167,Z4592,Z1167,Z1167⟩,⟨(R Z2027 u101 101),Z5265,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u122 (R Z2998 u114 114) 122),Z6952,(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4104,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u122 Z1353 122),Z4746,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u75 Z2225 75),Z5678,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u122 Z3203 122),(R (R Z7151 u37 37) u101 101),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z705,Z4266,Z705,Z705⟩,⟨(R Z1517 u89 89),Z4982,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2390 112),Z5871,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3456,(R Z7459 u99 99),Z3456,Z3456⟩⟩,⟨⟨Z989,Z4438,Z989,Z989⟩,⟨(R u96 Z1649 96),Z5126,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2673,Z6456,Z2673,Z2673⟩,⟨Z3672,(R (R Z7634 u89 89) u99 99),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z287,Z3986,Z287,Z287⟩,⟨Z1192,Z4640,Z1192,Z1192⟩,⟨(R u112 Z2064 112),Z5336,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3047 u115 115),(R (R Z7015 u37 37) u101 101),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u75 Z548 75),Z4150,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u75 Z1406 75),Z4779,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2269 112),Z5723,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3256,Z7231,Z3256,Z3256⟩⟩,⟨⟨(R Z746 u11 11),Z4306,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1549 96),Z5016,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2431 112),Z6130,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3510,Z7510,Z3510,Z3510⟩⟩,⟨⟨(R u68 Z1034 68),Z4476,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5151,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z6517 u89 89),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z3719,(R (R Z7666 u37 37) u101 101),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4030,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u32 Z1216 32),Z4678,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2121,Z5548,Z2121,Z2121⟩,⟨(R u122 Z3093 122),(R (R Z7087 u37 37) u101 101),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R u68 Z605 68),Z4182,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1446 96),Z4914,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2318,Z5764,Z2318,Z2318⟩,⟨Z3322,Z7277,Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4354,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1581 32),Z5050,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2468 48),(R (R Z6201 u37 37) u101 101),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3557,(R (R Z7539 u37 37) u101 101),Z3557,Z3557⟩⟩,⟨⟨Z1095,Z4512,Z1095,Z1095⟩,⟨Z1832,Z5185,Z1832,Z1832⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6580 u99 99),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3769,(R Z7721 u89 89),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3859,(R (R Z7797 u37 37) u101 101),(R u65 Z70 65)⟩,⟨(R u118 Z1139 118),Z4566,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1972 u101 101),Z5238,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u122 Z2973 122),Z6665,(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨(R u68 Z385 68),Z4074,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1307,Z4726,Z1307,Z1307⟩,⟨(R u122 Z2179 122),Z5632,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3158,(R (R Z7129 u37 37) u101 101),Z3158,Z3158⟩⟩,⟨⟨Z676,Z4228,Z676,Z676⟩,⟨Z1489,Z4935,Z1489,Z1489⟩,⟨(R u48 Z2361 48),Z5832,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3420,(R (R Z7435 u89 89) u99 99),Z3420,Z3420⟩⟩,⟨⟨(R Z934 u114 114),Z4406,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u32 Z1634 32),Z5091,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2519 113),(R Z6408 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3619,(R Z7603 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3880,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨Z1177,Z4606,Z1177,Z1177⟩,⟨(R u48 Z2032 48),Z5280,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3009,(R Z6971 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,⟨Z1371,Z4751,Z1371,Z1371⟩,⟨(R Z2236 u99 99),Z5692,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3233,Z7161,Z3233,Z3233⟩⟩,⟨⟨Z715,Z4276,Z715,Z715⟩,⟨(R u32 Z1521 32),Z4989,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2403 48),Z6053,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3463,(R (R Z7464 u37 37) u101 101),Z3463,Z3463⟩⟩,⟨⟨(R Z1010 u4 4),Z4446,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u96 Z1653 96),Z5131,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z6463 u37 37) u101 101),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3680,(R Z7642 u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z292,Z4002,Z292,Z292⟩,⟨Z1196,Z4648,Z1196,Z1196⟩,⟨(R u112 Z2071 112),Z5381,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3073 u58 58),(R (R Z7045 u37 37) u101 101),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4158,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1418 32),Z4900,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2279 112),Z5731,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3261,(R Z7238 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R u75 Z761 75),Z4322,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1559 96),Z5024,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2435 112),(R (R Z6139 u37 37) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3524,(R Z7515 u89 89),Z3524,Z3524⟩⟩,⟨⟨Z1044,Z4484,Z1044,Z1044⟩,⟨Z1760,Z5159,Z1760,Z1760⟩,⟨Z2795,(R Z6530 u89 89),Z2795,Z2795⟩,⟨Z3733,Z7676,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z334,Z4042,Z334,Z334⟩,⟨(R u96 Z1229 96),Z4690,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2135 u73 73),Z5591,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3108,(R Z7098 u99 99),Z3108,Z3108⟩⟩,⟨⟨Z621,Z4190,Z621,Z621⟩,⟨(R u96 Z1456 96),Z4918,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2334,Z5777,Z2334,Z2334⟩,⟨Z3335,Z7401,Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4370,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1601 96),Z5057,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2473 112),Z6230,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3564,(R (R Z7545 u37 37) u101 101),Z3564,Z3564⟩⟩,⟨⟨Z1107,Z4520,Z1107,Z1107⟩,⟨(R u68 Z1859 68),Z5194,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2865,(R (R Z6604 u37 37) u101 101),Z2865,Z2865⟩,⟨Z3793,(R (R Z7744 u37 37) u101 101),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3863,(R (R Z7804 u37 37) u101 101),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1148,Z4574,Z1148,Z1148⟩,⟨(R Z1999 u37 37),Z5242,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u122 Z2984 122),Z6700,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R u68 Z392 68),Z4084,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R Z1329 u58 58),Z4734,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2189,Z5641,Z2189,Z2189⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z7138 u99 99),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z680,Z4238,Z680,Z680⟩,⟨Z1502,Z4958,Z1502,Z1502⟩,⟨(R u112 Z2375 112),Z5855,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3437,(R Z7443 u89 89),Z3437,Z3437⟩⟩,⟨⟨(R u3 Z944 3),Z4418,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u32 Z1639 32),Z5115,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2645,(R (R Z6420 u37 37) u101 101),Z2645,Z2645⟩,⟨Z3637,(R (R Z7610 u37 37) u101 101),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3884,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1184,Z4620,Z1184,Z1184⟩,⟨(R u48 Z2041 48),Z5298,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z6984 u37 37) u89 89) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z504,Z4126,Z504,Z504⟩,⟨Z1382,Z4769,Z1382,Z1382⟩,⟨(R u48 Z2248 48),Z5702,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3248,Z7200,Z3248,Z3248⟩⟩,⟨⟨Z719,Z4286,Z719,Z719⟩,⟨(R u32 Z1531 32),Z5002,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2407 48),Z6077,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3488,(R Z7492 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z1021 68),Z4458,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u96 Z1657 96),Z5139,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2694 49),Z6472,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3703,Z7651,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4012,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1200,Z4658,Z1200,Z1200⟩,⟨Z2079,Z5396,Z2079,Z2079⟩,⟨(R Z3078 u58 58),(R (R Z7074 u37 37) u101 101),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z4166,(R (R Z587 u4 4) u11 11),(R (R Z587 u4 4) u11 11)⟩,⟨(R u32 Z1425 32),Z4906,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),Z5737,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7250,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z765,Z4332,Z765,Z765⟩,⟨(R u32 Z1573 32),Z5036,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2456 48),Z6156,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3531,(R Z7522 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4492,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1770,Z5167,Z1770,Z1770⟩,⟨(R Z2809 u51 51),Z6556,(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3758,(R (R (R (R Z7697 u37 37) u89 89) u99 99) u101 101),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4050,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1238 96),Z4700,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2151,Z5603,Z2151,Z2151⟩,⟨(R Z3130 u57 57),Z7105,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4198,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1471,Z4922,Z1471,Z1471⟩,⟨(R Z2343 u101 101),Z5788,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3375,Z7409,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4380,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1605 96),Z5061,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2477 112),(R (R Z6318 u37 37) u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3579,(R Z7569 u99 99),Z3579,Z3579⟩⟩,⟨⟨Z1122,Z4530,Z1122,Z1122⟩,⟨(R Z1865 u99 99),Z5202,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u118 Z2870 118),(R (R Z6613 u37 37) u101 101),(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3826,Z7758,Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33116 ok33116)
