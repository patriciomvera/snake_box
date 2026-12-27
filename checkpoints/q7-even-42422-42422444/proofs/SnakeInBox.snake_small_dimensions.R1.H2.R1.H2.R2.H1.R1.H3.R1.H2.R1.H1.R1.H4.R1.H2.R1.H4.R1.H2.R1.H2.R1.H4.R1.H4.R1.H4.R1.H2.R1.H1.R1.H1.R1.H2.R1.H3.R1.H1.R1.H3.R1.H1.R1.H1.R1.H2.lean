import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s39299 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391789) (lf 801725403315453978) (lf 90117)) (node (lf 11142112670088899641358) (lf 8855148809891132719132) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 128107132035271) (lf 9150512914241415659596) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 90169349013516) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 3375457) (lf 891802893421166628) (lf 96217938911367)) (node (lf 12148170917) (lf 7896107270340352737310) (lf 12148170917) (lf 12148170917)) (node (lf 7583965257) (lf 17248239642) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991998988336) (lf 134152364916786) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 120407194837147) (lf 3539327) (lf 9224263847445717893170) (lf 120407194837147)) (node (lf 12685107355) (lf 9298275998224501112872) (lf 12685107355) (lf 12685107355)) (node (lf 16577716439) (lf 945844441963970574) (lf 16577716439) (lf 16577716439)) (node (lf 136905641238713) (lf 7748371178268217606156) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1026915284316102788) (lf 1135020364117164067) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1548473) (lf 8855337975369133785142) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 141298385125414) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 9002758783581515202574) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1613957) (lf 3424567) (lf 8781541976481743814682) (lf 1613957)) (node (lf 8781505959783715618958) (lf 7600896313666168111132) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 181424653697034) (lf 8043744299713359953998) (lf 181424653697034) (lf 181424653697034)) (node (lf 132506789388457) (lf 107761669537806) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7674638256168252850316) (lf 3178861) (lf 9076897052742051069988) (lf 7674638256168252850316)) (node (lf 93696104730989123407855654) (lf 9372026940224896368670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 185823237144659) (lf 15570575464) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407239156768820) (lf 135253218738246) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14832345243) (lf 981870486713819164) (lf 9076743947946906239044) (lf 14832345243)) (node (lf 4094074925) (lf 9150666019036560490540) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 1157522971104264218) (lf 14564384921) (lf 14564384921)) (node (lf 140204578660539) (lf 801717706734059532) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 127005338427527) (lf 1135043453861691427) (lf 127005338427527) (lf 127005338427527)) (node (lf 42336097181701) (lf 9372062982216054931510) (lf 42336097181701) (lf 42336097181701)) (node (lf 17114587355) (lf 1157562555134066738) (lf 17114587355) (lf 17114587355)) (node (lf 3178765) (lf 9002893891570336563214) (lf 3178765) (lf 3178765)))) (node (node (node (lf 24740957921293) (lf 3293509) (lf 1098962979259252762) (lf 24740957921293)) (node (lf 11879686313) (lf 8043744272225569259548) (lf 11879686313) (lf 11879686313)) (node (lf 114362968211596) (lf 9372062998708729348180) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129722466349) (lf 10335649818) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 116560313385092) (lf 3178869) (lf 891803992932794406) (lf 116560313385092)) (node (lf 16577454263) (lf 8043618178033072422952) (lf 16577454263) (lf 16577454263)) (node (lf 12544308438262711230546) (lf 725164211797442572) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9298276040562678857908) (lf 16778215532) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14966579343) (lf 981879282806915107) (lf 9224317901636362715206) (lf 14966579343)) (node (lf 4228341815) (lf 9298059828740921819182) (lf 4228341815) (lf 4228341815)) (node (lf 6107586587) (lf 1157516374705487908) (lf 6107586587) (lf 6107586587)) (node (lf 139105067245757) (lf 1071933684510982156) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 128104447402149) (lf 7896107262643771342864) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 8855419042361449857082) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827033) (lf 1157560357452955718) (lf 1827033) (lf 1827033)) (node (lf 3490073) (lf 9076842997451894620174) (lf 3490073) (lf 3490073)))) (node (node (node (lf 918828892453732493) (lf 3293515) (lf 9002758795676143108132) (lf 918828892453732493)) (node (lf 12483723443) (lf 8043591150937750011934) (lf 12483723443) (lf 12483723443)) (node (lf 131405666967695) (lf 9372081028500401651824) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 97867675353126) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117659959279750) (lf 3219847) (lf 9076870032243798425638) (lf 117659959279750)) (node (lf 12416639129) (lf 8855364989270316662824) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254343) (lf 1157560353560641548) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805189939383) (lf 9002650696090946486284) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88253503491431971867082756) (lf 918844288233209928) (lf 9224480049914646020200) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 9150666020136072118318) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 1157562554194542628) (lf 6241869909) (lf 6241869909)) (node (lf 140204310388927) (lf 7231862345302922264590) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1523886) (lf 8043618169236979400728) (lf 1523886) (lf 1523886)) (node (lf 127007486173319) (lf 9298086864632337252424) (lf 127007486173319) (lf 127007486173319)) (node (lf 1876163) (lf 141303216980076) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 9002749782979330211866) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3440943) (lf 9224173762259030786074) (lf 1106053)) (node (lf 11879702695) (lf 8043537106642709839900) (lf 11879702695) (lf 11879702695)) (node (lf 8560262142083443769540) (lf 8855401037858544992332) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 108861046964236) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927837190414786694) (lf 3490145) (lf 945846088949710884) (lf 927837190414786694)) (node (lf 134702591025317) (lf 9298077834343338311710) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448521) (lf 17248337958) (lf 14027448521) (lf 14027448521)) (node (lf 132507192074417) (lf 115461874925636) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 119857371906203) (lf 918813493921341456) (lf 9003056040948131495986) (lf 119857371906203)) (node (lf 12819325083) (lf 8043618180232095678508) (lf 12819325083) (lf 12819325083)) (node (lf 5973401673) (lf 78072573599758) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302006923448) (lf 7231871351402665394188) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 30239724216359) (lf 1135023662652096547) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515697) (lf 7896134305132256542774) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 1157560355305472038) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 7305712371992677990414) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 8560235090792355086362) (lf 13355835527)) (node (lf 3288719377) (lf 8855274910680699322396) (lf 3288719377) (lf 3288719377)) (node (lf 7315529805) (lf 9371909873022863589454) (lf 7315529805) (lf 7315529805)) (node (lf 136905372803273) (lf 9530343438) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12147990681) (lf 3211631) (lf 801732000385220646) (lf 12147990681)) (node (lf 135802102669491) (lf 7895990182247599030312) (lf 135802102669491) (lf 135802102669491)) (node (lf 981902380739748034) (lf 2105452) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139104933028021) (lf 130855977467986) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1302559) (lf 783713199668355102) (lf 9224416979728653418564) (lf 1302559)) (node (lf 8389107757) (lf 9372080991117006307372) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 1157540563290570778) (lf 16711885001) (lf 16711885001)) (node (lf 138555311210682) (lf 7748515293456293724172) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1035927981128999046) (lf 7379400270195359711248) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1459208065542299652) (lf 9150485882748046737466) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967038111) (lf 141300398391364) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 891790798793261070) (lf 3244303) (lf 3244303)))) (node (node (node (lf 81000834017453136196747268) (lf 3227975) (lf 9076870025646728658970) (lf 81000834017453136196747268)) (node (lf 16174686377) (lf 9371927859933582409756) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 9150666042126304673878) (lf 1695823) (lf 1695823)) (node (lf 1639371844329504812) (lf 137449289236506) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 14429708441) (lf 3252619) (lf 945847188461338662) (lf 14429708441)) (node (lf 3825655861) (lf 9371783751342576058408) (lf 3825655861) (lf 3825655861)) (node (lf 121510330785989) (lf 747674506507853836) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440148023) (lf 137455329034356) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270365) (lf 981880382318559267) (lf 1107994367904022598) (lf 270365)) (node (lf 4228309039) (lf 9298077843139431333934) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439131) (lf 882795695575695396) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609204125884) (lf 6567734522651896659982) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 128105521160357) (lf 9371864802941729341456) (lf 128105521160357) (lf 128105521160357)) (node (lf 47834058006599) (lf 9150666026733141884986) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 1157552661676752978) (lf 1810649) (lf 1810649)) (node (lf 3293467) (lf 9003083042754686468110) (lf 3293467) (lf 3293467)))) (node (node (node (lf 25840603766799) (lf 3490127) (lf 7748434241857140441124) (lf 25840603766799)) (node (lf 64325524299827) (lf 7379535385880762466334) (lf 64325524299827) (lf 64325524299827)) (node (lf 1071978771065200838) (lf 141301337702433) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 140203773452463) (lf 127554489745446) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1515673) (lf 3342715) (lf 7305793456577180106802) (lf 1515673)) (node (lf 16711622837) (lf 8855392010868080934952) (lf 16711622837) (lf 16711622837)) (node (lf 12617996333166656897094) (lf 738678859104550926) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1117028512710705334) (lf 6125012663782550487052) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10773132750418740527108) (lf 963882476215304227) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 9371806279240076607646) (lf 8855256909476329340980) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820749) (lf 882796795087323174) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099197104318) (lf 738668411462385678) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11068316686594672459788) (lf 9372026936926361485336) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8486466154191170060422) (lf 9150548940839411433544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 137449758998636) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 7305658335394219212826) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1089541) (lf 3227955) (lf 882790196608270362) (lf 1089541)) (node (lf 131403519221927) (lf 6715398554930970476572) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044953874766045382) (lf 9298140910026889052236) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 62129453998121) (lf 130851279847436) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175854093) (lf 3195235) (lf 1044925280752042020) (lf 26939175854093)) (node (lf 16443154597) (lf 9150512888952648220702) (lf 16443154597) (lf 16443154597)) (node (lf 14027432081) (lf 13154656324) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 134153572876356) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1286173) (lf 1134986279256350736) (lf 8560181070686570725444) (lf 1286173)) (node (lf 16845856947) (lf 8855355984270085161004) (lf 16845856947) (lf 16845856947)) (node (lf 8120901717) (lf 1157555955648282638) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979451) (lf 747674511205515276) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1324087980348203042) (lf 1080983770423492698) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 2105521) (lf 8855401025763917086774) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 1157533967831318578) (lf 6376054863) (lf 6376054863)) (node (lf 3318163) (lf 8781451897892126474254) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006739467) (lf 3473729) (lf 9076743924857162055706) (lf 1006739467)) (node (lf 7583703085) (lf 7527172387765978988572) (lf 7583703085) (lf 7583703085)) (node (lf 7315628109) (lf 9371927887421373104206) (lf 7315628109) (lf 7315628109)) (node (lf 9150666052579048063176) (lf 137448483930126) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14295670937) (lf 3342703) (lf 7748515307749944885286) (lf 14295670937)) (node (lf 105015642841255) (lf 7379517376979811090472) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 16375881844) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 15570141288) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613844549658) (lf 981871586225446942) (lf 9224444001326417690692) (lf 10551960982613844549658)) (node (lf 12685107357) (lf 7896026214343152943150) (lf 12685107357) (lf 12685107357)) (node (lf 51133398278171) (lf 1157555956453589018) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084829) (lf 7748524300655548481548) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 31338833174565) (lf 8043492064049366286352) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 9150512904345811009594) (lf 125907840344261) (lf 125907840344261)) (node (lf 778329) (lf 1157560357318737988) (lf 778329) (lf 778329)) (node (lf 3408145) (lf 9224263827654508593166) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112710479126669) (lf 3375433) (lf 9224480007033692536858) (lf 112710479126669)) (node (lf 11289668611578937106466) (lf 6862963501421172195358) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 7449731143) (lf 9372062999808240975958) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 108862657576996) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12282224775) (lf 3408249) (lf 9003056034351061729318) (lf 12282224775)) (node (lf 3825639465) (lf 8043681228427855724584) (lf 3825639465) (lf 3825639465)) (node (lf 16443416787) (lf 882794047046451212) (lf 16443416787) (lf 16443416787)) (node (lf 1684412239320891446) (lf 6124958620587021942796) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1319069) (lf 918833285130780707) (lf 9003056058540317540434) (lf 1319069)) (node (lf 8523341871) (lf 8855364992568851546158) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356763) (lf 945846090358997028) (lf 138003676356763) (lf 138003676356763)) (node (lf 69826975227999) (lf 8559982882616152113166) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1044936279962468516) (lf 9372026932528314974224) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 179226167279687) (lf 7600977402648716738632) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777873) (lf 1157560358258262098) (lf 1777873) (lf 1777873)) (node (lf 3473693) (lf 9224470993237368012814) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9961448981879765196810) (lf 3277139) (lf 7305793448880598712356) (lf 9961448981879765196810)) (node (lf 11363716797751741530148) (lf 7896044219945569435678) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8781650092566125265038) (lf 17248124940) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788341934) (lf 135251071254566) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 50029859676187) (lf 3506557) (lf 8781532982476628590642) (lf 50029859676187)) (node (lf 1531963) (lf 9371909852132142661672) (lf 1531963) (lf 1531963)) (node (lf 14564384979) (lf 801729253887852558) (lf 14564384979) (lf 14564384979)) (node (lf 66528440393833) (lf 8559982881516640485388) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99517145063557) (lf 1135019264605519907) (lf 99517145063557) (lf 99517145063557)) (node (lf 1056831) (lf 9371864822732938641460) (lf 1056831) (lf 1056831)) (node (lf 8389369885) (lf 891803994342080550) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 9224110705267177717774) (lf 1056893) (lf 1056893))) (node (node (lf 11879686285) (lf 6641539521041959993372) (lf 11879686285) (lf 11879686285)) (node (lf 48933166964805) (lf 9150566955237920948296) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 1126030759531855982) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 8781397861293667696666) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1155205) (lf 3391797) (lf 9224254827052323602458) (lf 1155205)) (node (lf 12819226767) (lf 6863008536317934354460) (lf 12819226767) (lf 12819226767)) (node (lf 6107537419) (lf 9298276018015710412876) (lf 6107537419) (lf 6107537419)) (node (lf 1621361843598065704) (lf 84671925010446) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 10035389090458612408332) (lf 3342691) (lf 1107975676206350372) (lf 10035389090458612408332)) (node (lf 65424767508519) (lf 8855419026968287068190) (lf 65424767508519) (lf 65424767508519)) (node (lf 8855378520966094717072) (lf 13288874054) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727597867061) (lf 127556637229126) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85837127663781805736280076) (lf 878304192388087836) (lf 9224263857341322543172) (lf 85837127663781805736280076)) (node (lf 4094124085) (lf 7896134299634698403884) (lf 4094124085) (lf 4094124085)) (node (lf 8120901657) (lf 1125988427059118094) (lf 8120901657) (lf 8120901657)) (node (lf 1702429936701104186) (lf 9224119711366920847372) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 127005875314855) (lf 1144034165206794330) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 9150566945342316298294) (lf 1630403) (lf 1630403)) (node (lf 6375989279) (lf 141299190431794) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 7748515294555805351950) (lf 3449251) (lf 3449251)))) (node (node (node (lf 122891) (lf 3178821) (lf 9003056027753991962650) (lf 122891)) (node (lf 11879702701) (lf 8043699236229295472668) (lf 11879702701) (lf 11879702701)) (node (lf 114912724033677) (lf 9372062995410194464846) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 107762474844186) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14295670917) (lf 3457393) (lf 9002893904764476096550) (lf 14295670917)) (node (lf 135801968418983) (lf 9150404808059149271080) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045651) (lf 16778535034) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982748852) (lf 137454523727976) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12819095707) (lf 981877083783626787) (lf 945864780647383110) (lf 12819095707)) (node (lf 16980091061) (lf 9371783754641110941742) (lf 16980091061) (lf 16980091061)) (node (lf 6376087635) (lf 1125984577896005658) (lf 6376087635) (lf 6376087635)) (node (lf 68727329366077) (lf 9002902897670079692812) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 89464347826477860678582308) (lf 9371765723749927010320) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125907571875973) (lf 8043744288718243676218) (lf 125907571875973) (lf 125907571875973)) (node (lf 1056857) (lf 108862456561734) (lf 1056857) (lf 1056857)) (node (lf 3522833) (lf 9002956941965119864846) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112711552966797) (lf 3162443) (lf 7748380198661611896868) (lf 112711552966797)) (node (lf 102816619602099) (lf 7379481342685233922078) (lf 102816619602099) (lf 102816619602099)) (node (lf 7449731087) (lf 9298276025712291807322) (lf 7449731087) (lf 7449731087)) (node (lf 1648386740367253550) (lf 130852890460196) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 100066162573446) (lf 3506553) (lf 1098969576329019430) (lf 100066162573446)) (node (lf 8120639529) (lf 9298077839840896450600) (lf 8120639529) (lf 8120639529)) (node (lf 16443416773) (lf 1157552656979132428) (lf 16443416773) (lf 16443416773)) (node (lf 136905775308983) (lf 7748272099076415275020) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 319523) (lf 981884780365135907) (lf 1108013059601694824) (lf 319523)) (node (lf 12819325087) (lf 8855401021365870575662) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675162) (lf 1157555957124677668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186097745982) (lf 9076491716680959082510) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12483674284) (lf 8043483061248158040088) (lf 12483674284) (lf 12483674284)) (node (lf 113812943986823) (lf 9371864833728054919240) (lf 113812943986823) (lf 113812943986823)) (node (lf 1712289) (lf 1157559260223012968) (lf 1712289) (lf 1712289)) (node (lf 3440927) (lf 7748371185964799000602) (lf 3440927) (lf 3440927)))) (node (node (node (lf 87420906365063) (lf 3359063) (lf 9002893903664964468772) (lf 87420906365063)) (node (lf 134702591025331) (lf 9297996769550045495326) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465225) (lf 17248141326) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 115460666966066) (lf 1974385) (lf 1974385))) (node (node (lf 10404368998033204142090) (lf 3408255) (lf 891810590002561074) (lf 10404368998033204142090)) (node (lf 67624193450011) (lf 9371927866530652176424) (lf 67624193450011) (lf 67624193450011)) (node (lf 14967038163) (lf 882783600947789838) (lf 14967038163) (lf 14967038163)) (node (lf 113643749955258445145505848) (lf 9224065668171392303116) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 125906229502117) (lf 963883583041880142) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564857) (lf 9372026952319524274228) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 1157540564095877158) (lf 14832853149) (lf 14832853149)) (node (lf 2105597) (lf 7748380186566983991310) (lf 2105597) (lf 2105597))) (node (node (lf 103915460010125) (lf 7600770212876601507868) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101532535098593321028) (lf 9372062992111659581512) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638257863) (lf 1126035157578367094) (lf 15638257863) (lf 15638257863)) (node (lf 3457321) (lf 7231925402294775332890) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 8781451904489196240922) (lf 286725)) (node (lf 11142328850567662002214) (lf 9150296715071022415900) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 128107668906183) (lf 9298086866831360507980) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 91268860657676) (lf 16577781959) (lf 16577781959))) (node (node (lf 113811198828687) (lf 3408225) (lf 8781541981979301953572) (lf 113811198828687)) (node (lf 134702322573477) (lf 8043681222930297585694) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436416017) (lf 11007172644) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991730552880) (lf 135251876560946) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 120409073885339) (lf 119859854393379) (lf 945853785531105330) (lf 120409073885339)) (node (lf 16845873339) (lf 9372062974519473537064) (lf 16845873339) (lf 16845873339)) (node (lf 16577650887) (lf 1157540562485264398) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812360920) (lf 738667311950757900) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1026919682362613892) (lf 1135020368882270286) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1548465) (lf 9150485880549023481910) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 1071947978161569825) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 9076545759876487626766) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3473719) (lf 9002902905366661087258) (lf 13221798021)) (node (lf 1450033) (lf 7822257242551085383708) (lf 1450033) (lf 1450033)) (node (lf 181425459003402) (lf 8855401038958056620110) (lf 181425459003402) (lf 181425459003402)) (node (lf 136904835899593) (lf 108861181181966) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 936845490254913678) (lf 3195245) (lf 9224471005331995918372) (lf 936845490254913678)) (node (lf 11437512784544570728498) (lf 9297933724652820332584) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 185823505580115) (lf 17248878696) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675405039931916340) (lf 137452242026566) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 121508719730843) (lf 981891931620196380) (lf 9224317900536851087428) (lf 121508719730843)) (node (lf 4094074909) (lf 9298239971626505338924) (lf 4094074909) (lf 4094074909)) (node (lf 14564368585) (lf 882794047985975322) (lf 14564368585) (lf 14564368585)) (node (lf 139654890217690) (lf 8781451896792614846476) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 819750800968704134) (lf 1144052856904466556) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 46734143692805) (lf 9372080996614564446262) (lf 46734143692805) (lf 46734143692805)) (node (lf 14967070879) (lf 1157533969039278148) (lf 14967070879) (lf 14967070879)) (node (lf 3244301) (lf 9076680867865308987406) (lf 3244301) (lf 3244301)))) (node (node (node (lf 42333143965709) (lf 3342661) (lf 1107970178648211482) (lf 42333143965709)) (node (lf 11879686289) (lf 8855419025868775440412) (lf 11879686289) (lf 11879686289)) (node (lf 120960239378572) (lf 9150566962934502342742) (lf 120960239378572) (lf 120960239378572)) (node (lf 68726792233005) (lf 130852219371546) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 116560313417860) (lf 3277173) (lf 8781541983078813581350) (lf 116560313417860)) (node (lf 16577388711) (lf 8855274917277769089064) (lf 16577388711) (lf 16577388711)) (node (lf 12544308438262711230532) (lf 1157509776025010188) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2023543) (lf 135255903092846) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104910) (lf 1080958476085461027) (lf 9076843028238220197958) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 7600977388355065577518) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694811) (lf 1157522971775352868) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975676) (lf 1107962482066817036) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 128104984289447) (lf 9150485859658302554128) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670170696942895236) (lf 9150566947541339553850) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827025) (lf 1126008769299300422) (lf 1827025) (lf 1827025)) (node (lf 3522841) (lf 1098956382189486094) (lf 3522841) (lf 3522841)))) (node (node (node (lf 918828892453707908) (lf 3342667) (lf 9076545771971115532324) (lf 918828892453707908)) (node (lf 12483739827) (lf 7379517371482252951582) (lf 12483739827) (lf 12483739827)) (node (lf 122609439662223) (lf 9372081032898448162936) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735727) (lf 107763280150566) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1261056277933719577) (lf 3244411) (lf 9224443984833743274022) (lf 1261056277933719577)) (node (lf 16711622839) (lf 9150512894450206359592) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470535) (lf 1157562552583929868) (lf 52232641470535) (lf 52232641470535)) (node (lf 1144050661371723990) (lf 9076437672385918910476) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10773132750418941878306) (lf 981894683016511560) (lf 1108016358136594540) (lf 10773132750418941878306)) (node (lf 12819226783) (lf 9372062977818008420398) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 1157522971909570598) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099734106334) (lf 7305649321597894688782) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1417261) (lf 7527172385566955733016) (lf 1417261) (lf 1417261)) (node (lf 127008023044231) (lf 9371873840927309676616) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892547) (lf 134151224066156) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 9076536759274302636058) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 7305793443383040573466) (lf 1597573)) (node (lf 11879702671) (lf 7379472334386467536924) (lf 11879702671) (lf 11879702671)) (node (lf 972891882211819716) (lf 9298122895628379537484) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1908841) (lf 115458116829196) (lf 1908841) (lf 1908841))) (node (node (lf 927837191354318991) (lf 3514795) (lf 9002956954059747770404) (lf 927837191354318991)) (node (lf 16443187381) (lf 9371864810638310735902) (lf 16443187381) (lf 16443187381)) (node (lf 16174948559) (lf 11946696754) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731804368) (lf 127556503011396) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 981886983952629915) (lf 927820693310300176) (lf 9224416969833048768562) (lf 981886983952629915)) (node (lf 16845889723) (lf 7527172396562072010796) (lf 16845889723) (lf 16845889723)) (node (lf 8120901719) (lf 88520216379406) (lf 8120901719) (lf 8120901719)) (node (lf 9445854496202495295672) (lf 7305658327697637818380) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10846928735012546469922) (lf 981902372551442467) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1515681) (lf 8855364996966898057270) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 1125991177113255974) (lf 6376087631) (lf 6376087631)) (node (lf 3260675) (lf 7748434229762512535566) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1368199) (lf 3375425) (lf 945840591391571994) (lf 1368199)) (node (lf 7583703087) (lf 9150422815860589019164) (lf 7583703087) (lf 7583703087)) (node (lf 6241755205) (lf 8855419053356566134862) (lf 6241755205) (lf 6241755205)) (node (lf 136905372803241) (lf 130851414065166) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14295474329) (lf 3244399) (lf 8781451911086266007590) (lf 14295474329)) (node (lf 12416639143) (lf 8855220874082240544808) (lf 12416639143) (lf 12416639143)) (node (lf 117661972979906) (lf 15973228654) (lf 117661972979906) (lf 117661972979906)) (node (lf 136905641205973) (lf 134154512400466) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 34636696870927) (lf 878304192522305566) (lf 1098986069003436100) (lf 34636696870927)) (node (lf 8389107741) (lf 7600869301964008489006) (lf 8389107741) (lf 8389107741)) (node (lf 14564270233) (lf 1157552657918656538) (lf 14564270233) (lf 14564270233)) (node (lf 139654822838458) (lf 9002893890470824935436) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1035927981531652230) (lf 8043483056850111528976) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1459212463588810756) (lf 8043699252721969889338) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587343) (lf 1157555959272161348) (lf 17114587343) (lf 17114587343)) (node (lf 3293455) (lf 8781541969884674048014) (lf 3293455) (lf 3293455)))) (node (node (node (lf 86321394720901) (lf 3260743) (lf 9224443978236673507354) (lf 86321394720901)) (node (lf 16174686353) (lf 9372026939125384740892) (lf 16174686353) (lf 16174686353)) (node (lf 5436465223) (lf 9298239994716249522262) (lf 5436465223) (lf 5436465223)) (node (lf 1639378441399271468) (lf 91270471270436) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 12282175623) (lf 3277175) (lf 8781596026274342125606) (lf 12282175623)) (node (lf 3825655849) (lf 7527172394363048755240) (lf 3825655849) (lf 3825655849)) (node (lf 14832804051) (lf 747674512614801420) (lf 14832804051) (lf 14832804051)) (node (lf 69826975031351) (lf 137455463252086) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 270361) (lf 1080959575597105187) (lf 9076870049835984470086) (lf 270361)) (node (lf 4228309023) (lf 9371864819434403758126) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139035) (lf 1157532867380150308) (lf 138003542139035) (lf 138003542139035)) (node (lf 2089087) (lf 7231817309306648477710) (lf 2089087) (lf 2089087))) (node (node (lf 828759099802173604) (lf 9150512881256066826256) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1468220762757857351) (lf 9298239979323086733370) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810641) (lf 141301337915474) (lf 1810641) (lf 1810641)) (node (lf 3326235) (lf 9076870019049658892302) (lf 3326235) (lf 3326235)))) (node (node (node (lf 43432789811215) (lf 3162451) (lf 801730900873592868) (lf 43432789811215)) (node (lf 64324987412517) (lf 7527109338470707314718) (lf 64324987412517) (lf 64324987412517)) (node (lf 999913480378695822) (lf 141302814277665) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 131407143362735) (lf 11140956198) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1777817) (lf 3391869) (lf 7748515314347014651954) (lf 1777817)) (node (lf 12416524441) (lf 8043744278822639026216) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822162) (lf 747686058359308302) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9372063017957162926262) (lf 6567734521552385032204) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99517413531813) (lf 981896874993221667) (lf 99517413531813) (lf 99517413531813)) (node (lf 516157) (lf 9371765743541136310324) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 1157532867514368038) (lf 8389369941) (lf 8389369941)) (node (lf 9445881518900173848766) (lf 8781388847497343172622) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11068532865974057410596) (lf 6198817663272125448220) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8486466157489704943750) (lf 9298122893429356281928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241445) (lf 141304022384748) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 7748380193164053757978) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 2483134469) (lf 3277107) (lf 8781532969282489057306) (lf 2483134469)) (node (lf 12819226791) (lf 6862972507520915324956) (lf 12819226791) (lf 12819226791)) (node (lf 1044953874766045380) (lf 9150666036628746534988) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66527500509225) (lf 134149814779916) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898509) (lf 3228003) (lf 9076843009546522525732) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 9371873817837565493278) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 13154394180) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011328954544) (lf 135253084520516) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 33537051025421) (lf 1143993478645309456) (lf 891820485607211076) (lf 33537051025421)) (node (lf 138001260109979) (lf 9150503889449974857772) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973385241) (lf 1098966829294845966) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 8781397853597086302220) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 100617059377319) (lf 1117012562409111587) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 9150548930943806783542) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 1157540564901183538) (lf 8523604055) (lf 8523604055)) (node (lf 3326211) (lf 9002812826777043746830) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1812045835) (lf 3506497) (lf 9224317877447106904090) (lf 1812045835)) (node (lf 3288670225) (lf 7896107269240841109532) (lf 3288670225) (lf 3288670225)) (node (lf 7315496973) (lf 9150666037728258162766) (lf 7315496973) (lf 7315496973)) (node (lf 9150666052579048063144) (lf 90170288537626) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12147990661) (lf 3375473) (lf 8560172046994641551398) (lf 12147990661)) (node (lf 12819292339) (lf 7896026211044618059816) (lf 12819292339) (lf 12819292339)) (node (lf 48933972369477) (lf 17248977012) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664461493) (lf 130857453863016) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86441664369572614550798350) (lf 981891931754414110) (lf 9076897070334237114436) (lf 86441664369572614550798350)) (node (lf 16980091067) (lf 9150404811357684154414) (lf 16980091067) (lf 16980091067)) (node (lf 8255152219) (lf 1157559254988521498) (lf 8255152219) (lf 8255152219)) (node (lf 68727732084797) (lf 8560181039900245147660) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 57727112241189) (lf 7379472327789397770256) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713432342661) (lf 9298086856935755857978) (lf 112713432342661) (lf 112713432342661)) (node (lf 778321) (lf 1157562556342026308) (lf 778321) (lf 778321)) (node (lf 3440913) (lf 8560235084195285319694) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112711552868493) (lf 3424585) (lf 6567788577942053109796) (lf 112711552868493)) (node (lf 1378131176279400482) (lf 7527046288075924013086) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5302181903) (lf 9150666044325327929434) (lf 5302181903) (lf 5302181903)) (node (lf 62129856700463) (lf 115459727441956) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14429708423) (lf 3424633) (lf 9076843010646034153510) (lf 14429708423)) (node (lf 3825639449) (lf 9150485872852442087464) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 1157532865769537548) (lf 14564368581) (lf 14564368581)) (node (lf 1684415537855774774) (lf 6567680478356856487948) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1319065) (lf 981883680853491747) (lf 9076843034835289964626) (lf 1319065)) (node (lf 8523341855) (lf 9150512897748741242926) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855771) (lf 1157540563961659428) (lf 138003407855771) (lf 138003407855771)) (node (lf 69826975227967) (lf 693632415188598798) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1044936280432255142) (lf 9372080975723843518480) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 179226167328839) (lf 8855355999663247949896) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105561) (lf 1157562557281550418) (lf 2105561) (lf 2105561)) (node (lf 3490077) (lf 6125057707475405668378) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9961593097067841052682) (lf 3293523) (lf 7748515306650433257508) (lf 9961593097067841052682)) (node (lf 11363716799950966136868) (lf 8043618172535514284062) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1071978770998018190) (lf 9529729038) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1080995317645164718) (lf 137450094542886) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 32437539397643) (lf 3539325) (lf 9224254840246463135794) (lf 32437539397643)) (node (lf 33539064487963) (lf 8855419032465845207080) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384967) (lf 1157522970298957838) (lf 14564384967) (lf 14564384967)) (node (lf 66528440393817) (lf 693631315676971020) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 125906229469349) (lf 1144026463994478627) (lf 125906229469349) (lf 125906229469349)) (node (lf 466993) (lf 8855364995867386429492) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 1157533967026012198) (lf 14832853205) (lf 14832853205)) (node (lf 1056889) (lf 6567788565847425204238) (lf 1056889) (lf 1056889))) (node (node (lf 12684992677) (lf 6715326497336932417564) (lf 12684992677) (lf 12684992677)) (node (lf 57729259987013) (lf 9298239987019668127816) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099005867796758692) (lf 1157562559160598638) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3326247) (lf 9002758790178584969242) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 11074117765) (lf 3424565) (lf 7748524308352129875994) (lf 11074117765)) (node (lf 16040583343) (lf 8043600157037493141532) (lf 16040583343) (lf 16040583343)) (node (lf 6107553803) (lf 9372062994310682837068) (lf 6107553803) (lf 6107553803)) (node (lf 132506789404873) (lf 90169483231246) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 97316511015053) (lf 3178857) (lf 1125990074984267812) (lf 97316511015053)) (node (lf 34638307680295) (lf 9150566932148176764958) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 13288611910) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 13288439878) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164998020239958028) (lf 900827138327379996) (lf 8560235113882099269700) (lf 10478164998020239958028)) (node (lf 4094124077) (lf 8043708252224643252268) (lf 4094124077) (lf 4094124077)) (node (lf 14564384981) (lf 1157562552718147598) (lf 14564384981) (lf 14564384981)) (node (lf 1702428837122097210) (lf 7231925394598193938444) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 127004935774343) (lf 1135039055815114787) (lf 127004935774343) (lf 127004935774343)) (node (lf 1728707) (lf 9298140897932261146678) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 1157555958064201778) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 8560172033800502018062) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 3195205) (lf 9076843004048964386842) (lf 221195)) (node (lf 11879702697) (lf 9371864809538799108124) (lf 11879702697) (lf 11879702697)) (node (lf 121509793800333) (lf 9372081009808703979598) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052578913616040) (lf 108861986488346) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 98966516727940) (lf 3482023) (lf 9076680881059448520742) (lf 98966516727940)) (node (lf 16577388723) (lf 9371765736944066543656) (lf 16577388723) (lf 16577388723)) (node (lf 64327135158341) (lf 17249026170) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982617780) (lf 15972810860) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14966579355) (lf 1116985074618007587) (lf 8781596043866528170054) (lf 14966579355)) (node (lf 12684992669) (lf 7600959373956556062766) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905947) (lf 1157562553523453978) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792889672658288700) (lf 9076689873965052117004) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10920940896786848227364) (lf 8043618164838932889616) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 125907840311429) (lf 9150548933142830039098) (lf 125907840311429) (lf 125907840311429)) (node (lf 729121) (lf 141300532609094) (lf 729121) (lf 729121)) (node (lf 3408153) (lf 9076743918260092289038) (lf 3408153) (lf 3408153)))) (node (node (node (lf 774704907479523460) (lf 3195211) (lf 8560036937906308562980) (lf 774704907479523460)) (node (lf 102266796671155) (lf 7600842271570151194654) (lf 102266796671155) (lf 102266796671155)) (node (lf 61028197523471) (lf 9372063002007264231514) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648379043718479918) (lf 134151425392676) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 117658348617862) (lf 3539321) (lf 1107976775717978150) (lf 117658348617862)) (node (lf 8120639513) (lf 9371864816135868874792) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 141296640294924) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310323415) (lf 8559928838321111941132) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 417827) (lf 1144021519950659638) (lf 9003083092232709718120) (lf 417827)) (node (lf 17114325179) (lf 9150548926545760272430) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967399051418) (lf 1157559255659610148) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 115457138711701987074490430) (lf 9224065669270903930894) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12483674284) (lf 6862900447727854010392) (lf 12483674284) (lf 12483674284)) (node (lf 127008023060679) (lf 7896134315027861192776) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445732885817342951584) (lf 1157560359734657128) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490079) (lf 8560027925209495666714) (lf 3490079) (lf 3490079)))) (node (node (node (lf 96216999387271) (lf 3424599) (lf 9076680879959936892964) (lf 96216999387271)) (node (lf 103915996995749) (lf 9371783745845017919518) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965263) (lf 10335035418) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 127555295051826) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10404369013426366930954) (lf 3441023) (lf 8781541989675883348018) (lf 10404369013426366930954)) (node (lf 67623924949019) (lf 9150666016837537234984) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804116164807) (lf 1157532865903755278) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955257345633878072) (lf 6125057699778824273932) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 125906229436549) (lf 981897974504865827) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564849) (lf 8043618185729653817398) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 1157552658723962918) (lf 14832804045) (lf 14832804045)) (node (lf 2105593) (lf 8560036925811680657422) (lf 2105593) (lf 2105593))) (node (node (lf 846773498580074636) (lf 7822131141761518780444) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912455614661) (lf 9372081006510169096264) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1157562559697469558) (lf 15638257831) (lf 15638257831)) (node (lf 3506473) (lf 7305712378589747757082) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 286731) (lf 3359023) (lf 9002812833374113513498) (lf 286731)) (node (lf 11142328842871013425166) (lf 9297870667660967264284) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 128107132035269) (lf 8855392030659290234956) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 97865930522636) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206245908614) (lf 3440993) (lf 9076689887159191650340) (lf 783713206245908614)) (node (lf 16443154611) (lf 9150485867354883948574) (lf 16443154611) (lf 16443154611)) (node (lf 7583965201) (lf 17248321572) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279994892218925104) (lf 137450899849266) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 120409073901723) (lf 711647908310794256) (lf 8781596032871411892274) (lf 120409073901723)) (node (lf 138001394393243) (lf 9372080988917983051816) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076798002144061571270) (lf 1044923633766301710) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360888) (lf 9076536751577721241612) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1026919682631049348) (lf 1144027563506122787) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1548449) (lf 9371846809433940754486) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 1157555957258895398) (lf 16980353181) (lf 16980353181)) (node (lf 3219847) (lf 9224119712466432475150) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1171591) (lf 3522871) (lf 9076689881661633511450) (lf 1171591)) (node (lf 3288719405) (lf 7896044218846057807900) (lf 3288719405) (lf 3288719405)) (node (lf 181425459019786) (lf 9150548944137946316878) (lf 181425459019786) (lf 181425459019786)) (node (lf 136904835899561) (lf 115458251046926) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 936845490254913676) (lf 3244397) (lf 9224480012531250675748) (lf 936845490254913676)) (node (lf 101717107957927) (lf 7379481348182792060968) (lf 101717107957927) (lf 101717107957927)) (node (lf 185823505596499) (lf 1319020) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407238955171892) (lf 127557442535506) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12684861581) (lf 1134992876326117404) (lf 9003056050843736145988) (lf 12684861581)) (node (lf 8389107765) (lf 9372026947921477763116) (lf 8389107765) (lf 8389107765)) (node (lf 16711885013) (lf 1157532866709061658) (lf 16711885013) (lf 16711885013)) (node (lf 139654890217658) (lf 9224173754562449391628) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1035927981531660455) (lf 5829873768000938803216) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 46734412128261) (lf 8043681238323460374586) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967038159) (lf 1157540566109143108) (lf 14967038159) (lf 14967038159)) (node (lf 3326221) (lf 9224254820455253835790) (lf 3326221) (lf 3326221)))) (node (node (node (lf 42334217707533) (lf 3162439) (lf 1125984577426128922) (lf 42334217707533)) (node (lf 16174686381) (lf 9150566931048665137180) (lf 16174686381) (lf 16174686381)) (node (lf 120960037978252) (lf 9298140915524447191126) (lf 120960037978252) (lf 120960037978252)) (node (lf 1639378441600868428) (lf 134150754304026) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 10671562887) (lf 3309941) (lf 9224263840848648126502) (lf 10671562887)) (node (lf 9076653869361651925158) (lf 9150422822457658785832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530437) (lf 738678858970333196) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511255) (lf 137454926381166) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1318945) (lf 1135001672419213347) (lf 1071965570348187718) (lf 1318945)) (node (lf 4228341791) (lf 8855355985369596788782) (lf 4228341791) (lf 4228341791)) (node (lf 8255135771) (lf 882795691481792545) (lf 8255135771) (lf 8255135771)) (node (lf 9445872513900345000124) (lf 6051225688587089690638) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128105521160359) (lf 8043699229632225706000) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 9298140900131284402234) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2105567) (lf 1157562556476244038) (lf 2105567) (lf 2105567)) (node (lf 3244315) (lf 1107963581578444814) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7527046286980976582788) (lf 3391821) (lf 9224119724561060380708) (lf 7527046286980976582788)) (node (lf 1482805) (lf 8043600158137004769310) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 141296773898254) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191861423) (lf 108862791794726) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1261056277933719577) (lf 3277179) (lf 9076897053841562697766) (lf 1261056277933719577)) (node (lf 12416622761) (lf 9298086847040151207976) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003847) (lf 725164211931660302) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371723958) (lf 9224011624975863758860) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10773096719422698307588) (lf 927853678659469347) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 17114325167) (lf 9372080992216517935150) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 882796790993436705) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099734106302) (lf 7748371179367729233934) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 59927477723173) (lf 9371846792941266337816) (lf 59927477723173) (lf 59927477723173)) (node (lf 7896134315035445444742) (lf 8043744296414825070664) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15436906690) (lf 141303619682412) (lf 15436906690) (lf 15436906690)) (node (lf 3309861) (lf 9224110711864247484442) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3506479) (lf 7748515301152875118618) (lf 1597575)) (node (lf 16040468655) (lf 7527046286976412385308) (lf 16040468655) (lf 16040468655)) (node (lf 1044949476249747652) (lf 9371909871923351961676) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66528037642313) (lf 127552744914956) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927837191354310790) (lf 3539297) (lf 9076743930354720194596) (lf 927837191354310790)) (node (lf 12685058213) (lf 8043708244528061857822) (lf 12685058213) (lf 12685058213)) (node (lf 14027448465) (lf 17248436274) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731804336) (lf 13154222148) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 119859250954395) (lf 981863889644052496) (lf 1071954575231909938) (lf 119859250954395)) (node (lf 138001528610971) (lf 7600977387255553949740) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401625) (lf 141296774512654) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 7748380185467472363532) (lf 2056315) (lf 2056315))) (node (node (lf 1324083581899038754) (lf 981902379597906006) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 2105529) (lf 9150512902146787754038) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 1157562554328760358) (lf 8523604059) (lf 8523604059)) (node (lf 3285391) (lf 8560090969007209201678) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1630343) (lf 3408193) (lf 8781596019677272358938) (lf 1630343)) (node (lf 3288703017) (lf 9297996768450533867548) (lf 3288703017) (lf 3288703017)) (node (lf 7315497029) (lf 9150566958536455831630) (lf 7315497029) (lf 7315497029)) (node (lf 132506789159081) (lf 134149948997646) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12147957893) (lf 3285391) (lf 9224173768856100552742) (lf 12147957893)) (node (lf 135802102669479) (lf 9150368779262130241576) (lf 135802102669479) (lf 135802102669479)) (node (lf 119860996235458) (lf 17248927854) (lf 119860996235458) (lf 119860996235458)) (node (lf 136905641205941) (lf 135254024044626) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 52228882915343) (lf 900827138461597726) (lf 9003083072441500418116) (lf 52228882915343)) (node (lf 12685107381) (lf 7379517380278345973806) (lf 12685107381) (lf 12685107381)) (node (lf 16711884953) (lf 88521021685786) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 9076680866765797359628) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 6862900443329807499280) (lf 1384489) (lf 1384489)) (node (lf 1459212463857246212) (lf 7896134307331279798330) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14966972575) (lf 1157559257807093828) (lf 14966972575) (lf 14966972575)) (node (lf 3326223) (lf 9002902898769591320590) (lf 3326223) (lf 3326223)))) (node (node (node (lf 95117487743109) (lf 3293511) (lf 9076897047244492931098) (lf 95117487743109)) (node (lf 1466419) (lf 6862945487022662680606) (lf 1466419) (lf 1466419)) (node (lf 7449747535) (lf 9372026971011221946454) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 97867541135396) (lf 1957999) (lf 1957999))) (node (node (lf 14429659271) (lf 3309943) (lf 9224317884044176670758) (lf 14429659271)) (node (lf 3825655833) (lf 7600959370658021179432) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 1157516373094875148) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684415537923154006) (lf 5682236762817187397644) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 270353) (lf 1135002771930857507) (lf 9076897071433748742214) (lf 270353)) (node (lf 8523341879) (lf 7896134300734210031662) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356819) (lf 1157533966891794468) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243729007) (lf 7305604285601620901902) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8560118009301034123428) (lf 9371873810140984098832) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1468220762757857351) (lf 9298276008120105762874) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105565) (lf 1157555960211685458) (lf 2105565) (lf 2105565)) (node (lf 3391773) (lf 9224443971639603740686) (lf 3391773) (lf 3391773)))) (node (node (node (lf 43433863553039) (lf 3195219) (lf 9076599815166644076580) (lf 43433863553039)) (node (lf 11363464596172608782372) (lf 7600896314765679738910) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1071971074416623758) (lf 141303619682337) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140203773255855) (lf 130853024677926) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1269787) (lf 3416479) (lf 8560172053591711318066) (lf 1269787)) (node (lf 16711622825) (lf 8855401018067335692328) (lf 16711622825) (lf 16711622825)) (node (lf 12618104422856315822150) (lf 747675612126429198) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1144050110474928310) (lf 7231817308207136849932) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 95119098552453) (lf 1080976068271767587) (lf 95119098552453) (lf 95119098552453)) (node (lf 516153) (lf 8043618184630142189620) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 891803990382395425) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 9002749776382260445198) (lf 2105473) (lf 2105473))) (node (node (lf 11068532865974057410572) (lf 6346391615862070296604) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1646665) (lf 9371909869724328706120) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1157559260625666158) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 8560036932408750424090) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 4630618117) (lf 3309875) (lf 9002893898167406329882) (lf 4630618117)) (node (lf 11745419407) (lf 8043564128240474112028) (lf 11745419407) (lf 11745419407)) (node (lf 6107553869) (lf 9298239989218691383372) (lf 6107553869) (lf 6107553869)) (node (lf 1621361844068098120) (lf 135249326424076) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907429036952849072140) (lf 3260771) (lf 1071946878650515492) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 8043735266125826129950) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 17248583748) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 137452107808836) (lf 2007157) (lf 2007157))) (node (node (lf 10478020867438799962124) (lf 981868287690563608) (lf 8781541999571487998020) (lf 10478020867438799962124)) (node (lf 16845856923) (lf 9298077842039919706156) (lf 16845856923) (lf 16845856923)) (node (lf 8120901705) (lf 1107974028549603342) (lf 8120901705) (lf 8120901705)) (node (lf 69827243499579) (lf 9002758782482003574796) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 96218610196615) (lf 1135026961187029027) (lf 96218610196615) (lf 96218610196615)) (node (lf 9445588753034933305504) (lf 9298122883533751631926) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 1044932980890206258) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 9076599803072016171022) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106507) (lf 3522881) (lf 1044919783193903130) (lf 106507)) (node (lf 7583703081) (lf 8043681221830785957916) (lf 7583703081) (lf 7583703081)) (node (lf 59928551661581) (lf 9298239990318203011150) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855486620552901755048) (lf 91269800181786) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14295474309) (lf 3408241) (lf 882796793678037030) (lf 14295474309)) (node (lf 135802505322675) (lf 8043600163634562908200) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327403610195) (lf 16510099574) (lf 64327403610195) (lf 64327403610195)) (node (lf 134705544077493) (lf 134155988795496) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960982613844549646) (lf 1080950779503992862) (lf 9224471022924181962820) (lf 10551960982613844549646)) (node (lf 12685058221) (lf 8043618181331607306286) (lf 12685058221) (lf 12685058221)) (node (lf 6241869851) (lf 1157560354500165658) (lf 6241869851) (lf 6241869851)) (node (lf 68727732019293) (lf 891789699281633292) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 57727649128487) (lf 7379481334988652527632) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377215173) (lf 9371873833230728282170) (lf 125908377215173) (lf 125908377215173)) (node (lf 761945) (lf 1157540566243360838) (lf 761945) (lf 761945)) (node (lf 3457297) (lf 945833994321805326) (lf 3457297) (lf 3457297)))) (node (node (node (lf 95118293049477) (lf 3457353) (lf 7231871364596804927524) (lf 95118293049477)) (node (lf 1378133375302656034) (lf 8043555122140730982430) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7449862223) (lf 9298239996915272777818) (lf 7449862223) (lf 7449862223)) (node (lf 69826438094895) (lf 127554355527716) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14429905055) (lf 3449251) (lf 9224416963235979001894) (lf 14429905055)) (node (lf 8120639541) (lf 9371846801737359360040) (lf 8120639541) (lf 8120639541)) (node (lf 16443449557) (lf 945832893064945676) (lf 16443449557) (lf 16443449557)) (node (lf 140204444672215) (lf 7231763265011608305676) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1319057) (lf 1135006070465789987) (lf 9076897078030818508882) (lf 1319057)) (node (lf 12819325111) (lf 9298086850338686091310) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967399051474) (lf 1157552658589745188) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 115457138711704186634747966) (lf 8781343811501069385742) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1044936280432255140) (lf 5829873772398985314328) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 118211393167559) (lf 9150503904843137646664) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 141302814310504) (lf 1777825) (lf 1777825)) (node (lf 3359007) (lf 7231862351899992031258) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9961593105863934074890) (lf 3342675) (lf 8560172045895129923620) (lf 9961593105863934074890)) (node (lf 101716973740197) (lf 8855274911780210950174) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 10805690382) (lf 1712209) (lf 1712209)) (node (lf 1144046262788145326) (lf 107764085456946) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 50031738724379) (lf 3359103) (lf 7748524321546269409330) (lf 50031738724379)) (node (lf 67624059232307) (lf 9150566937645734903848) (lf 67624059232307) (lf 67624059232307)) (node (lf 16577667287) (lf 882783596853862414) (lf 16577667287) (lf 16577667287)) (node (lf 66528440393785) (lf 8781343810401557757964) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 125905424130181) (lf 1144026468625399884) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788214909369626001440) (lf 9150566944242804670516) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 945847186716147745) (lf 14832853197) (lf 14832853197)) (node (lf 1056881) (lf 7231871352502177021966) (lf 1056881) (lf 1056881))) (node (node (lf 11611185293) (lf 6862900449926877265948) (lf 11611185293) (lf 11611185293)) (node (lf 99135754527527676485877828) (lf 9372026963314640552008) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1157560360539963508) (lf 16040927463) (lf 16040927463)) (node (lf 3375401) (lf 9076545766473557393434) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 13221601413) (lf 3359031) (lf 8560181047596826542106) (lf 13221601413)) (node (lf 16040452239) (lf 9371765730346996776988) (lf 16040452239) (lf 16040452239)) (node (lf 181425459019852) (lf 9372081008709192351820) (lf 181425459019852) (lf 181425459019852)) (node (lf 128108608430249) (lf 91268994875406) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114910844559501) (lf 3211625) (lf 9076870031144286797860) (lf 114910844559501)) (node (lf 65424633258023) (lf 9298140884738121613342) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033618231379) (lf 17248600134) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 130855172161606) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537361549) (lf 918820090991108124) (lf 945863681135755332) (lf 10537361549)) (node (lf 4094124061) (lf 9371873825534146887724) (lf 4094124061) (lf 4094124061)) (node (lf 14564384969) (lf 1157515274522755098) (lf 14564384969) (lf 14564384969)) (node (lf 1702429936633724986) (lf 7305712370893166362636) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 100617059360903) (lf 1144046255204073507) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 1157559256599134258) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 882783599538503694) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155085) (lf 3227973) (lf 9224416956638909235226) (lf 1155085)) (node (lf 11879702673) (lf 8043708243428550230044) (lf 11879702673) (lf 11879702673)) (node (lf 120960239378628) (lf 9150566961834990714964) (lf 120960239378628) (lf 120960239378628)) (node (lf 68727060930637) (lf 115459056353306) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 116558702772356) (lf 3506545) (lf 9224254833649393369126) (lf 116558702772356)) (node (lf 12819292327) (lf 7379535391378320605224) (lf 12819292327) (lf 12819292327)) (node (lf 64327403610181) (lf 725157614727577612) (lf 64327403610181) (lf 64327403610181)) (node (lf 1117027413064843444) (lf 16375513196) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 122606218076303) (lf 918828887084204067) (lf 9002956972751445442630) (lf 122606218076303)) (node (lf 16980091053) (lf 8855337970971087274030) (lf 16980091053) (lf 16980091053)) (node (lf 67626341195803) (lf 747687700647411745) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672121417788) (lf 945832894810177548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 97318121824421) (lf 7527172381168909221904) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 9298122885732774887482) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106390194915959185433296928) (lf 1157555959406379078) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424537) (lf 1044913186124136462) (lf 3424537) (lf 3424537)))) (node (node (node (lf 918820095555379332) (lf 3244363) (lf 747687705345048612) (lf 918820095555379332)) (node (lf 102266796671155) (lf 8043564129339985739806) (lf 102266796671155) (lf 102266796671155)) (node (lf 100949364644900102929432590) (lf 9298276037806919712880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740299874350) (lf 135250937036836) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 117659959279768) (lf 3162491) (lf 1125991174495895590) (lf 117659959279768)) (node (lf 12416639157) (lf 7896134297435675148328) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 1157555955514064908) (lf 1761367) (lf 1761367)) (node (lf 140204310323383) (lf 639588120148426764) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1351717) (lf 981886979388424227) (lf 9076870068527682142312) (lf 1351717)) (node (lf 12819292335) (lf 9371909855430677545006) (lf 12819292335) (lf 12819292335)) (node (lf 1126020867820241050) (lf 1157560355171254308) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 140204578889967) (lf 6125057700878335901710) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1425580) (lf 8043492068447412797464) (lf 1425580) (lf 1425580)) (node (lf 127007083520135) (lf 8855365006862502707272) (lf 127007083520135) (lf 127007083520135)) (node (lf 2900002) (lf 1126027460996972648) (lf 2900002) (lf 2900002)) (node (lf 3522847) (lf 738675008532152346) (lf 3522847) (lf 3522847)))) (node (node (node (lf 113809185431687) (lf 3539287) (lf 9224254832549881741348) (lf 113809185431687)) (node (lf 12685058227) (lf 7527172388865490616350) (lf 12685058227) (lf 12685058227)) (node (lf 5436465169) (lf 10805788698) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946257) (lf 11946262578) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10404369013426501148682) (lf 3473791) (lf 9002902918560800620594) (lf 10404369013426501148682)) (node (lf 11584834534455804051482) (lf 9298239969427482083368) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14430134471) (lf 891801246435426318) (lf 14430134471) (lf 14430134471)) (node (lf 136905775554793) (lf 7231862344203410636812) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 810742502202318980) (lf 981897981551394894) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1564833) (lf 9297996782744185028662) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 91266713174049) (lf 16980353237) (lf 16980353237)) (node (lf 2105585) (lf 747675610717143054) (lf 2105585) (lf 2105585))) (node (node (lf 1433647) (lf 7895918118056491204636) (lf 1433647) (lf 1433647)) (node (lf 119310502125765) (lf 7822347340931912024140) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 78074720927756) (lf 16577847527) (lf 16577847527)) (node (lf 3522857) (lf 7748434236359582302234) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 141839281766404) (lf 3408175) (lf 9076599809669085937690) (lf 141839281766404)) (node (lf 11142328850567662002190) (lf 9371657643955939688476) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 128107668906181) (lf 9371900864724097204300) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 107761535320076) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394321764486) (lf 3473761) (lf 9224263839749136498724) (lf 927828394321764486)) (node (lf 12416622757) (lf 8043699237328807100446) (lf 12416622757) (lf 12416622757)) (node (lf 14027448525) (lf 11141390374) (lf 14027448525) (lf 14027448525)) (node (lf 132507192074449) (lf 108864805060676) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 102265185861787) (lf 783705503086960656) (lf 1044932977333436466) (lf 102265185861787)) (node (lf 12819325107) (lf 9371765739143089799212) (lf 12819325107) (lf 12819325107)) (node (lf 5973401685) (lf 1157552657113350158) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812229816) (lf 9224110704167666089996) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1368103) (lf 1144027568137027662) (lf 1368103) (lf 1368103)) (node (lf 2105533) (lf 9371864823832450269238) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 1157559255793827878) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 7231925395697705566222) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 9224263834251578359834) (lf 11208351879)) (node (lf 3288719401) (lf 8043618171436002656284) (lf 3288719401) (lf 3288719401)) (node (lf 1679437) (lf 9298122896727891165262) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 127552879132686) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10537345157) (lf 3342701) (lf 7231925408891845099558) (lf 10537345157)) (node (lf 12416639155) (lf 7600842277067709333544) (lf 12416639155) (lf 12416639155)) (node (lf 120410953392339) (lf 1056876) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 14093746258) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8117414157133615939724) (lf 774706000279396382) (lf 9076843027138708570180) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 9298276000423524368428) (lf 4094009373) (lf 4094009373)) (node (lf 14564368537) (lf 1157533966220705818) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663316666) (lf 7305793435686459179020) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1035923583082487942) (lf 6862891436130552741904) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1459212463857270853) (lf 8855337977568157040698) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587351) (lf 1157552660737228868) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 7748524301755060109326) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42334217805837) (lf 3211591) (lf 9003083049351756234778) (lf 42334217805837)) (node (lf 11879653521) (lf 9298140883638609985564) (lf 11879653521) (lf 11879653521)) (node (lf 990906280989720716) (lf 9371927891819419615318) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1639378441600868396) (lf 135250265948186) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 12282224793) (lf 3211639) (lf 8560235097389424853030) (lf 12282224793)) (node (lf 1515577) (lf 9297996775047603634216) (lf 1515577) (lf 1515577)) (node (lf 14564368595) (lf 1157515273583230988) (lf 14564368595) (lf 14564368595)) (node (lf 69827109511223) (lf 135256305746036) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270367) (lf 927837185984806947) (lf 1098987168515063878) (lf 270367)) (node (lf 8523341883) (lf 9150503890549486485550) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139091) (lf 882795697723179044) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606779068) (lf 6125012664882062114830) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 128104984289445) (lf 9298077826646756917264) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 9371927876426256826426) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 1044950569250865185) (lf 1826977) (lf 1826977)) (node (lf 3277083) (lf 1125977980356362254) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1171471) (lf 3457357) (lf 7231925407792333471780) (lf 1171471)) (node (lf 64325255864371) (lf 9371765731446508404766) (lf 64325255864371) (lf 64325255864371)) (node (lf 131406606491791) (lf 88520216551438) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773452495) (lf 115459861659686) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1261056277933719577) (lf 3309947) (lf 9224471006431507546150) (lf 1261056277933719577)) (node (lf 12416622745) (lf 9371873823335123632168) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907527) (lf 1157509776159227918) (lf 65427317907527) (lf 65427317907527)) (node (lf 1144050661371592886) (lf 6051225687487578062860) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10773132748219717271556) (lf 954875276826345507) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325151) (lf 7600878312461798129716) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 882796797234806822) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099733975230) (lf 8560027918612425900046) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 59926403915789) (lf 9371864807339775852568) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486430125394151096454) (lf 8855401035659521736776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 141303753916524) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 7231871359099246788634) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 13020217476) (lf 3195187) (lf 8560172040397571784730) (lf 13020217476)) (node (lf 97318524477583) (lf 8043555121041219354652) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044953874296258756) (lf 8855419052257054507084) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66528037642281) (lf 9396125708) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3162467) (lf 9224317882944665042980) (lf 1187857)) (node (lf 16443220149) (lf 8855364983772758523934) (lf 16443220149) (lf 16443220149)) (node (lf 14027432137) (lf 13153894433) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011731607728) (lf 130855037943876) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 119859250970779) (lf 1080943082922598416) (lf 7748524331441874059332) (lf 119859250970779)) (node (lf 12550824091) (lf 8043699245025388494892) (lf 12550824091) (lf 12550824091)) (node (lf 5973385289) (lf 1071945231530573838) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979483) (lf 8560036924712169029644) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1324087979945549858) (lf 1080983764853276707) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1450145) (lf 9371900852629469298742) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 1157532868319674418) (lf 6376087583) (lf 6376087583)) (node (lf 3293443) (lf 801718806245687310) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 9002956948562189631514) (lf 13356032135)) (node (lf 3288702993) (lf 9371783744745506291740) (lf 3288702993) (lf 3288702993)) (node (lf 5167947789) (lf 9298140911126400680014) (lf 5167947789) (lf 5167947789)) (node (lf 136904835670185) (lf 135249460641806) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14295441541) (lf 3309935) (lf 7305793449980110340134) (lf 14295441541)) (node (lf 16577405111) (lf 8855247895680004816936) (lf 16577405111) (lf 16577405111)) (node (lf 119861130453186) (lf 16375513121) (lf 119861130453186) (lf 119861130453186)) (node (lf 136905641074869) (lf 137453047332946) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960966121102983182) (lf 927828389891694622) (lf 9076870048736472842308) (lf 10551960966121102983182)) (node (lf 12685107373) (lf 7600878309163263246382) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 141297579819034) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 9224254819355742208012) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 26940786663461) (lf 7379409277394614468624) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 8043708259921224646714) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587295) (lf 1107993271278157892) (lf 17114587295) (lf 17114587295)) (node (lf 3375377) (lf 9076689875064563744782) (lf 3375377) (lf 3375377)))) (node (node (node (lf 95118293082253) (lf 3342663) (lf 9224470999834437779482) (lf 95118293082253)) (node (lf 32439284441139) (lf 8043537107742221467678) (lf 32439284441139) (lf 32439284441139)) (node (lf 6375989319) (lf 9298276023513268551766) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574799) (lf 107763145932836) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14429905049) (lf 3375481) (lf 8781695105466144456742) (lf 14429905049)) (node (lf 8120639543) (lf 7896107275837910876200) (lf 8120639543) (lf 8120639543)) (node (lf 14295916741) (lf 1157522970164740108) (lf 14295916741) (lf 14295916741)) (node (lf 1684415537923153974) (lf 6051171644292049518604) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1319071) (lf 1144009971319816227) (lf 8781695129655400267858) (lf 1319071)) (node (lf 4228243487) (lf 8043708253324154880046) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 945846087204503585) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827243663455) (lf 7748326143371455447054) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1044931881915957412) (lf 8043744265628499492880) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 179225630408775) (lf 9372062984415078187066) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810593) (lf 1157559258746617938) (lf 1810593) (lf 1810593)) (node (lf 3440925) (lf 9076897040647423164430) (lf 3440925) (lf 3440925)))) (node (node (node (lf 43433863667727) (lf 3227987) (lf 9224173767756588924964) (lf 43433863667727)) (node (lf 11363716799950966136882) (lf 7822257243650597011486) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1071978771065200782) (lf 10805673996) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1144046262788341966) (lf 134151559610406) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 32437673631771) (lf 3473789) (lf 882803390747803698) (lf 32437673631771)) (node (lf 16711622809) (lf 9150548923247225389096) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748167) (lf 1157516373229092878) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 125905692598437) (lf 1117004865827602467) (lf 125905692598437) (lf 125905692598437)) (node (lf 516145) (lf 8855355988668131672116) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 891803996489564198) (lf 8389369933) (lf 8389369933)) (node (lf 1056895) (lf 9076536752677232869390) (lf 1056895) (lf 1056895))) (node (node (lf 11879686309) (lf 6420178592157042720796) (lf 11879686309) (lf 11879686309)) (node (lf 44535120453701) (lf 8855419050058031251528) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 1157560360137310318) (lf 16443547813) (lf 16443547813)) (node (lf 3260711) (lf 747682207786909722) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 4630814725) (lf 3326259) (lf 9076680874462378754074) (lf 4630814725)) (node (lf 16040452263) (lf 8043591149838238384156) (lf 16040452263) (lf 16040452263)) (node (lf 5302231051) (lf 9372026965513663807564) (lf 5302231051) (lf 5302231051)) (node (lf 1621357445551554600) (lf 137448349712396) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 10035389090458612408334) (lf 3309923) (lf 1098968476817391652) (lf 10035389090458612408334)) (node (lf 31339772796967) (lf 8043744273325080887326) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 13288128545) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 115462009143366) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478164998020239958042) (lf 878288799225069596) (lf 9076689904751377694788) (lf 10478164998020239958042)) (node (lf 9224227824150620029082) (lf 9371864818334892130348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973286937) (lf 1157560353694859278) (lf 5973286937) (lf 5973286937)) (node (lf 1702429936701104218) (lf 9076545758776975998988) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 127005338443943) (lf 1144034160575987747) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 8855419040162426601526) (lf 1614019) (lf 1614019)) (node (lf 8523604047) (lf 1157552659529269298) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 7305793436785970806798) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1812062219) (lf 3547567) (lf 8781695098869074690074) (lf 1812062219)) (node (lf 7583703057) (lf 9371846795140289593372) (lf 7583703057) (lf 7583703057)) (node (lf 100344827939109294114897932) (lf 9372026966613175435342) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150634525732254580904) (lf 97866870046746) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14295670941) (lf 3441009) (lf 8781532975879558823974) (lf 14295670941)) (node (lf 12282388647) (lf 8855256902879259574312) (lf 12282388647) (lf 12282388647)) (node (lf 51132995625029) (lf 17248993398) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982748884) (lf 135255500439656) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10671579279) (lf 1144001175226703902) (lf 9224480030123436720196) (lf 10671579279)) (node (lf 12685058205) (lf 9297996778346138517550) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978075) (lf 1125984577425514522) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727329366109) (lf 8781541968785162420236) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10920724719606218145828) (lf 7379517363785671557136) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 117111478853765) (lf 8043735281518988918842) (lf 117111478853765) (lf 117111478853765)) (node (lf 761937) (lf 1157552660871446598) (lf 761937) (lf 761937)) (node (lf 3490065) (lf 8781596013080202592270) (lf 3490065) (lf 3490065)))) (node (node (node (lf 112711552835717) (lf 3539273) (lf 7305658340891777351716) (lf 112711552835717)) (node (lf 1378133375436873762) (lf 6862972508620426952734) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 6375989263) (lf 9372026973210245202010) (lf 6375989263) (lf 6375989263)) (node (lf 1648386740367253582) (lf 11006738468) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 14429905031) (lf 3473785) (lf 1071947978162143270) (lf 14429905031)) (node (lf 3825541145) (lf 8855355982071061905448) (lf 3825541145) (lf 3825541145)) (node (lf 14832804037) (lf 945832896219463692) (lf 14832804037) (lf 14832804037)) (node (lf 140204444672183) (lf 7305550241306580729868) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 303139) (lf 927841584031383587) (lf 1099005860212736104) (lf 303139)) (node (lf 12819325103) (lf 9371873826633658515502) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867162) (lf 141298250907684) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 115457138711704186634616894) (lf 9002704740385986658318) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12550791341) (lf 6862891440528599253016) (lf 12550791341) (lf 12550791341)) (node (lf 127007486189767) (lf 9298077857433082495048) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105553) (lf 1157555961688080488) (lf 2105553) (lf 2105553)) (node (lf 3408159) (lf 7305649328194964455450) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9961593105864873598986) (lf 3391829) (lf 882795694166409252) (lf 9961593105864873598986)) (node (lf 12416622771) (lf 9150422816960100646942) (lf 12416622771) (lf 12416622771)) (node (lf 5436465229) (lf 9530515470) (lf 5436465229) (lf 5436465229)) (node (lf 1144045712428351662) (lf 108863597101106) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 50031738740763) (lf 3383707) (lf 8560181060790966075442) (lf 50031738740763)) (node (lf 67624059232283) (lf 9298140890235679752232) (lf 67624059232283) (lf 67624059232283)) (node (lf 122609976631495) (lf 882794047180668942) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950812216) (lf 9076491715581447454732) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99517413499013) (lf 963883575726948387) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564861) (lf 9150666023434607001652) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 945847189870624806) (lf 16980353243) (lf 16980353243)) (node (lf 2105599) (lf 7305658328797149446158) (lf 2105599) (lf 2105599))) (node (node (lf 12684992653) (lf 7379409283991684235292) (lf 12684992653) (lf 12684992653)) (node (lf 12101532535098593321030) (lf 9298276015816687157320) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16577798375) (lf 1157562559563251828) (lf 16577798375) (lf 16577798375)) (node (lf 3424553) (lf 9224119719063502241818) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1351813) (lf 3408183) (lf 891797395863027738) (lf 1351813)) (node (lf 131403384938639) (lf 7379535384781250838556) (lf 131403384938639) (lf 131403384938639)) (node (lf 1486237360290627594) (lf 8855392031758801862734) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 136905372803301) (lf 97866064740366) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 792721505079378060) (lf 3309929) (lf 9224443983734231646244) (lf 792721505079378060)) (node (lf 11437260579666835947558) (lf 9371927861033094037534) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1522266157846528083) (lf 14094180434) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675407239156768852) (lf 134153707094086) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 12684861595) (lf 927827290380066844) (lf 8781596042767016542276) (lf 12684861595)) (node (lf 8389107771) (lf 9298140892434703007788) (lf 8389107771) (lf 8389107771)) (node (lf 16711885015) (lf 1157516374034399258) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 8560090967907697573900) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 127005875364007) (lf 1144046259834699888) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 9372026953419035902006) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 1157560356110778418) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 8781532962685419290638) (lf 3547567) (lf 3547567)))) (node (node (node (lf 15944059559941) (lf 3260741) (lf 1071941381092376602) (lf 15944059559941)) (node (lf 16174686383) (lf 8043735265026314502172) (lf 16174686383) (lf 16174686383)) (node (lf 990906280989720716) (lf 9372026969911710318676) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727060930605) (lf 127553684439066) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 116560313417880) (lf 3539313) (lf 7748524314949199642662) (lf 116560313417880)) (node (lf 135802505322663) (lf 7600896320263237877800) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327672045637) (lf 1157503178955145228) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041811574325428) (lf 16509747308) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12819095695) (lf 927836086473162787) (lf 9076743949046417866822) (lf 12819095695)) (node (lf 16980091037) (lf 9150485876150976970798) (lf 16980091037) (lf 16980091037)) (node (lf 8255135827) (lf 747687706754334756) (lf 8255135827) (lf 8255135827)) (node (lf 114852675792886373586534460) (lf 9076842996352382992396) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101716168335525) (lf 7600959357463881646096) (lf 101716168335525) (lf 101716168335525)) (node (lf 7822338331541218279556) (lf 9371909862027747311674) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827037) (lf 1157559257941311558) (lf 1827037) (lf 1827037)) (node (lf 3473689) (lf 9003056021156922195982) (lf 3473689) (lf 3473689)))) (node (node (node (lf 918828891648401540) (lf 3260747) (lf 8781397866791225835556) (lf 918828891648401540)) (node (lf 12215287987) (lf 6862999530218191224862) (lf 12215287987) (lf 12215287987)) (node (lf 114912858267791) (lf 9372063014101892137072) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735783) (lf 137449960325156) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117659959230598) (lf 3187075) (lf 9003083055948826001446) (lf 117659959230598)) (node (lf 12416639145) (lf 8043708250025619996712) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587207) (lf 1157559254048997388) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310192311) (lf 8781289767206029213708) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29139809902597) (lf 981891933633462330) (lf 9076897090125446414440) (lf 29139809902597)) (node (lf 12819292319) (lf 9371927869829187059758) (lf 12819292319) (lf 12819292319)) (node (lf 1126021967331868826) (lf 1125990077601628196) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140204578824383) (lf 6567779558648170446862) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1523884) (lf 9371765728147973521432) (lf 1523884) (lf 1523884)) (node (lf 127008023109831) (lf 9150512912042392404040) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 1157562558757945448) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 8781388854094412939290) (lf 3178789) (lf 3178789)))) (node (node (node (lf 113811198713999) (lf 3318163) (lf 7748524313849688014884) (lf 113811198713999)) (node (lf 134702859460787) (lf 7600959365160463040542) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436448841) (lf 10335821850) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946225) (lf 130853829984306) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 102815008792731) (lf 3506559) (lf 9076689894855773044786) (lf 102815008792731)) (node (lf 12685107379) (lf 9372026945722454507560) (lf 12685107379) (lf 12685107379)) (node (lf 16577650899) (lf 1157533965415399438) (lf 16577650899) (lf 16577650899)) (node (lf 136905775456441) (lf 7305649320498383061004) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1026919682631073957) (lf 1080977167783411747) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105535) (lf 7896107283534492270646) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 91268123033638) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 8781397854696597929998) (lf 3162371) (lf 3162371))) (node (node (lf 61026049777679) (lf 8043492070646436053020) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 8855365009061525962828) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 84671790792716) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 8560090975604278968346) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p39299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c8d08556a44f211c1e9478584a2061c3be87790eee17342e28393071a0dfc16287850bbe19bc3388723043a050c9118556a44b23843d352238bae171423584fd005a03823c2c2510efa1de43bb8c8d0f0a19d40fe872505e2320414e8cb6a443099490fc4b10185479e22991b0990305648f381908f0b1de43bb87850e451f160ac877d0ef618c431983ed035a0f3c0c68789909a21fc3f847858a5e1124646818706fe0e3416282510ef21ddc2eb85cd0b8a155c1cd872505e217942ff846b0f0a3704693803b23a620443c4885d08491e16640852f196e474c40788110f0a1e2442387c507a6137401d802501fa04a40704b9d8efa1dec308861317393126308861318914876272921b87a6129490cc84711c221b290bc8c910b909463bc877704a21c8a90ac3ad242720e43c0877f8efe001a908c1f50309483e00b8168a3a705648e9520da37a367a3f3c7950fcd482e0d992098ef61de42ee888f112a1e043c687df10e2059c251826509621aea903c4bb23e94816188872490d7464c43551e5894a47944385189800e46240b442518b9a17141288556a407009405cc0b9001d2e2e32a8651171548062ef877b0ef2480425184b10d6e32ca8b7c15922dd48062ef81590ef61de44398791102a095413286b9196547fe14e91fd89ca47a28fdc6990d2e09548c784a2a3f321fc43951f78d3a47d62ee84a3112a47ce4568870a3e3007c0c2418b831647be2ee87eb11c222428f6c021001d47a62528257231f21cc43f8814a2df07fc0c842518a5e061c3bc8777071a0dfc1cd872505e20c4412891a1058a45bc8c791e8a3d706cc0c751e9a3d2471469a51e98076467c21291c523b337bc2288dc0a38b056414e91bd8bba471412b516f830e0dfc1c691a1058a0e6c2978159231e46748b751b9803a003a8d0c77b0eee2c4627f86e284a31de43bb8725062209446cc8d210076177c1cd852f02b22c442ee8893234e1e24213842d10ba363c8b7801d07820f740074b118076333c21991a684a31de43bb87250622061c29791bd23720bc458891a10bbe0e6c2eb85c504a209948f48295053a478400f800f030a00b401281d708d247628f4c25104ca1de43bb8725062214bc8de91b905e22c442ef8159003e060c0d6818f23cf1fac3c2880f04ad46ee00f80c284a31de43bb8725062214bc8de91b90b9a061c1788b1123420e1c1c9812704a246ea8f0c77b0eee13fc37351bb8736007c05e84ab16cf033400742518a5e46f48dc818705e22c448d0839b094e133c8f185cd003e0e1c1c981270bbe0bc45b391bb0302075c1288b6923c109460ac860300520f848ec829d23aa09428f2c78d239947860c3877b0eee1824373829523c200940ff8c7896d3177c3be877b0bae174c2fc840b0c752d9e2ef82f1030e1df42eb85c507220e340c181850176075c0e9802d004a032c2fb846923b20a748f08b690ca62d9a8f1c01f001d47860ac82510322477e8b9880ea37709940d6816b237607728eec253101e1e143f5818ea3b317342eb84431a2e338422c81ff08662d0a8ddc2f102b207f40c687eb0f0a203c12a51a18bbe0e6c2eb85cd07220dfc8ee801b03ea10f40c081dd0442177c1cd85d70ba6133c00783c3005218742084b118bbe05641c6838723920a4c58891bb23aa46846fa91d3853a095a8d0c1870efa175c2e28391071a180c2fb84691b7e07348d08dd908a219ec57051cd912a17728ddc5dd112a1e3440991d30bba22543c688130bbe0e6c213842d239e46ec6a54b11a39a0e1c1c881fb0b9a175c221877d0eee17146ad8cdf03ce10cc58b8b110cf6193c6ec8b0d0bf211a28e6c5cd070e0e4c09385dd112a1e3440991cd23a7473c8d3803b1a394736219842d239a334a8e8c8df0fbd46e62ef82f10736061c0ac91d323a2109c8ec91dd19b610bc6d48023237147761c8837f003607d402f81dd0442476e03d800ea3b3177c6ab91c91bca475e8e791d5a38a17728e9c03b1a5d47460ac91a6a39f09ac12a51bd8a5e05648e791bc8f43237c3d051cf884e34c401d91a6a39b008426780c2a39745d442e51bd9a6200ec2ef82f10a5e05646f091bd0bba224c3c487c510ba03ec21181110866337400c8062a3931dec3bc84d10d6d471e12a91c5912a470e4568812a37b378429791bd00320e441c3801f03f546f6698803b073605648de8cdd0866108c42e87890f0e001c00a91b91b5546f6698803b02b207d46ac91bd1b5610b400b91c1884646fe003885d11921e1a8dec39b237146ee00e91b9899e0f125b1c6cb16c546de36591b58d9230e28d9c77b0ef20a0c35c51af807646ba8d8d19d084946be2ee8451112e46b621291ab90fe21828d4c42d0845469e8ce8422a34b1e143f5818ca34700a400751a19ab606cc6ec519f82b246768be885ca33710948ccc3d3232f460442d519590b2464e46f8838a3231dec3bb84fb0dc5463e01684fd0956037c057800ea31b0094007518b850a1ae28c4c7df11be1dfa8c3c1590bb946162ee83d3230722448c0c8e1108d45fe69885411b9945f63c4917b91261772595c77b0ef22cac5a9869916a945e66188651185545de27e84aea2eb2324449517391c21faa8b8c77d0eee085c338516f9b3634846c8916d80761144212516b82b206428b4c15b04a1459e0ad8252a2cb175c2e983d50811) (ReplayFast.packedGroup 6 0x1b045c2860d0a2a12042eb85cd07220e1c22381fb073a05740b583f91576215c11a81bb0f3e1ff239fc7770ef62e8402b89df05b61cfc3be8b9f0d822e14306851509021de45d1876d0bae17346f286fb0c7a235c5c3879b10aa0fe4469839d088d015e02b87770efa2e7c3bd8ba10d822e1430685150ef22e8c3b68391070e256c45a80b101562dac50e832505aa1bec53388d103f61e5c0ae92ba916b015c3bb877b17421de445a8ba292b71cfc02b87770efa2e7c3bd8ba10ef22e8c583863f1bca22d634c8b8e8e7f015c3bb877d173e1dec5d086c1170a1834240877917461db434a895b0bce1ae49788b07046218fc1948685116a1e5c475873f0ae202dc50e52f192b6179c3bd87790efa1b0435c863b0d2a015c3bb8391070e05ac0fd92f111a700f43bb877d173e1dec5d086c1170a183428a84810eda0b6c37d88d30f32299c0a587b3143a013c4dc82370131299e01e87770efa2e7c3bd8ba10d822e1430685150ef22e8c3b692f714ce18f44dc8053170d256e34a80570eee1df45cf877b17421b045c2860d0a2a1de45d185d70b9a375431f863d160e2e1c4ad8447007a014c02c89b9143a299c16d82d513be2e3e0588b6a92b7136402bc7770efa2e7c3bd8ba10d822e1430687791746256c5c7869700ae00841e192870bda376202bc7790eee2e8c3bd8ba1171e1a5c3be8b9f0d822e14306895b0bae17341c69319170e111c01e931b260a379431f8b0700a6015c02c89b9143a4c0416c82d515762dac007802b258d4c6e2e685d70eee1de45d1877d173e1b045c29319170e111c01e877b174218341c8838d1baa18fc583805300b226e450e930105b20b5455d92ad16d54c163bd877926094c6631e839f1b514c5e2f6931580420f12989c019262300b4007530f8032003a533c7790eee2e8c19585710efa2e7c2428237029a1dec5d0876d0726299a980c7790eee2e8c19585710efa2e7c2428237029a1dec5d0876d07261a5c2888a678df6234446987970f321f343d98885023202542de80ed025a019c9618a668d831ddc3bd8ba10efa2e7c3bc8ba30bae174c1c8838d2602182c3078abb1952104c0ea863f0c7a17c45838b8702d60ebc5b586c1261b1a64659530b81324c1e3d987990f7a039a980c7770efa2e7c3bc8ba30bae1734654863f0c7a2c1c5c393072602111c01e805300b226e450e814d046e15c419592fd0f621e5c3e6811aa61300ac00753078eee1dec5d08b8f0ef22e8c34b8ca319664c162f386b6a5fb00f402989b9029a4bf2981d19310894c063bb877d173e1de45d183af170e4bfe31e8ca8a5fb121404c52fb846e121434252f9864a1cfa97bc32b0ae21bec39f92f591a24bce47688eaa5e302c44ef529996d218ca260c4c125322342977c7e525db21fc42047c38f3e1f0a975c2910d714ba62b8811aa5cf005c972c3a925c7177441c92e191be223a96fc38706fe094418b52dd8626098a96dc03908414b666e284511be54b5e2f791b28f17001c43888ad0f154b562fe866ea5a71de43bb8724a5a3175c2e9801d08254b3e8f78190a59b1de43bb87230aa609423c2c7f30f0a0f42965c4fd25894b2601692c4a58f09040b581caa58b0e641f5529583a607441209294a54f17143bb92a6a5870dfc2e28142a58317a41e252bf8676077a94dc5bd2536130a95ec5bd0eae23d444052bb903209ca95cc15106620d541ca52b78bd6060a53fc3970b3e4ad453f4cd3832a072a668ccd119a60e52349c77d0d254ad62b9857507894ace4168374a55719ec32d4a7f89124aac2ed4a5994fe01b40358a5894ff29fc0348b3aa563072c0ea85fb03554abe1cb83c2a5274a4c1ba52ad82d60752955c3fd08d54aa61cc83d9001d4a9e3388470a54b08ec0ec52a38f3e2232950c79911a54a7e4768800a5170d04945529d82a2160c02c8126a537220c94cc8ed10ed22263ce88890b794a5e2e0846aa52b17bc0c25293905623d647b88f4a5231504847528b86320b241278375251609b2947c8ed10314a360e9802f08214a2e40c88ed10594a261aa835724cf00bc9334d479a96351c1ca52878bd20f0a942c21303c14a0e26c8292a50318bc3854cc5998e33141ca527f86aa07826afcd5f1ac20e5293ec11b04e61f3c93dc8d5103549e60b59277866a0a4a93ac5fb0bc949ce19a8241072949c62f8843ca4df0ebc209526d8b021d22935c02f001d49a614381bf030549261cb9248a4cf181c0d5526585020982931c2810175443e229910e8f4f1e9c470885aa4c3485c437525f90fe239a92ec7a91091496e8b9885aa4b317f42f247a991921ea292bc1fd24a14956140825ea4a71d742fe86eca4a30c440f0475b8ede165c3ad524f8ede1d6a926c8ed0f99492e3ba868306ea22e445d8830a493133c2565247800203f43e3878d10be1092922c8ed1169490e43792419192238a91fc1f500b548f62f785e490f323dc43c48a191be228291dc291030948e68f7818ca46f22442ee52358bfa1ba2562c54324392b0e1c88387004600740fd4abd8efa1dec5628abd0c1a2b0a128c7790eee481412847898f120f3a919c87f109946fe8df84248f0f1e1c0035231a3a21fa2624c77d0ef63122917c0070f1f1e443c7522d884a48ae8cb83ce8f2b1e543f952298fe60f4c3c2c795109d094612887790eee17342e287850bfa)) (q (ReplayFast.packedGroup 6 0x2b5451b8bed0c7a183c28592f68d6b0034192869500ca0a4435a80b100561ff24e4c77d0ef6174c2eb840b0c761ddc4bac73f17f11ff63be877b0bae174c1c8838d03961ff494c84128ffb0e341c881cb0efa1dec3bb863b0f6218f43fe8bf9160622de3088ca28ffb0e341c881cb0f621df43bd863b0eee1db442a8ad5146e279416c860f0ff921563068ca28f631df43bd863b0eee317c57f8bf50c26328a03cc63d0c862c92032c77d0ef61ddc4ba80650f622e1c46980790bce0c9400792991032017441cc5e70ef61de498280b70d711e063be877b0bae174c1c8838d0396102c2fd8630864b136498b40798eee2e1c4ba800f10721df43bb8c170ef2307445b863f162e234c03c804f139205343c0824d0f62182c3bd8c1b0eda215460385110d2e0c9437d8b7111b202a43ce89e7111f1f040714079970e01943bb877d182e1de460e8975001e234c01e877b18361db42eb8393072228ec02e81490ae20cac08d87cd10321e5c56d882d046a028c03d807916962a2c1a782d906e921563d8860b0ef61ddc60d8779183a1db405580b713ce2dc428c83249033175c1c98391071a21540e543258d320c9413786fb103223b446848398ef61ddc60d82db059e279c06580528f031e043bb8065071a2e1c4ba83912612072a3c0c77700ca0e341c3829316e21dec60d8779183a1a646ad8adb02be1df43d8863b07da367458386330bd236b41d488390f02223c4b985dc916f01943bd877718361de460e838d070e22dc6068293143a3792606d183035a1ec43be877b0eee174c2e285e70c6617e42fb91c91b7614146f38dcb09ca30328c1c7b10eee1dec60d8779183a460c6038697260a37928c1c0651aae1ec43bb89730ef6306c3bc8c1d0962460c6d4801717b2099434c8de52397179c35c5183916e01943bd877718361de460e918316e21a6426c8de4a3070e341c3928297b30eb49778166916f234c01e87b10ef61de445b8de50bce462a469c0650efa1ddc60b8779183a0e1c1c888d2974708540d34b8780ca1ddc3bc8c1d0efa305c1c883870032234e0fd8b170c7e32a240dc79f0f711ec63bd877718361df460b87b115b6183c65147b180ca094e1c8838d03a901963bb877b18361de460e877d182e019400d825315b6183c3d88b17030218fc2f58dd490030f2c3e7d1830bb91ec60fa806484e74914400425380ca006c3bb877b18361de460e82530d321a5c5b88c0702d602dc031425380ca006c01e815d0ef61ddc60d8779183a094c4e482731476018c2b8832b02d62dc416a814924f909ce032801b0eee1de460e877d182e013c58b863f1bca17bc91d42538eee1de460e877d182e094c0b58b170c7e0a446f242538efa1ddc60b8485046e0534032803d02ba1dec60d8779183a1db45b8832505aa094c4f382731032206c3cb87990f6220b43e7809506ea234c9748a3a91a7019c3bd87790eee0e4c08e80ab25861aec545812b1a65094e3bd87771836146416a8779183a0c940a6815d04e620643cb87bb01c501963bd877718361df460b82530c1e2b6c03288d302da05bc3bd877718361df460b860f15b618345ec8975170d2e3e28c80e6970f182c2eb85d307220e34209841103a60f1430384d91bca19ec8b88dec970b175c2e98391071a4a32533c02f03a5234e03287770efa305c3bc8c1d162e18fc6f288718bde0a448f840658eee1dec60d877d182e094c3078adb0f1a27243bc8c1d0d321a5c5b88c0702d605c458b806511a51e362eb839307220292129c77b0eee306c3bc8c1d0efa305c5338b71170e094c0b58b85162e28ec31f8de5016e1a5c603425390e22dac3bb8a6716e217ac4b9877b18361de460e877d0c7618cc1f685f7171e1a5c603838d06fe0a0416280531746094c6c0829d1bcd094e34b872f0bba223c44a87810f1a20e41d391c71ad6362426782531af1471e3bc8777053a2e846fd4ba38ef21ddc6cc8d630e5e36845d0c725173f0c541284b8f90e21df42f5877b0c661ddc5c38a6716e22c1c1408d9c970f1ddc533829116e12e163bb8a6716e21de460e877d182e175c1c9839102d605c458b80a500ca27225b5c5eb0efa1dec2fd81c10c65299e3bd877904ca21c42f586b914cd2c1e126838d06fe17ec2fb8d871bea0b1455dc29d00a5299e3bd877718361de49868c1c90e31dec3bb8c1b0ef230743be8c171baa18fc58b88710bde05e46ec8a1d8d322dc2438c7770ef230746ea89730ef6306c50e8dd90d321cbc5338dde84a7204c43882530d921282533c7790eee1c9417883110bba471c6cb4a1d8ef21dec97549df911e17724dcc03512b717748e5842091a702dc51d48b78ef61ddc60d8779183a1a6434b8b71180e02dc0588a3b13ce05242b8832b0236146416d80e70f9a23b43dd48b58f3622e242ac02701451ff628c92f680cb04440f1863f0082019466d463b8c76177c31c473f993a32541f98ca28d8322ec42a46858036003a240c39100af0e340e940538eee1df45cf86c1170a12043bd8ba10c1a1de45d18053160e18fc3b682310d0a22dc3cc87bd00ae277c16d814b0a2a038a029c77700a62e1c3bb877d173e1de497f8ba280a71ddc3bd8ba100ae277c16d814b0d822e1428a877d173e1cfc02989b9046e4c1c97e473f8eee1dec5d0877917461cfc34c8b6b00ae277c16d877d173e) (q (ReplayFast.packedGroup 6 0x1ec62f883c2859f0aec3734119818e1e5c3e687790eee1df46308571029201443bd8c5f0bae0e4c1c880a513a21f5c34c8b7913ce0104592816b0f6201443bb877d0bae0e441c980a513a21de463085710292031c3cb87cd13ce010c46982cf187e174c08c926e8faf1df43bb80c70f2e0b3c61f88eb0f9a1de4630832b0ae21db439d870d0eee1df42eb83910726014405289d10ef231841958571029217342e289e7022e010c07688d3088e136426785591b9e150c62b42cf8eee1df42eb83910726014405289d110ee1f343bc8c610ae205243bd8c5f0b9a1a5c28889e70986010c1ce82ce8f771ddc3be877918c20cac08dc571023504665b587770efa175c1c8839300a202944e880c70f2e1f343bc8c61065615c40a485cd0b8a1eec1d780650086046466680ed04a2338c2ad8c0c8f771ddc3be85d707220e4c02880a513a2031c3cb87cd0ef2318419585710b9a046c02182cf888e234a08dc1490235031e3bb877d02921dec62f87bb018e27a428c82db01c5031e02887770efa175c1c98391018e032605289d0818f1ddc3bd877d18be0324626850b11061f5c3bc8c610ae20524028876d105a0db41678053018e2a842ca85bd026a024c638482d91a21ddc3be8b8f16f21dec62f80c9189a142c4cf876d170e02b437b86c900a6032e065800e81931ddc3be8b8f16f22344416877918c20cac0a480510ef6317c3b685d707260e4406480cf1542014c167834b06ea2e1c05880a5187e27442888233045e1bec57f8b250c162c125c7c82d0fae1eec3bc87770efa3184195814900a21dec62f876d0bae0e4c1c882d5171e27a466985b10a16313406480cf1542014c1a58375026a019c05089d1199e1df43bb836f012204d40648aa099a71ddc3bd877d18be0b543bc8c610d321db446886fb19a6333a6a1c4d9088d334e30587770ef61df462f8265022201444cf85d707260e441c680a513a2010c4698cd31392074c0ea802b23c5334e2eb85d3082600841d780c2999f01446384b8f85aa05245c74cc79a561bc469a4c418ef61ddc30282b90dc91fe645d87f8986f00640fa8180980f1de43bb877d18c215c42b58a4b016e30fa5fdc77b0ef2133435b47bd91aa1ef23ccc82f06e901463bb877d003201445fd45b783ea07722b7c77d0ef61ddc1c8838d0bea18c42f58cd30ce101463bb877b0efa317c60389e905b6146401e877918c21e642db85710ade292c032805900a22c944e8822f1837052c98547b38f7a23543d94c17987e02dc5bc4c0d8a8a315a3ccc7770ef61df462f8c0713d20b6c28c814b007a1de4630876d0bae17141c98025005a038c3dd87bd0f2e1e643e6888513ce292c08e92c31542305c2de85991819305e3bb877d0bae0e441c980a313a2171423e8c0d88d630da603c7770efa1dec62f8c070196033402986e7189a1b2465b4c0780321df43bb8bfb933e003a5c3c7790eee1df4630877b18be1a5c34c8c3f01622de2412c79f1049207647b881c96e323643e0c88b0f812d2e1f98db109ca3692594cdb708a2375a58bc027001d2c1e16186e493cf0cac08d488f8d324be23cec79d0296223a4e4c77d0eee279c30689c893cf1df43bb89e717e92c161c8838d25592b6e545888095ab1ef446a88848f371e6c3da4a8b91ee1f5251dc0212581231e47088c6946f0bec8de479182ae056c6a1432582b2477203cc07900fb0e5c192407980ca01e43c8873f0ba6175c205807d195121566dd8dcb09ca379a3c8c5d30bae102c3be877b0ef2179c31d92eb0f0101f63be87790eee2fec31e8bf480f31dec3bc88550bce1ae4032807d10aa179c2fc877d0ef618cc31883ed073206b451b87911b520a4403c479180fa01943c88291195201e69878391070e07ec03c87fc8f2306b403e877b0ef21aec2588ca902b601943be87790eee10d45458017075621043c887e514760592545d30f23c6331a51bca8b00fa01946cc8d8f086a28dc66786851a852a2e3bd8779231528de0ab807d00ca1dec3bc8017146e12c41d588410f221f940b382650d7128ee320864318c128de3bd87790d760a146cc8435261e333a42ac07d10aa01924e4c61315fd25d62f7818290ab0e641c8838d10aa478c0ea48558bae174c209877b0ef21ddc3d88ca90c7a318c41cc85517f501f603285d70ba60e441c6800d064a01f44ba88390826272401781d325fe1ec24e4c00d064a20e403e897500ca0e441c689c90056074a50ec42d1b6127262eb85d308261ddc3d889c90c7a1cfc6ea89e78c1e2b524f2c77b0ef202ac05486ba907320e403e4975805a1de43bb85d70ba6102c41c873f17f51ad62de86fb2542221203ec6b5001a0c943bd877900fa0a442f786b89033102c318407d8012019403e805d0ff901f63bc87770ef6318c3be8c610bae174c1c983911032028c582802900f601f4307840b16ca19d461d863b0ca6375a3fec7790eee1df463085d707260e441c380a503f6274c59480450c82336a35ac00d064a002434a80650efa1dec3bb85d70ba60e441c686b5017a030c0158291039600b406680cb0816014c98287fd18be2fe498c8c408d6b0034192800900ca1ad44ba80ba80f31df43bb807892eb00ac004877b0ef200b406680cb00a6472c2e985d708161a543bd8777071a4a544ba87fd8ba6175c20582cf0e7e1df43bb876d17ea) (ReplayFast.packedGroup 6 0x311a8f8d1fb240147be30485e307220e34012800f23c2478c0e551e180422da28eec159259d2aee1bf838d058a36f46e28dc11ae62aec6c851cb919222ac32e4c658bba001c3c7889697030dfc0978387043a078418b8b5b8bc60e4c2eb8391004a04dc0078b81010904be3bd87770bae17141c8838706fe346c6778cff19e605648e585fd044211c40f082f1062e04bc681853f10fa13745a6cb5b0dcd21f60ac91e48fbb1df48ee412f81da07842fe8d110d8631942f1877d0ef61ddc24d91e10dc212bc082845114b62cc42ca812f0fba20dc43e84eb0a1630e45a9865118652cc63be877716622d328eecc811716014a8e5cd1b19e633bc68b8ccf053a05643be87770bae1714235867503fa4b3a8e4c1fd190146465c486c718492bb63be8aec99bb178c66e518b856e03828c1c2b70172097a5fcc6c723d12f266cb8db71bb601e48fe8dc8976b27246224ba793921df43bd8b030e222af45e48613174d2c0e3be877b0ef22ed2576caed18922f9a4e4c77b0eee01444e48b030c222fe26ccc71d248612926a1c77b1b7a375c6f78dcd1562139457886c715de31245f44cdd801e097c1c8838d034605c49584aa98efa1dec5544b618c1e184459f4aab96c22aac3098b3c99a71c3c90d4ccf86fe0e341628d1119de345c6798abb8e9a2aea666c13701c12bc63bd877700a231443078af096b70a548de484190820ea2554cb5b1552183c5ac4c9d8d8e46f2646c84717f531c626e918498c7003c0088b9d87a6001c42388e10f052e0e2f183930bae0e44012800f010e2e0600c80a495631df43bd8ab1173a2e043078b8290e721cc2524ab9996e0a746464ab79902365a558c77d0ef62adc55c860d156131862ff85f517652e4e30085f509012e468f7818e815b178c007825f015a0362559cb911566183c5c94ae38e222e52566cae115c618345664b038ef61ddc4e48b0298bf375c5948c578e9a1972517c77b0eee28ba59dc77d0ef62d4c5a8860d16752cc66148651184528be5178c570d8e1b145984c578eee1dec51780530d922d72626c025026e0232454c8e1115131161c6837f058a01e40294c3f8c1a2bba61dc29d1b2530766228711188d305e2f18c16913322642ee4c1784c230360128137001e301e059810697f713741e94bcf8efa1dec3bc86430c822ed662e8afd0c262fca5d9c5d70ba610425c7cd811bce0a746cc4b7d8ef2014c5bd870f16f92e1e38a871307b12de609b810e96e32d8c6188711185d2d962f185df003a0f025b1c7790eee2ebc5da870f17652d7e2eb85c50c02181c2344b33823215145864b2599ba10cc6f04119823234ba58fcb090e222c7a586cce3086637aa582c6550ca6014257fcd310a8a37ca56dc15924712b56035806d14b92b26028865316bd2a3e2198a9e94b71df43bb8a93151e194452d4aa19822303c31f8b0e953f01943be877917fe193c586863f180529ee59d8be30ca22f724dfca59137d039e0a482d701cd292e35885e49493196c21091ab115d28be5998b6316b5103e24b824b0145103620685d1081d0cfe19f8746940f123c2ba85da8d071dd434149e98ef20ba435487068e7b0cac39e49e58b7e170c22149d3873e11fc21b49a3804a02124cfc5bd15b604d242bc01f256d1ee61cd84d10959038e2de8ad501c50f661ec80250eee1de442b899f13461ee400748578ef21ddc4d1801910ad267e01087790eee268c42bc857001d1e163c2818e90af00941ec4839842a07823fec60323211f5616c81ba8adf17d431943d98ade0f6401087b9803e175c3bc87770b9a111c3fe8c1c8f5f1ee441b885687b30f643bc877713464c3a2b7c7af07b300b43ea87770ef2175c1c883930146274c1ec877d0ef617141bf863b0ade11c441c8195044120e63bc8777187601445b2865313c91f563bb877900a21dec63183d9107115be3be877b0ade18ea1ecc77d0bae174c4cf844907b21f5420885f5254e07f43be877b0bae174c208840b0bd218cc0ca8c9d0f8a32224cfc7770ef227444e9877d0bae174c1c8837f1876267c016802b0822279411085f50cdd27963bc877718761df45b2867500da34423dbc88b0f6d27461c985d70722028a4cfc7790eee01441c8837f0c9a194c5b2802b04411f562eb85c507b211c23e8c237090a02523dac77b0eee17dc37147af8ef21ddc4d1800e8c3b179c1b5c5f70bc904ce30e85e4822b05340358599012a1ebc3da88f711761f543e8813306d60452475c4fd01b5234e2f68bfa90ef052c16d851901c62dc437d47d391161f4a1f5c3990bae174c1f583e5105b17e420947d78bda1792261c4c3149228bc07b8a068987130c53d80f1178d1f361cc91768f3f1e7c3ee479780a21dec3bb8bcf0c1e2b22261c0f501de2a7a063c2fb23d101e66bd8ddb053a365a028c7d700f201442e687790ef6175c0638d430d75031e3bb877d018e292c416899f26221df43bb80510b9a031c52580b7187e301c416877b18be27944f482db0a3201e43e6899f0eda175c2e98447073a17b426183c310ee10443cb860b11a21bea416c77b0ef202cc05a86ba8faf1f3465940798f9a01e465947cd8eee1df40638a4b0ef231843bd8c5f0d2e1a6460b47bb803e463208cc4331985032612c8316818f031c3cb87cd0f761ddc3be8051070e0e4408c81fb164a175c1c980410191)))) (q (q (ReplayFast.packedGroup 6 0x328a61ec53f0a8a34a25ccc0a70bfe178c6888df31b0a3734014853f001e2e5e00881590bfe37342fc8dd70c062e5c96b920b1ab12e5e6e68dd71bde1dec2e985cd1bda008437884db1b5612ec61e4ab58efa1dec5cc8b970c1e2ad257cc77b0eee014462d860f15f1314e3be877b0d961b1c6218c5315ea0f6c5f8c61117e14ba63788df6999f333c68d4b7d96fa2e1c5cd52c18ef61ddc3a686c918b52e6e3bc805316fa1c445cd52bb80a61dec3bc853f17362e6438886c523d14ade3be877900a231543888bc0832334ec2a08dd282c31df43bc80510e1e30d2053c5e30bbe1dec3bc8777014e1c941788311062a09446778d6302b6009400791d504aa099435c8d87239e007c6a040a7814e31e40b08191254f0c3c5f0c2bb04c52b96572861117c121265a588488323029c63c819102c213fc8f74c1d8e5e177438d9241112506460b085f70bfa17342e28559032236f46e28db71b6a349c2a1848117662bcc167c67b1b7506462e285cd0ab205843bd8777183a363469d819109ba0b3a0c8c1590bfa178c012800f0022064260ec5f70bc617f48f784dd0dc2098c12f8025001e004495381d7183a1144958cd851b9a34c48bf8159094a00ec3c54c1d8bae17142348b1b256235ec60e8d2aa5631df45f78d791a3e36042a192ad8cf630aa58dc77d0ef245fc6f08c2f185618fc58d52a783ba05dc94cc5d70b8a0e441c38469252b0224946c04d03f547be3bd8777059d3086914916a94f71df43bb8a7a977f1de43bb8c2718521c3c6104bbd8ef21ddc5f68be50e1e2faa3c4c78922d52b4e3bc877715a62e1c5df870f1779472e8e58848969723244554b258a8230820b0c161043a47ba0b0c16103c20c3c5a58b24a4031ddc9008d84a4df37345628d3096b71df43bb8def1ba2114429f8b5a96d34b645b44b4b8b8a07742e985050efa1ddc2fa8675176611245a58dc51ae636d469381590a862e0e01d91b0969712042e285cd0ab22da493792031bb600946e8853f1b12178c0078011170607d48dc8d5d16964a0e0d98ad0a4df12043bd8bef1af635e468f8aed0a86310c3078aeaa4071dec2728dc91a5227242a286c522fb2bcc5f8861115e92e0e6c48ce11ba2056429f8035237d2da66fd8dd31a760ece2a0921c82c3178c2e685c502c212bc1d985e302c212ac9018260964b18240128b6887670c3c2ad41618bc60094007917d0c1249bc0b08dbd1b8a37043a683d900a20ecc6dd4161804a45f4304926f0bc6003c26e816117062c946c48d850e9a0f640288d8107670ecc8f0c63d00c92da69378b68964b0c3c012926f0bc6003c5b481fd03ae0ecc8f08b2508a20f4c42488c9115619743a68ce1151e379a592c5cd0b8a156c3be87791bc22bfc5928aa0a3c307f40ac85e3004a003c22483d3109a21fc3f8818d035a47821d9c77d0ef6175c2e68391071a111c1d9802324fb072c31d4b698bc6003c0ee8391070e2b0c0fd816d16d12e0e012926f0bc6003c1c8838703be09840bb81fa82c300948be86090bc6003c26e8d8d02b205841878b831a7549be2f1800f07220e348dc801b03962da25c1c5e3004a003c00884dd03234b645c1416182b200443be877b07220e341c3837f03be0784131826103c607f414a826502ee06446af87f10fd621fc470884d0fc20f440b083ed035a18ea8bec5e3004a003c26e877d0eee087433a81e108920c3c8be8dc51ae6349c0ac803b0a8a46c28bed17d17de347c01d85452335461e42388e11122461a922cd2b248700ec8f2c545084945f60088d8d1a7630760ac8b8380762e725c0c61318652d6e8bc8b4e95a71de43bb8c1d17711e3e05880dc87971b14569412f8e3a45f447140a78bc61dec3bb812f17021e3c01283cb1ae636440ac80a70dce0a5451b8137001e2e0c06d4a379b22371451b8d26814f36d40ac80250bc613743708b5b026e003c06c80a7021214bc8f24b5b9b6a3714693854323c90f2e3c780250bc61dec3bb83cb026e003c5ad86e701b60a54053878d020e268c17881fd23ba358c913c15b23792d6e2f18025001e04dc2fb85fd09ba1b845ad80d903fa029c084852f0f1a021c2248bef1af636146bc8d810cf6129432d88a910d91e3600c878ca34b47946e64b83814e041c55ec2f123790f2e3c785f70bfa1df43bd87770b9a17141c3837f062e15640f081fd157a0a5437384dd19762e0c6bd8d851ac635e468f854305f612945e08bc3178e21b4306864f11c2211c1e54b83970634848d28d9297072e0c5d4845117dd46962a1887c97df05648c24ba982b21df43bd8d311b9a0bec2a184a517822f0c436860f23492e0e3be87771bae34ac6e482fb0a862f1c2528bc110da193c470922695e71df43bd8bef18a6184c5794abd870e0dfc18b81e103fa2af48ee8d632486347a55ec38706fe0c5c0f081fd23ba36323c7cabd0f1d2aae3be877b15552af62fe85d70b8a04dc2348b828f1f17dc2f1877b0eee0e1c1bf831703c207f427f86e7052a0094007801117521e3c8ee8d7b1ac62af468f478f9b1a34ec671815900660644003878f0fe12ea62f1930e957b0bec3bd848117662af45d386110c1e2ea2921c15b146d2e060978b8123dd33360128ccca4770dfc1c682c50ef237cc6c28def1b3637340ac829d09ca014c5ca871124731c3c8f452019af2347c3a684e50a86) (q (ReplayFast.packedGroup 6 0x1de45728711157e183c5d84b2b9b8a31246fd4ae396fe3622542c5f5150a30fc0c8837f071a0b145d9848117922ed2542c5f50ba617142828a851af62ecc5f64a858ba61714282819106fe0e3416285f5150a4b4c3bc8159176612045da8b751656377c03c8ae2972b471c6d04a858ba6171428281910ef21ddc1c8838d172a1c8c18a852f25be35cc6bd8d79094a21b4470884707a20fb40e98a8496331df43bc8c23184e18fc58c4c3f9b6e376c2728dc897932ac43658cb695a31dec5684b5f83221de43bb8723062a14bc96f8d7316be36225cac2f10ba617142828191176612045ba8b2b16c3056c6cb4b2b86fe0e3416285d30b8a14143bc8bb516ea377c03c8bc90e1e2e52556cd7308b63612555c5c50bae029c03384710ef21ddc55a8b5716aa2d3c595870f1bed0646053806706fe0e440c885fd044217142eb84710bee1cfc0f0830f156a2d84370848115562ab25b0d1ef03212ad622c84531b792ab62e285cd0ab21df43bd8b5116a62d3c5538c3d0c1e377a555c5c50b9a15642eb806708e21df43bb8aab1ae636146bc8d8d08b614fc8bc4aab8b8a175c033847103fe36f46eb917f156a114c0c48ade954b2aac5b08aad0c1a2a920c8c191196d2b465798af50c1a2b425f6c48116e92f961878262977b1de43bb85cd0b8a30a46138bbf0e2215641878bac96ff35cc2728d7896eb1dec5428cdc96bf48746bc47898c1e37520c8c5d30b8a141405380670bbe175c2e6839106fe06448d9873f0f1211c411081e1061e156459f925504b21164598885516be35cc6df81ff16552d7e05385d30b8a14142e68559167e2da4659874d0e5e0f623c4c1910bea0f2c92a92650bbe0e441c681d704b2074c0bf473f8ef21ddc90243cb814e019c3be87770bae17145ba43c38e5e36fa0c8c5d30b8a141405380670bbe1dec3bc85cd07220e341bf878903fa08842fa81cd187e077c188830f0ab20f0c14a825918c21ae40c88ce71ae636dc6e28d4d1b7e30f40d986f115e906460538191150a36dc6a98d7a832317142e68559177a06445f243c38726029c03392c30b8a17342ac8391071a17d40e685d30a0a178c2ef80dd01c2318412f800901620f0c39f8b5f19ce0f2c42a8d731b8a349c6d1853f085a056401b91a696bf1dec3bb8b7f16be2fb26a9c453184130fe1c880a700ce0dfc3c482210bea19ac2e985c50a0a17340eb92d304c631841308555187d0f2e1c8838d039a1dec6e48d791aa627240d983ca987f178c61f80b3821a043c06880b3001d30fe1c8838d039a1dec61f91af19ce35cc6db8dc51a9a272461e81b30d8a2bd28d7cad3150a377a61fc391071a07340538c3f19ce35cc6db8dc51a9a30f49414ce7a40631262728dd2987f2b4c5ed84531b891e262e985c50a0a029c3be877b0b9a0e441c681e124a20c3c2ac8ce7052a09645f485f5167e1e241f6927c967f17142eb806708e237cc6de8aed08a62efa3c4c5c50bae029c03384710ef2177c3bd86b90f1235cc6df81ff08b22caa3c4c5c50b9a15642e98505014e116c5b4920103fe1e22576cdbd09ca3732542c77b15da312461f49c3950a2cfc03489c299cf17142e6925103c20c3c2ac85d30a0a029c5178ce70c9a07fc6b992011b19339e92881e1061e029c5f485f51be636f4229926e97d3171405380670efa1ddc2eb860916eb11ac33a4b5f8d8e1b2c5f440a78ef21ddc05386010c0e2dd4392872306220c542978b5f19fe33cc6888ce702b646ba8eac02b01c12d7e05386070c02178c1c985d70722085401381dd001e2d7c94c808903ea02928bbcd9b02b637bc6de8d9b23fa3732677c391071a34340d1425782b6095a5bacb75070e0dfc0538cef042a078418b85e30f1b009c00781370f1a0212686c16d03a933be05386050c0217ec6774b75814e181430085fb16ea33be68d8d111a0e345c3a68d0d00a133765768be90c1e2b3a3efc5dd25c21f7a5ecc15717b12e660f0819f04c52dd60538215004e0adc66e40a78ef21ddc0538b750e4a0c4418a825119de358c014815b23aa358c0ad82f10bc6177c3bd877904aa099435c8d87239e478c6a04b75814e180c2ff85e30b9a17141c6837f16ea0b146678b9909fa12bc666855a98a70f5c1dbc3b707d52e662f18029001e17e4240860306fe0e341628b99199a04dc1ef878d010d2e6e3a68d851b3637340ac829d25752e662e685c50aaa180c2fc877b070e0dfc18b8b991bf6376c6cf8d35187a4adc17d8bc30c1e2b025ccc38706fe0c5c2e685c50aaa180c1c682c50bf22e646c68ddf1a76374c6d08541053a2ad25ccc60306fe0e3416285f9187a2e6c03c8c5315f12dd605385cd0b8a2dd45cc855a9a1b19ec6864b998bfe0e441bf8b98982f17fc2e685c507220dfc2ac8b99861e078460b822096eb029c2f19177014e17fc30192eb0bf2178c3bd8391071a0e1c1bf8b991a3636346ef8dfb1a76374c014848102b215040078af90022314c55a8b7504b2077c0bb8d5f03662bd490492e896eb177c3bd87790d7237dc3788b7523ee31625ccc0a70bfe180c97585f90bc61dec3bc8c3d1732345c6ed8d891ba200a42408159001e2be4008920b1bea4bc41788711256e2bdc3078c58a417056496b920b1ab94bc660e8de6a5d70e441bf8d29861e316e0f08b7904412e665cc80a7187a1d342fc848115f2) (ReplayFast.packedGroup 6 0x19d41c980a700ce078418792c302b22a9c6308aa487b70784053877d0ef60f6c2fa85f90c760fb41ee8ab31ae62ab46b183cf02b61f3a5aec0a70ef21ddc1c3837f062e347c3918037157f14bc2124ab38d860dfc1c682c50ef61df431d83ed0bf217d41788191014e4b340ff8abb1b360a7455984dd16ba0f42559c0530b8a175c053806708e21dec55a8b8914b71b145c643dd87b617e42e285d7014e019c2fa847103c21ddc1c983910e7e0c3c96183dd1b0a2ab46c68a5b0e9a01a405189cc87bb029c0f0830f0e7e1dec3be83db0c760fb42fc85f503fe36f41ee84dd07a2211c470885b1a6200dc55a8aff08490f760c8873f0b8a178c2e6855b095d0f6e36181e1014e019c1c9838d06fe2e042ff8b7f058a2e5c6c28d7b160a2acc5ba8abf062a0f741ed92c301c12ace2ff8d8507ae2acc5af4b978d860dfc1c682c50bfe064405385e303fe13f46eb8d9b09560a7455883dd18a6003a5bfcb810bfe1b0c053873f16fe36146bd8d8d16ea1d341eb89c896ff2dfc5c043b7801e0f941db84aa96ff029c0ff8b7e97031b0c5f44b5d908e238440791d296a30f4c368884b119722b44654aa982ae483a472c8ad11c92a9e6db81910892178c12f85dd1122238442383d309ba1e3c25543eb801e02bc06d43e38efa1dec5538b530c1e2d420c8c1910c0e0e442fc838d03a6064455483dd16ba0f8c26e85e3001e00841f54b758ef61ddc58281ff1af636246c6874d00a230e43078ae696bb029c03381910c0e0dfc1c885ff044207742fc85e3071a0f5c1f08aa9039a05b40074aa9814e019c0c8860706fe0e442ff822107c6137430185f915522acc0ac81ff154a376c5178b59852a4b3a559c38d06fe35ec6c489c90d961d345588d8d24a20b12554c0a700ce0644303837f072217fc11081e107c6180c2fc877b071a37bc6e68dd713921b143658ab1058a1cfc1878ab31be634c42a1917c87c7064430383910bf20e340e98b75014e2aa422c83e295670644303873f182d0f8e0c883db0c06181c2fc85ff071a0dfc6f78d851bae0f8c1628d9b053a2ac21f1c1910bfe37343038d850b8a0f8c053806706fe0e4411081e10bc6173439f830f1be61564698800f0a862e5a554cb75014e019c0c8860706fe0e442ff82210efa1ddc5548b0516b2193c5ae4aa996ea029c03381910c0e0dfc1c885ff0442180c2fc838d1bde36146eb8aa900de2e041628d9b053a2aca5c0c1910bfe373405380670c0e0dfc1c8822103c20e4c2e685c50e7e0c3c6f98559258634c42a18a9696eb064430383910bf20e340e980a700ce0644303837f072217fc11081e10c0617e43bb8b5f16ea0f6c5bf8abf1af6376c0ff8b570e9a2e7c6ef4abf94f61df43bd8abf13912dfe2ff8cac96eb1df43bd8add18463094598860f1bad2d7e05380670c0e0dfc1c885ff0442180c2fc8777071a0f5c1ef8b751af6375c6ed81ff145e2d74162874d0e7e377a0c8c5c50eee1de40c88725062a17342ab8722957f2b345bf8b3a90ab36dc22d8dd6832317142eb80a700ce064430084710c0a17ec42a81e1032e2d7c61f8b2b17322ecc5d389c90c9e2afa5afc19110aa07840cb819f0ba6171430285050bae029c033860108e217ec58d8bb316ea350c22d8db696371df43bd87790eee2eb46118c29184a309c56e860f0e22377a547d191185121562e281910c0a175c05380670c0211c42fd85e30b9a2c6c61f802b1766003c5cc8b5f033e065c0eb8ab11392006436588550886338455a8a8e96bf178c015800f0bf61df43bd81dd16be06644e48aa5160a194453d8b8115992e665768dee96bf00ac6774b1b8ba617140c886050a0a175c05380670c0211c458d819f03ae2ad43bd8777185230945c48b190d8e379a58dcb1b05e2174c2e281910c0a14142eb80a700ce18042388ab512ef1dec3bc8777185225dc6128c27166237bc6cd8dcd1be61b1c91c4b1b83222e6439f85d30b8a064430285050bae029c033860108e217ec3be85cd061e156455a8b5f176a075c58d8bc9187e2cac42a8c3d25592f265de8b191bd52ed62e985c50a0a1de43bb8ab716ae2d545a7870f16552d7e2e285cd0ab2174c282877d0ef61ddc0fe8ab7165630f46168c2b18621b143288dee956f2cc45de8df2950b1b9c14a8c8083231ddc3bd8a8516be13743738295014e019c1bf83910bfa08840f082f1032217dc5d98481176a2a9455b8d7a976b2a142fb84811766029c2fe8bb103fe32b25afc0a700ce0dfc1c88a850bfa08840f081910ef21ddc5af8723062a14bc96f8d731af22ab490d4b5f814e019c1bf8391150a17f411085c50bae11c42fb87790eee2ecc2408b5f154a36dc6eb8ddf1b92116c5ab8cd316a92a963bd8aa496bf029c2fe85f7176207fc5af8dd70dc22dd25d8c06706fe0e4411085c50bae11c43be877b1b0a35ec5568a7b13922b345bfc65117012d7e2e285d7014e019c2fe84710bee07fc6eb8ab103122ad4566c77d0ef62b32542c0a700ce0dfc1c88a85044217142eb847103220e3416285d30a0a1dec3bc877703c20bc45af8abb15ca48ec5718b2b08b605640ff8a2f16ae2d4c5aa8d9f1ba21c3c8f84b5f814e019c1bf8391150a08840f08191062a2d7c96f8aac95cb019c1bf8391044217142eb84710ba6141455d923b08b62cc2559c77d0ef62aca55fcba70ef6))) (q (ReplayFast.packedGroup 6 0x1714234818706fe0e341628b7d00f228bc5c7867b00a24adc3a691d902c11fae0ac85dd112223843f58ab922d528be6cd829d1bdd1eb63d6839b139502ce1878263016609824bbcdbd1b8236dc6e282cf0e9a01423d6c3b5030e175c2e989cb072e102451789770fba174c2eb83970812061c51787ad03c11f760c3837f071a0b142e985c50a0a0e443ee497784a225da517c3b50b9a17141c8837f0e7e155469489778b9a17142aa877712ee36f46e08dc50e9a30f44cc49778b9a17142aa85d708d2174c2828b69187a258c4be83c913191f7666682208f5b0ed496f831505e2061c2e985c50a0a2aec91d837f071a0b142eb84690f5a36846fd829d0fb91eb62e685c50aaa061c91d837f071a0b145ad8b9b145e014c58287ad12ed272e02b85e487c3056c1f0495780ae468242ed181101d1bae8de85dd052a224437588e11919215626e86ea8fe7137454243dd8ef61ddc42387eb07a60f748b547c5862a1c9a0d0c05703421f123d6c4e518751eae02b85e5034317ac2f481a08c730bc48f443e184d6058a1ebc8290f590ede43f87aa876b175c3bb80570efa19bc2e28671043a11aa0d0c0570efa1dec2eb85d307220e340e5840b0c7105ce1c8838d02e607320c8c5d70ba60ed4204417185761b92056c5eb0bc9029e02b877d0ef6175c2e986390c6617a4205405780ae0e3430380ad0722215202bc057015a065c0cd85fb0bc60e441c681dd1a1a003a02bc0a703422ad4053806706fe0e440d0822103c207742e285d708e205c405681910bc60e3402b85f710ba0c5455d83b707c2041425780d307ad0ede2fb80a700ce0dfc1c8822102e202b40d687790eee367c1db8d891bf6056c5ab8b55031a00e438783e38fe61094414886287c3029c1bf8171071a17dc16280670722088405681ad0efa1dec3bb83930bae2a9c0cf83d3109a21fc3f880a307c60f8436389571716063c6c2485d86fe05c41c680570bee0b1405380670722068411081e10b8a175c23892df1ae636245ae819f233106862fa805682e302b42f18391071a06842fd819b0332003c12f817103a921562fc81d280af0e4402b80ac876f36240ff8dee8343029c03381a106fe0e4411081e1061e1cfc2e285cd0ab60eda1f1ca9300d227321f0ca9100d2272a1dbc1a1014e019c1bf8391044207740c880ad0bc60e3425783b701ae0f5e007816d03950ede053806703420dfc1c8822103ba02b41c692c704bd06865c980ac833f1dec3bb819f236a014a0cfc6c50d962e32056c0a700ce1de43bb85d70b8a0edc2fd86010c0e181423880ad07c636dc6ed88551b2e0f5c0fe819f034221741f08ddf115f0c5439243e19bae36dc3a683e118bd21762f1800f0022056c053806707264b0c6958037173a19ae26e80e087af0edc2fd86070b8a175c05380670c0211c405683e30c0a376c42a83d71bae1ddc0f08a7b0cd60c546ef874d00a222dc573466b8bf6181c053860110aa365c0ad85e30ef21ddc1c3837f1a560c5c01b87230a5e1094015885d001e23240088786859f0b3c6de40ad876e181c2e285d7014e019c30084710c0a17ec1eb80ad1bb637046f7845b079502b639f83b70c0e17142eb80a700ce180423885fb07c636dc6eb88551bbe1d3405681fd033e19741f0c053115e48cc1f040ad814e019c1c981e1061e4b0c01582b701590f8e1db83d70c0e17142eb80a700ce18042388ab507950f5e30385fb17650ede64480a700ce0dfc1c883b7044217f465b80a700ce0dfc1c883b7044217fc2fe85f50cd607f43bd838d07ae0b141f18db7188a01e42298a5b94b630821f1c0a700ce0dfc1c883b7044217f41c683d7058a17fc33583e307962ac414e84531b210f8e053806706fe0e441db8c6104410f5e053806706fe0e441db82210bea0f5c65143e18ef61ddc8db83d287af05641db81fd07ae0c3c5ac826287af029c033837f07220edc110866b18c20f2c2ff81fd07ad0f6e37886d087af05645ac81910b9a4b342e2855b1392029c3bd8ab10d8e114c6e28d270a8a45f21e5c77d159a0f2c309860f17b90f2e3be877b186618445ef43b7814e0edc1e585ff0bf2180c6c48ddb1bde07fc55283d708b20f8a1e5c3b7014e019c2eb85c507960f6c6c485fd0bee11c455683e31af50f6e1e583b70322029c033877d0ef61de43bb85d70b8a4b341ed8471156a2d5c1f18b5507c217dc31d8dc11bf60fb4387803924590f860538ab503224b343bd87770c1236dc6eb8ddf0e1e00e4212885b11c2211c3f583d322de0f7626e82950dcd0f6e2fa85fd1bb62ecc55243cb876e029c2eb85d3079636242fe85f708222ec21e5c0a703fe0f2c65643b787b60f7455986c3071a0dfc162819109fa00b40f080a700ce178c1c9830f25860f841db4ab3832213f451743e18322178c1ef83e115570fac25543dd87b61b0c05380670eee175c2e2838d06fe0f7455585f508e236145568b57154e1d34162873f1b192aae1ee83db0bae174c6bd841115490f761ed86c3014e019c2eb85c5071a0dfc1ee82c5145e137455585f515652aae3be87770c122ecc33a8aa5089236dc03c8c2087bb064496683db03c2177c3bd87790b9a171418783dd0bea2cbc12c86b90ab62aaa597c5c50bae029c0338ab388e22ad4553cb2f0ef61ddc5ab86c716a50f760ac83db0d8618245ac877d0eee) (q (ReplayFast.packedGroup 6 0x1cfc1628d6302b6067c28287230a5e154c2ee8d1f112e00ec8d6419f833e1dec3bb8a8e8fd7003c0d4817b82ea07520b0c02b231502ce2e289870bae0ed4234817b01660e6c025887311221fac228897d0a5e00ac0b0800f1b2e341c008815b007246fa4c3c891009602cc0bd85d7076a1714234887307361c341c3837f062e1bac2288a3709ba00ac0078011130e365c683815b00722e724c3c9870e9a367c0ad9184946f0ed40bd804b0166175c2e2846910e62244386838706fe0c5c375845105e205846ed8d0700721d34420852f084a272638e925f10c105864c3874d1b3e345c0ad8039233a10940b0867b1bcd261e3bd87770bae174c0288c390c1a10445f14891809602cc0bd85d7076a171423488730e1a1f72439c77b0eee175c2e98d7b1b121d34228805118721bc43068d8717c6234c204417b8166012c1da8d8502f60ed46cd815b1bde1c343bd87770b9a17141c3837f10e6156c18b8d3115fe0bec5e38c9d178521ce1da85d70b8a11a46cd815b0dd6344455a803918e2366c0ad919d084a21362978841873612ba0bdc0b300ae0e6c2f2804b076a36141c8838d00560adc00781a904be05ec0ea47f3856e06423eec7dd0c711fae1c985d707220854013808903b2003c02680a48fbb0e6c2e685c5061e156c256802b23051e3610a878c816702cc2e985c50a0a1c342e6855502e630fc65b874d09ca014433d8dca82e7175c1da85c508d205ca375c215189905c62e685c50e1a15542e9850515c605ca059c0b30ba6171428283b51b3637bc5cc815b1b9a1c343bd87770b9a17142aa8ad30a7e0bc46218bf9188d02ce05980e102e118e615b82628323085401381aa81c3174c2e2850500ae0e4c01582b70356038410a8be5258505ce2288bbe82e3174c2e2850500960e441c68d7b1b122b8c3a6817115e21bc40e692d71b0d02ce2e985c50a0a0ed43be87790bae375c6f78b9902e21bc46f692d71ab2055c05985ed1bc210246d585dd07e6005c44b8beb17ce21fc31e884082e31c343bd87790eee17342e28c4f18a21c443878bbb18860c3c2ac40b3876a373438680570b9a17142aa853f131a1792025c7790eee012c0598ba11b8902ce0b8805702b2012c549877b0eee1b9414a86e309ba0ed40598df282e3012c0c383b5071a0dfc0b882c502e64b34029cdfb172a014c6f9877d0ef6175c2e2846917164b6452d41738ba61714282818706fe0e340b882c500960ed40b987dd199a0644167c31503c106465958ae5199d05ce1288b6882e3012c39f8cba825f177444b91bd10fe2e1c43940c784420772059d18701660f4a03cc74d025d012e386818702b20ed402b877b0eee17342e2804b00f21b94371829509ba031c8d08d910aaa36d451b853f0c7228ba063c77b00ae1ddc025817100f30ed4386897680971c34167818702b20ed402b877b0eee17342e280790dca1b8c14a84dd02e646842aa804b130e28bc6e68d9b15fe031c698404b8ef61ddc02b86e30dca468406a80d70b9a1714386855509ba0a541da85d708d217840ac839307220bc496f8109001e064455a87f3010e012c052419180ae1dec3bb8a7a82e71dec3bb805702e201e2059cb05259d01e638683b50b9a171405981730ab64b7c03c417382b20ed405985dd11222384423818706fe0e3416285d70b8a11a4386839102e60f4c1e784dd033e0fb46668def1bb6088466781ff167505ce2eb83b50b8a11a40c38ab5199e1fac0fe8c4c81670ed416785e1030e0e441bf884d016609840b9819103c2303411041918bae0ed42e284690e1a0b3c2f081870b9a156c4be84ad165206444e48ab881671c3416785e10b9a17142aa80b30dd521362eb83b50b8a11a438682cf0bc2061c2e6830f0ab61bac25684af032213744268b2908a22ae62e685c50ab61dec57f848115a22bcc3078bf0909b061c0ac83d3108e2134470887f10b61fc492283cb035a05cc0c7829504bd1bae1da8187059e17842e6870d0b8a156c61e86eb156a1144559c3b5173234449588ab1804a2ab6008800e8dd7174c2e285050bae0ed4234870d177a2e643758c3e954f06cc1f043dd9b22056417891cf23c63532167c2cf07ba3714549c2510f5b0c5496943dd859e175c1da85c508d21eb402b8187234217341ee92d31ba615546f98a2f1bbe34ec2a092d90dd528be1c8837f18b51bae3be877b0eee30c46168c2b0c1e194456d43dd859e1eb402b8a9302b20ed43bd877705e24b7c18a8da125b21baa167c3dd0f5a015c8d08db50a7e0ed46db85cd0b8a1c342aa877d059e26442f247f39a0633cc29f91e887bb2a4c3d6805723421fcc1ee89878b9a171438685550bae0ed4234898388a225f65b18b87145d0f762e285d7076a11a4228870d070e0dfc18b82f102b21dec3bb85dd1122238442383dd07a607f40ff84dd189a2d3467948558ef21ddc4be89830e1e261a3f9c7ad15260ed46eb805723420ed46e6853f1b3617342e2870d0aaa175c2348855145e2ad468881e103fa2de43bd87771a622ea417d87f290ab015c8d083b51b9a14fc6cd85cd0b8a1c342aa85d708d205643bd8777070e0dfc1788317154e2ad46888c4d03fa320414a885523492a9e02b897d0bc92a4e3d68a9180ae1dec3bb8170950b0e6c2f24a7b8dc613745f749c99392193c5d34a2f8ef21ddc5b840798bae) (ReplayFast.packedGroup 6 0xe6c015800f00962dac02b877d0ef60e441c386330f02064c00e817287bb02cc015804b16d606843c880530736003c1ee84dd09ce1bae228918489cf012c0598b6b03421e440b883b51a222ad48c243dd80a60e6c06f80af09550f0e00c93088343014c3ee80b282e302cc029839b02e1067e2f3819d878636ea0c5c1fd03c1038626e8ccc814f23dc40240538b8a014c3bc87770b9a029c4578556814f014c3bc87770e45014e02980e119fe36d40538a911b22056c6e283b51b7a012c3bd87790bae17342e284690aaa14fc0ce8ab512fa30b461782f123f618746df40e183160384053418b814e2a440298d731b8a36d41da8dbd0bae17342e2839106fe11a42aa853f031633fc1108ab503fe2d3a0c5c3b51b7a37140c5819d8efa1ddc42a89990c9e26420c5c025076a36f46b98d9102b6012c30e8dbf0bba224c44a88c9115a238c40983dd12fa28bc95b8d270c9e0bec38e417180ae05c2053c0a700a637141da8dbd1b821d346da87770bae17342e284690aaa1e3429f8cff1862085456440a780a635cc0ac83b51b8a36f46e0874d0ba617142828db50eee175c2e684690aaa14fc6238c3125822c1405381ad0315029e053804a82f705643c2417383f60772029c0570ef6014c3bb8b070165038602b87c48167175c02580570efa1dec2e980b30bc20e5c40c40b38f56012a029c053016603840258b6b0f2217142eb83b508e2174c282817b08a205cc6fd8b2b1a36067c5988979007206746314173876a05ec22885cd0b8a15540258b6b0f22175c23885d30a0a182c0b9897d10aa0bc4015800f13a2068414a920d0eee1db42eb85cd0e9a139427384e107b2014461889cd18d214cc24285bd110e22ec45c92fb0c7e18f458e8065158610f20d0c19f196d038607080b282f717342e285550ba614146f78b3f1a2102ce2e283b500a6174c282804b016648ec6678ae508b62b8c0ff81a08167014c1da837f072208842e285d708e2174c28280b31be62cac2288b30816717342e2855500a60ed41bf83910442175c23885d30a0a1fac5ad8b3f016505c60c882b702f5014e1da80570bae17141c3837f08d2014c0c88839056e1bac18b40538b9a17142aa85d7076a11a42e98505071a0dfc430923b058a05c40298d8c82e30dfc1c682c502e211442e985c50a0a25f466692de90c317342e28555076a019c05987eb130e0c3c5bc47eb8b9a17142aa85d7076a11a40b881590bba260c44988c911c6225c43f886105e20c3c61e871d0e9a45b469a40b38b9a17142aa85d30a0a0ed46f98dcd17322b4c29f830f131a2aca025c0b312ae25dc3bb87790e7e364439282f102b6015c1cd85e5009635cc8de82950fd525de4ab80570ef61ddc588897695270bc4547c1e303bd255e02580b31ae6015c3bd8777160e2a3c0598a9319fe17142eb83b508e2255c6c885d31b8214140ad87790eee2ad401c819f0bba0a5444b91bd10fe0bc44308abf0e4d2a3e0598a9319fe0ed46da89571b22056c6e285dd112e21fc4308ab50a7e2a3a4bbc0b3076a25da549c04b016635cc02b8191052a255c6c8815b157a20e24abc0b3076a012c6b9873f188225da3c6cdc51b6a1ddc2e685c50aaa2ad429f8c3081671e344ab80b2951f00e42124a7b842a009c0464a5b861e07823c6c0b30096015c3bd87790eee2a443c692d30e461b9437182f10a5e0a5426e82c31ac635e451bc15b23d11e363c680b300ae1dec3bb8b06912314fc90d412f82b6015c3bd87770dca0a5409747c5858606423c6c5cd0b8a15542eb83b508d2012c3be877b1b0a35ec6c68d790a7e11446158c2d0c1e120456f478988b648720bdc21503c20e1c1bf878d062d02ce059804b076a015c3bc87770bae171423488730f8a28dc3c4839b1122114452d85e50e4a0bc43f5829514f600ac02b85e50bae174c007817b03260f2c1dc840882f700ac02b81a700ae17941c8838d02f6003a3f5c02b00ae0e441c687ea94f7489c6cb4a5b9b42346c01c815b233a10942978c71108122461cd8057112217923c4ca370f8a012c05988730bae0ed42e284690ef21ddc2e9850514b6114453d8789062a1c9c0f0852f151e067c6cf8d1702b600e48d84a8f8ba6171428285d703262a3c61f841107952a3e3be877b184a308c56e860f243637223c4c0b3009621cc3e28a3714b611443c48d9f1ba2345c69a815b007215048d847898166175c1da85c508d2012c43987c5146e114453d87770ef217342ab872705e2174c282819f052a1e2427292271b251e263be877b184a2cc4611819303ae2b7458c878894f7174c2e285050efa1dec6fd8ddf1656067c6128b311846183c0c98adc94b7175c1da85c508d21de43bb85cd0dd6155c39189878bae171423492d9130d28de02580b310e61cfc3ee80b30e7e37ec3e2804b10e6175c1da85c508d2174c282845116562adc4c3819f03260c3c58d49878b8a17342ab85d30a0a374c5958b251a751f1602580b310e60ed402b87790eee37cc39f8d9b02b61f141cd85e50e4614bc2a98d31007622448f38d109123015c1c8838d042a009c0ee81a702de07523e2c3b51bde1cfc3bc877715da37344488d11156a486c29787c522fd22462eb83b50b8a11a402b821503221bac0f0829522fe0bc48bb48738bae0ed42e284690ef21ddc2e9838d06fe36146c48d8d08a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f762ff83e696fb1cac392857716f9261e0d6898697930a748b34bc7886610b47844bbf848a1a3a5dec26503052cc614e818f035a2cc40c14bb38bf62eca290c0d90a4214125ddc4e507a12ed624583e6976707040d34bb1a5261d525d6d21708452ea6141825e974f12c429784a2974313742504b9f89422e6e1f684dd07d12e6616280d8972f17e41f34b958a5e21045c9c4dd15e12e3627e882f07d212245c64b8f885a0eb25c6c3e91082100c5ac4b8b8f0e2d5490b88c2971312b425584ef16b12e063f3816496ff1cac39183330e912df619c874896eb0b8c38348b988a622e41e74b7183fa45aa5b5c4dd07a12da626584ac96c717b426683c496bf133c25584ad077e13bc1fd8b5891870fb44614b5d8a5e13744204b5b899e1fda5acc5470a9a176a5abc8a113bd23de26684aa8137026c02d430d823a00642398109017a030c182830d029e23da5a6c5fb16992d5690983a896a7114c5a7d23307a52d360e28b3f855606a259dc02f13192cc61329166965f122c3474b2b87da0ef2594d26109452c9691983d0842319ec30b41c38bf608440e181a6963b179c2f249798a8225e258dd19507512c661fd83e6962317e41ff83e6960f00841df4aff890e0f02568c5f915a12bc622883d295db11441e64ae78fb60dd2571c3ed15c52b96465889495c712c43fb4adfa32e109256ec29d22d52b4e01083c095a30ffc1f44acda3f212849178ac987460f423e7c7cf07a12b0e21384b107892afe216895a957b0e5c2f485e49577005c7314ab984d6459a55bc3ed09624aba368c6d10c26063a55ac3f307a12ace36886cd0ede0d3446a87549557178498748c191821772548c3d1147748642504a2f902a459a4f3c1371345273618289cc93a71cac394875f0e820e52144c289037e25d245dc5f11175274624880a2939b0c341ca49998a5a03024c8c28d030926361cc930e887710ec1e2498784ca05f24c1c48b1305230e46183e693070924349497d89ba11249624979884a498444d49778942463c8b3495787da11241f348f785ce0e52476c83d110e192a471c01302c923861cb87d691bf231c36848d5911223fa322c72d0cf21912469c11d00c523262f8802307891a1601683990d09230e2248420918347e425048bb8046061245cc42107da109c1e048afa4c2108a456c69d04a922ae1cc9310914b10cc210489d902e218a44dc5410949225e22983d2912b1b4c25288938e9614bc395411588fa0452448c15923fd039e28980e690ef1dcc43b488f8ad2274a39ec7710e79222e3b9888e90ff05244f3486985ca49ca3acc77b25011bee3b986fa8df31dcc37c41178292045a3abc76f0ead1d563b787588def1dbc3aa41698ee61bda0b2c15702c9059e0ab816882c7055c0b3414b82ae058a04cc14d013102560a6809481cb052c072473b8ee21cea340c7750d0120a644588688fb7222c3ed40079052001a40bc829102d1f2e41487ca8f4b20a43d247c990fe1f22433c8bb10cd202e45d880a90f7235443d485391aa214a410c8d5104121964768864904f23b4413488d915a230a3e3c8ad0f8d221e46488a48f4723243d1488591c22272441c8df1181220646f889a8bbb225c2ee45bd911a16f2439c8870b79218644285bc9067220c2de4831910216f21bac83306e91e4e4188374800f1e4c00347838f06001a42ac77d00ae1ddc3374847872e46e2098c1470261025e0a68096906f056c8e7425582b609520c7c159031d06360ac818c826b051c09a433f8ef20cfa3d8c0230f611f460a687d0906b0e5c98a482f805a4b2a415c397147520661cb92b490270b949634805803648fa3fbc397250d1fae3bc926c8fbb0b9493c47b5803e49a2052c1550149027e0aa809e8147055405143c1872e0f02050c1550141049e0a881268d231df4348468f8efa1a3a346c77d0d191a2e3be868a877f0e5c1df43c5872e0f12255c39b095512a61cd84a8877b0e5c1de43e987320fa21f2c39907c90f9e1cc83e6895b0e6c25647498ef21d22385c77b0e151dae3bb876a8e131dec38447078ef61c1a382c77b0e091c0e3bd87028287053c0a147698eee1da23b3c7770ecd1d963bb87648ec71ddc3b147478ef21d1a3a2c7790e891d0e3bc8742881f055420747ab86764a723c6c60122e11e061ba882f09cf23543fb44af86ea16f4951883488e70474086446d90560dd21eec375106e20d21dac137010d0e4e2ff846500524b120d0c15923d505c62728890816717748ba88aa80a711cc2e1846c8097012c02980b309fe1ed2059c0530736012c02b87790eee02cc39f87230bca14bc2a985eb0bd21e440b88d271b76368c0cfc03b033b10b48d3417181661cfc025805700a60e6c2f285eb0f221ddc3bc87230bae0ed42e284690a5e4b343868873005605c40ce8451246e23844238bfb00a61ddc3bc87230aa617141bf839302860e6c555419d820a34420b8c391070e0854007929503b9041601c91e68167014c02583b5016604146de8dc51b821d341ec819f02e2234c0ce417196d6015c3be877b0f0218ca082c04b01662dac0d0879102e20f74273845118e200ac029804b16d60e6c2e685c507220e1c25784ab0ab64c3c1f581fb020a077a273c5c50bae0ed4238804b0ef217346f98d11156a139c2f485e7087a37846d58ded085a1cbc60144e780a6) (ReplayFast.packedGroup 6 0x1de4391852f0e4a45ec90b8425062a00ec699487d80ae1dec3bb874d0e1e1c446fa86e30dca1ff426e82951b9e47a443e4251995a08b4654804b079617a42f68b0504a21df42eb85c50e5e2d146b0815722f62d2c9558aaf005e00a4624846f15c12abe0fe85e100ae1df43bd81a71b1a06cc57d86970d322ba405c8aae968b17b42f48b4496e700ec2124b458eee1de4391852f0e4a0e341c3873f062a1eb43c8829317061df43bd8cc71a422ddc68e425180ae1df43bc8777071a0e1c6aa8dd90e5e377c392873f062a365c149825104d635ec5b9802f18752c162f685e9079632a41168cad0ef21ddc33d863d1aaa37640ab872f1bbe1c8c29786b5a33a10721e5c3cb0892012c02b86b500520f9c1dc8d788d6b32b422c8c788ad7211c66c43cb995a1df43bc85d70b9a10f41e580650d6a193c60a43cb8ad6175c2e68cad08b211240258ca90bc2174c2e28391071a0e1c1bf842d086630e46d38cd100520f2c968800e8d6b32b465485d70b9a10f4634822d0ad6116458284490096015c3be8391071a0e1c1bf8ad7168a25b467083e707da1ad46678d471b124b92667c5d70b9a10f43be85d30b8a06cc6028c6d19a630e2636c017075130164b692e28d6b175c2e6843d0efa25b46aa92e71b4d15ae2eb85cd087a012c654822d195a1df43bd860b0bce18ec1f68d9918d211642268455089232142eb85cd087a1df435a856b1b262b5a35ac1570d6a10b497346b580ae1de43bb85d70ba617342e28dad18721cbc0148db3258a333c391456b8efa15ac6c98c048ad71df43bd876d0ad632542168c131b220b642888c6d0d69366e95088609b331df43bc83d90c9e30546c9c42d1929334e10a8d6a8797015c1f38ce1079531a632791e098b7005c0ab889913be1f9c8c981670d3a0eaa059c0b318ad31561f683aa9877340c0d34b61805e06a2590d1cd2386459a49dc4fd09551d4e49d8c5a845b32a42eb85cd24e217ac2f785f1195a1df43bd87790eee08b46ec8da7085a019402587531bb61d346ef872312ce30546098d910d8a333c60449678eee1de4391852f0c9e107490b917b0e7e2d823a9c0570eee1dec37184dd0bae173493885f10bd6369c2f785d30ffa136c6e48c6912ce2302116c5ef0be21df43bd87790b9a171433d822d085a36b40258b2118ba1bc450e87fd0ea636946d985550a7e3152590c38d07220dfc21685f1070e10cc66885ef1b5a1df43bd86430e5e33ec3a98a1d0de207d459047538eee1de439282f10e4614bc02b877b0dc61b943fe84dd052a36941898cd2845b19ec02885d70b9a49c42f585ef0be2015c3be877b0eee1db42e98d8f18262b5c4b682d90c262f4c2048d9318da366460285110ad608b46fa81690dc623648b28bff0b2e1134444422d85b21d343a98c3b065208b46114d999b5a12c497183a69b271df44b6877b1826174c2e686f11b221a5c26d89df0ffa464c1d38db09b231df43bd8c130d2e30126c7c77d0ef61de460a8ad90c1e306262fc391071a317a6c4c011188135e62f0800e9ae70064620c5e1262121f602b87770ef61b8c26e8d9d188221f46c34d6383fa0772097c0570eee1dec37184dd05e204bc8bd8d9724820c3c38d85431a55354e6e485e71b9d353600c8d43823a030a51bcc41146d34d643e8d7b0bce361a51bc0570eee1dec37184dd094a21bc8f988870c961dec02b87770dca0a5437184dd0e5e1c4451b8d9d0bde1e448e64d3193be30ec4508ddb0c96179c3978df49a5300ac0d34d27861e043a68fc74d1b31346e8e88aa89a2f13442554d11805a012a39cc739095d3436229922b25b52006362880086271de43bb85cd0b8a0c4a683c02f07d1340e2eb85c50f1a08542374cff873249aa533c05707220e345334cfb885a36ca533ca6707cd33de26e84a493970e644e54b5796ae192a62cc78d03992f3614e8c2096ef09ac5bb4bcb802e0eb25c0c15712b622640008b80977b00848c64b87836606323efc7df18c51eb602587fd0b9a17142aa87ad0aad2c8e2248c2095f3205c41b4af7852a099412f43138e4a1c8c1898556958f06b45de4797958e1e5a42ac3992552003c42a8ce08f2f1e5c5c38af895471df43bc8aa30c1e2c8a563c77d0ef61de457b8b870e1e2f2c5e6860f158d2bde3bc92b718b2183c57b8711158131663bd877918b21c445e14cf382b645ea677ca3b07a51b3637886cc99cf4bbc0b34ce187220dfc014802f04413376472871c99a728dc6c74ccf8ba6173425384da997707fc0c64cb389b602fa651d2e3075532769798832991b056c2ee4c898a7e12924dcc159137131c60ac917a98d3372425d8dd898c7005c0b24c619bbe1d346ed4c5f805e072a62dd23718a7221430c4c51a45610823cec79d06e92a963918df287972a9458283ca989f00541f983a926060f3a624cca303663222623c66d0ed53116171870886e7053443988610f361ef404b837301c9310e2b9855a987f08fc3474c3d86c6050a61dc67b16ae192261cccf719f6176a618c553095930be1f68634985b007c0c04c29811a021c11e80a4984f11442104c2589ca0f4a42ec85d22cd308e39d92f32565305e21683ad08463036258852f09592fe614a81a897e30a740c74bef89ba2fb625884aa97d717d42f24be989ba12c42544be78aa621025f1c39b001d2f7e19a82390729)) (q (ReplayFast.packedGroup 6 0x1c3c68e8b1503ce330a129c77d0ef22a8208cc387072207ec05c85cd0b8a01fc2ad81270bae110c3be877700ae01443388cdb1a5e37ac2a28b0f1472010410e80a1138902e603f877700ae1df4028866f0892046459980b9007610942f885e9077210cc1ec407f80fe094c58680b90bda0f2c6f2843319bd0f2e05c85e907960f666ab8dd50efa1ddc02b80510ce207f43c68d8103662b6a1e5c0b90bd20e1c1c881fb00a21dec3bc838d0e5e10cc66c802107962c9c62c8aa287971df43bb805700a219c41c8838d00961e3442a81cd179d0ee61bf8387071a0e4466281572339094e03f8387072207ec3be877700ae014433883b9043a094c01c8cbe87730e1c1c881fb006a094e3bb80570efa0144337844903be0c3c3c8895a80ff1df43bb805700a219bc22485f10bde02e403f8cdf006a1e341898d8680ff01fc12943b19142216203fc07f0bae173422185f10172363c3bb80570efa014433784490f1a0ec46c689b919c50ec63bb80570efa014433784490e5e336c4dc8d80862705644ad42538be202e42f585d70b9a110c3bb80570efa014433784490ef2375466c8ddf0e5e08b601a897112b501fe028878d00fd02e61c8838d070e0dfc116843319a210b4116407f8bd61202028c5e100a201fc3138b85017205d60ba800e84a31de46ea8dd91b4e34ac397842d0a8a3042116cda9085e336a0f2c2b701b102e6028807f0c4e094a03fc3b103ca17ac2f48051035a015c2eb85c50096317c1f3846f00ce08b40ee81fd042a01fc1dc80b915b635aa05cc1dd03fa179c05c8adb1b0d02e62eb85cd0bd210f421681dd03fa012c1e385eb0c161de405c867d04a20c4c56d8d4086270c4c58a8bd7138e079c28a87d10f5e0fda1dcc051035a2b6c6c2422d83ca17ac028804b18be015c1f38449076217a42f381ad0ef21ddc1c8838d03c6072c1168ded1ab236ac631842d0fca1f8c8d58887083a192c297872f154908b622485eb0096317c2f485e7035a340c1168d5b1b5a10b45c0422d8bd232542eb85cd0bd210f42f5877b0ef210b403280b90ca22d245a38313190902e62eb85cd0bd210f42f0877d0ef208b460a80b91b210ec60f285eb0bd201440d68d571b52055c1d881e30fbd0ec602881e50bd6175c0d680570b8a012c62f83e708de07740fe821515b63602189c0170d321a5c5ec42518ef61de460c863f1625079602881e50bae05d42f085c50096299c8d1846e845b1df43bd8779182a304c34c8b6e83cb094c028412f8a82128a028c77d0ef632b41168ca900a20f64128867b03ca109c1d8863b1aaa055c21684331b4e33642f6801d1bb20efc25889df11061a94132826b099e365c6e4831304c2377c0978c60876332a412881e5195a19ec025842d0762369c1dc8c40876310b42f48c9483cb32b402883d904a21944654867b0cfe0f2c025822d00ae1dec3bc87770eda175c2e283f50762300c5a48ad9183225c423783d501060b643718c0b15121b142858593028e0d4c6ae86f9119e236c47a83dd0eae079469843b18bae17341d8843c87eb0144128877d0ef61de431d83f5160222dc5fb43f58efa1dec31d805107b232b41288651009617843bc85d70b9a0fd45eb8b41087a0eec670800e87eb32b465482510cf608b46aa815718d601441ec867d0796012c1e3876d0a2a0fdc360917b12ce485c6ef841d0e9e14cc439425180a20f2c02583c71952015c3be877b0ef21ddc2eb85c518ba30d457e846f05b200a412886c30dc60f545f98b030a2a1be446b86c107ea15ac60a43f588fe10b41fa42518bae17143bc877d00a20f2c61a846f0ef631741ec804b195208b42e682510bda179c21e8c15143a1b146259165085a2c0c6d3425180521df43bc856b182a174c21982508ba71de43bd877d18ba0f642f98a1d0c761b141ea8c4a84a31de43be877b18ba0f6412883d512ca312a128c5e9005209422b5c5d70b9a110c21e83b1007a17a4128cb030ad501461e5804b195208b4656877d0ef6175c2e68251087a184c2f9863b10fa01442e987fd18262ffc1ea8c0912cb1b1465b47fd885a28746a5874d02ae2b8467d45d380ae1df43bd87770ba6173437187fd07aa136c6198bff183e10b434b8dac90fb0fb42eb85cd087a015c3bd87790eee174c31e80650ca228dc37187fd07aa136c5a18a9f12ca30045fe81d70d2e1c9443e8df6946f18fc31e85d70b9a10f40328ad7146e37dc6d98c5b1ac128de3bc87770e4614bc20e92170e7e1e448bd46138bae1734128843d195232b42f386130cf618f40328a3712ce318251bccad1952184c33d85e70c7e18f42eb85cd04a210f403286950096015c3bd87790eee1b8c3fe87ad09ba354c3918ddf0e1e28dc69a46138c261ddc3bc87230a5e175c2e68251087a0f2c654822d155e10b46a5815715c310b43bb87790e4614bc392917b242e0c54212803b1a492abe3be896d0d69184e02885e70bae1734128843d0796012c654822d195a1df43bd8aaf18c2184c56bc74d0e1e357450e81570d692abe02885e70bae173421e877d0b8a1ff42aa8aaf1b4e377c216870f181d2abe2e685c50ffa155402b87770ef61b8c02885d7087a1df4557870f0c2736cc67d8d61002e304c56b8c050c260ea2557c77d18560f545794251960a01442f683cb009608b465682511ab6055c43e8df70eee) (q (ReplayFast.packedGroup 6 0x12540514a53823a041a0bac1a906ba0b74025416d966e00ac59b8a5302da27345f987b5166e294c0b68175139a2fcc2ef8b3e97fb07d40ef4bdf8f6a0e52210c41307d105d659b84210426082452989cd037e064c0ba8394946f00ac0d4496797be116422990fa928f0d9c2d78142884305b40f043b188420ec432449438aee1d1a494c48d014905b659b8a53139a05b4104821303ae24a41ca8175065a064c58a492994a62cdc0df8943120f0a1c0be416d966e00ac5298b37146e05b40ee419b8c02259a0b6cb3714a627340f981ef072a0d540b6802b034505b65298b3702da2ff42f1819b001d2416483892f12522412483c947120e01bc485494780d224a44a34bfd966e273452981f303de0e541aa802b03552fde3a386be97b307bc5ec4bf383be07840f981ef04260e525efcf9108a23e225ecc1f30bf607042f581d717660694004835503060b741ca4b4383ea2d0a5ebc2e307292f3e2f5836a968707740ef876d16852eae1f983a893db12ec4f6499d8e221c544ca497f879212924a5c99d1756252c32a897e975719443278946972316843908766971b0d941ad81e0933b26144ce8653129d2e264c2893700d6244a5c2c35d24fd2e0e2d583610ecd2e0633b823f0d2517362ce85cc96ef10bc1d44b6f8b5230f2494c06d00d624a25a1c01b03ea30dc59c8b4303092d7e64e873a96b314fc2514b458012077c0ee8181030a2d041968b4496870cb45a14b49862a1ca25a3c1df03ba2d161ab8b4384760e525a0c18505ca060259cc1f5003630dc1728184966f056c0ac8e6082eb294c0f98175128626424d9c02f13652c9e294870a9627009c300821f035505d65298b13164e177c0d485e102e92cce3978945124a01044884b2794a607cc2f583810706077c19681d3162b007c0be4b1394a617ac1c08383001207cc57981df065a05f40ca81d2961f15ec28a49d18a06037a4cdc02f258926060f981de92db016c4e880629287007c5294445927e25fc31f8980888311142e584408c8319044b6893d0c7e25c2320c9430c8218f44a249439286190c4cd4b0d8dca1bb428f870a960b16ac3b44b038b56311a580c2eb01b12bf6378889f913e1862552c53f15492a8610a80270c022a8441c4afb84120772579c1e1065e0772574c209048a0772570c21703b92b66180811f020d2b5e0ab815905ae1e063c081b6955f180433b45cd8a3a1732555c45908492a962128aa3a4c21292181c30303bd2a1e303802f150d2a860d38a9f83ba0d54544c2df14712a1e0d382df03c20d54528ca5103c129fe029802f0b5a014c2378607091203541f447a788b210943d380769353085c30089a906b2077401581ab034e0aac51c4a678426076252ac1f703bd294e0ab815b1c9929460ee8a3984820cbc1ca4a37837e1ed42ef81a6943b49fc0d14a0d83de07724e5c027139507960a7815303c9282e0a78151061e041a4e9c155029e272a4e6c9d31399281e00f815102a6498a4f6c9c70759274e0a9801f02a2056c05d8281191527360ab8c8293970854042477b8c061dea484c0411211271e43584a2938b008405e49b982a2054c05e461787e6185c1e7889fa466227a4d9c60707cd26a610b81e0930717f43ae86e292cf19c433b8983034d2596121928c8d9345cc8c083d10d92063a462c28304b922de052823d03b921f636c8b748f5f18fc3d748698a3e1c2242ac5f5163916ee2da85b90b761c441a38c228ffb13fc255475985da1d623efd29f03d91f4e16a869902d11ebe11886808f5b169c1b086df0ecd1e5e19e874680871e5c021804713651e5e505804513511e4612580a48c4f147429580de8267189c099461b8d26186c3c6cb1d0e911df600c80ba8ef700b428192c48ef314b438547778bc61784319476d83ba0d5c0ef474f8aea15ec256473f80c60174360c2430145012e0258bde8cff012c5af467d80962e32186c04b0619184e02589d28bb7012c5c445d780962d622e9c04b139917360258a068b8b012c53f456b809621a2299c04b2571145602585da872b012c1ca43cd89ca0f32285c2f103c1120602b8a9c87ef03c451643f5806248ba1eccb3716721c3c59a43cba5da23121dcc01b00c50e460d68182871b078c0ee43878b360d4c95e40b981720eb2108d237110a08421bfc8f50ea90c4e51c8a8701de2eaa129c553021109464f68a5501ea2942116c41918c9046618a81de822f23c43e981168173055c971405182b22e42025c051009501fe2248cf72589014602889ca80cb140c1624057978a03bc52340519a222aac3bb877900ca1c9418a85cd0eee1de439185c50aae1df402b80510ce219bc1c6837f0f1a087439f87ad02860b1491140658bae173422185c500fe156c05c806519b634bc6f580350a8a25ac8d34065817217342e2807f0ab6175c2218119045a0194129422d817201fc18940658bae173422180b900ca01fc3bb80570efa014433784490ef21514387822d1985046608c85eb0bde17c405c85cd0b8a01fc2ad85d708861df43bb805700a219c40b781d706261e5c128431380a21e343bb80570efa19bc2248d3b1b1a00ec1894119817217342e2807f0ab60e1c09385d708861df43bb805700a219c41c8838d06fe07ec08c82530772357c69d8ce303ce0874506814301e2294a1dcc387072207ec03287790a8a) (ReplayFast.packedGroup 6 0x1da432687670d861cc417b4801829e054453b80f114550fde0a7815107ed1cc60aa815107b203c41a789a7142612143318a2887b305540a789ad090a11f453a866114d90dc60a7815102a6275c07889da85ef0dbc1b683710a7a14dc0a7814502a217641c785190902222430588d9117a1a4c0b4872f0d0229d40788a2885471c342e3837d06e61da432687670d86173c1c2874702aa17641c7815305461a4c40082f713762f144f08bc317820b6c28c8237090a0f6417cc7c301c90bde0aa814f028a0bdc17c862b01de2a6c54e89b10e622a62400c155028a05440a98a27148e29144d589d914860bdc17c87318ee20b6c28c8237090a0f741ecc8db117e05a4397868085471c342e3837d06e61d9c36187690b9e0e143a3814f02a2182c1ec82fb05ee0be439882a3148a03bc54d42a38c561b0c0aa814502a21dcc16d85190df2233c46b88db103a22d41ee88010902277407785990b2a26ac51e8a41054608a433686df142127763268155029e26c460882291532198c52e48018c9a05540a7873501de26c4608847d1532198454647358c9a05540a889ab182211f4521866114791cc62e783850e1a1d1c0a781510e1e248c52387310e6a18746f1470f81de15c454e462b829e05440a989dd01de2762240c77305b614646cd86f887b319340aa814f028a05440a98a7313762f1451389e117861dc42b882db0a321be446b88d9116a30445e08661175e166423e888886e7173c1c2870d0e8e05540a781510bb20e3c0a984c30ede12043878a7313762f1451389e10b3615c45738801045e08dc1198229163e2f0456083d9177e1a4c315862d0cca2f0c5d28baf0a32120c03583729003054451385cf070a1c343a38bc50ae20cac0a78a730b360d4c0a989e102aa26ec3b781450bb20e3c6a5837507ba240446d924f0d86354c5e086930c1620045e18629174a120c28b84ae9003054451385cf070a1c343a38bc50ae2053c539859b02a627840aa89bb0ede27340a286c50a322ee444486fb090611f43978ba510022ebc1ea8db89aa705141ee88bf02a627840aa89bb0baa0e2c2428c11095e182c28c87091785352e0a78a730b360d4c0a989e102aa26ec3b785d50716051416b82cd05b60b4c5608b7b17862db46a38bc1090a352c3848d250d861b645db924f1772141c46a4d4b8c1618bc3418ba5117a145c4444d478bb20e3c315869295cf173c1c2870d0e8e053c0a884c309021c3c5138bc50ae229cc2cd835302a627840aa89bb0ede171c0a285d9071e19343478bc1090a193c5d7846908de019c573899e9a832a2c09a4ae78a1a145c5dc83d517491c5604b879b0f251c461668ae7026912060a781510e2a1c44240470f829e054438783f787ee29e269dc15502a20e141c781fb003a0172660ccc1086634b24e4c03b05f615148f2874d139134d61b28669044218143b54d33847207ea698c2ff03bd108667e84208f9f0fcc3e744378026005c21b46978a221a5c0b44d2f8af2049a695c8550ed5349617486af0e15348612180a49a3b00dc0034d11843a0782687c159000d340e1618b1292f300ec4bc4cfd87d212249624cfb8be2133c41a4cf788b246fa678c8630849339618792649023204443782552442128a671c30f03bd33862d7876699bf086410583948877007421d4cdb8d6e0ba435f4cd984c20b74131482d8b82170c962882d07c9334e0b38a9304a92a261aa8185151225d2668c03b08a22bc48cb91e487fb0ff49574ccf898a1fda3d8c3970f61331e2fb8abc998b45ec5a592aa810b173c2e380850936155c2aa8151029e0c5408348e383ce238a661c167197f48c48b54cbd829e054c00480da996f05540a789ca80cb0e2c0a7837d02a600b406c806501b532b66568031006e3302656ccbd00663392654c75d25a932761418974992b45ac12b8c8583fa142a63cc2f104a931ae30082170ce531a626e80da98c3036406e802d0a09317e14980be98bb00044f64c5b87da06b431b4c4982aa053c62d48e982a2054c4744af9a4620592474c26501750216474808502aa053c0a8852f006a00ec01c8ce5197a3404687839b020e282c1788cf118ba33ac57c8035007232f42ec85cf084e10f48dc802f19fa114462448e9810a053c0a888e9006a00ec01c8ce5197a34040838a0b05e233c459d8c5d19d52be600c805c91d302142e385d908d605540a781510bb20e3c1be852f006a00ec01c8ce5197a3404129880507363464674810714160bc46788c5d19d6180410b86770ce61d2c5c886930e3a18744748af91a2531760a78153238a489c68a829509fe037262dc025010d02160aa814f004a021c04285c70bb208742348c9f11d7053c0a988ea98b31bf435c4c4b801a4962624c0050d6931063978b56987700646374c3986561cea61ac5e70dfa18da619c1e302cd30ae14a80d898470fcc64c4c1f85c206a260cc2e505ba06a24c8c1f3132130562a184a49827114c5ce4777847608fc3bb4c11846e121434147b385b6146407287b3012d303e034834f0269302e1cb85810879302616f823b0326074a602c2db02d12b369198acc9807300c1318c0186b2050c27c8c0098070d7c06a81431803168c42045238a46146c1f44bff894221ac1d549b38c0e00bc4d992c50a3a104a59fc23907292cde28f8702857b00ac15e81aa892b)))) (q (q (ReplayFast.packedGroup 6 0x39c079895f02a627840a88a2702aa26ec0a78a73054617541c58145070a173c1ec809905ae0b341698ac116f62db46a383451782130c242859b025a1d24383875900ae1b0c5d285710a2e0e1a096c15313c20544513814f14e6051434a86af0d522edc02b856d0a262d7a073c0f312be053c5398151070a17642e7838f0eea1dbc3b88bc10986015c34786930cbe1e3204cc0f30a6e0f64096815313c2054451381551376053c53982a30baa0e2c0a283850b9e0e3c1ba92b30f321edc3e0831325e6139c5d2836d1582039c5db81970e921c2c02b860b0c5215c439e81bb17820574242863f01322c2401e81fa86db03cc29b83d9025a0a8c1b6453792be053c539815106a60d2c261834516f50f660a880f3144e053c53983850b9e0c8c1958b6d0dae015a1b6c15313c20544513814f14e617540a2837525661f049798313174a1d640cb8bb70a260392189c7c10a2e03920cbc6950d4e015c2b8873a825b05544dd8233046e2b046a38bc081e70a8c0aa814f028a0544315812d01de0c7449989b101e616c42dc85b50a26143428b8519152a2a5c5418a9b032e0bcc261836d07b20f741198237149e0c4c54c43d98baa053c16b82d3149e2984357875886db17541c5814f120223cc3ab86c30e0e1a54353853685e717542e3838b06fa1b543848d2b0e0d065e0a7893302a20d041a38a65068a130a079c14f025a03bc0aa89b112660c74315814502a203cc527823305ae0bcc261836d15321dd42428197068229941a28a9b0c1e306c16b8233029e05441c2838f007a010412880e503f61efc0ae87f90fa9065e16b819686db05540a789b1028a17641c7868f0cc218b4546808b14ba11f456a834318ce1c52179c62b05ae05540a780ef13620c740a2876f068e065a079c14f025a03bc0aa89b1126618ac151814502a20e142e782f301e60db416682db05a6299454d8a611a8e2a64242834509860f6436186d9152e164c3ab88ff11121c3c36bc6a90e910f660a7815101de24cc1a284c302aa26c4242831d0baa0e2c0a289e90e122dd43878a9d0e4e182c34a8df90e7623bc47888b511121d4460843458baa171c1c5837d0dae1c246958b7481e704b4077814f126603cc1518151068a0d0c1a0834714ba2994261862d15321bdc54e86970e22171c1be83d88e2327343ae8de90c7a469a34bc5c706fa1a5a37bc1930b8e0e2c1c285cf071e0df43a483730dee07343b586dd24791a5e39487688c5b17641c786630d1d0d1609680ef05e605540a789b1054605140a883850bb2173c1c78345045208dc52e8a990d1e0c4c32686650cc62a0c54684c30e56120c2cb87470eaa1c3c46a45378e762a721a2c145025a03bc179831d0f321ef4072862a862717641c7862d0d250bce0a787750ee62a646a38a9a825b05441c285cf02a60c4c5238749025a1aa435380be832f08cc3ce412d8b9e0e140a88313148e1d2434a814f13fe0d140aa89ab124618ac2ec838f148a0b6c28c85370d26290c11b84850d2e04b418d831905e6283c50b86b30bca065c504860f0df6365446b82830f3607ec01e8098832f0e2c1c7816b039a065c0f0412d82a205544d58485046e146416d87730d2a053c4ff85c7028a0df41ee846d06ea236c05387b70df6301430786c314121dac096871100d201ac50a8b0314791c46326814f02a227fc49181450e22081c50d86f7142904b60a881551356053c4ff812d012d1bde1c5838f0cd2064c91e81cc8d2f05441898a470b9e0e1429ec72b0e8d14de0a885cf070a1d1c3a489230e560dce2e3837d0c3a34aa189c14f02a227fc1a28155135618ac2ec872d063e0dcc52282db0a320c4c39385370c1614f41178229046e283c50a8a430cc62efa29ec72d0e4e146416d877102a205544d5814f13fe171c0a2837d07ba11b446d88bf014e1be4361876b0c9a1cd49258a430cc2198c51e8a1500d6081a29bc2db0ee205440aa89ab028a17641c78693148608dc1ba87c10a3213ae16d80e486271dc40a881551356053c4ff82a30b8e05142ec838f06fa37a418987670986166c275860b0d26290c11b867b176113ae0a7815113fe166c3b88155135605142758a43046e12141ee84af11b61cdc37d44eb829e05444ff859b0ee205544d581450bb20e3c347864d0eaa23ec47f890125420f7437d82290e6e2854444866508fa28f2189c77102a205544d582a3029e05142ec86c30626182c37c88cf11b623d41ee822f045208dc5078a1514862efc331864d0dee130a189c6c3054637a43b8815102aa26ac2ea814f028a17642e7838f0d263774521867b046e1834307863d0c7e0f7451a8a090626283c48088db0dee05a434b87d309861a5451f8a170fba0ebc26d82630dbe21021b9c72d06e6120639382a319710dce39685c706fa0dcc1ecc7290ecd0dce0a7815307b10a8e2e3814f06fa054c38683730ece0a8c1ecc6d70daa037217bc86110f613aa151c3730b9e0e143868747029e054415182f701ee03d43898a0485ef1c342e3837d0ece1b0c3b4815502a2200417b848107b203c44d3848508fa28a43308a2089030dc428c82db0b9e0e14386874707ee1dc429e853702aa05140a885d9071e1204444860b11b21a4c0b48733095e1cc407889a7046e28a2398c155029e26b411b8a7485ef173c1c2870d0e8e0fdc1b885c706fa) (q (ReplayFast.packedGroup 6 0x145c16b82cd0f09046e07980e502a2015c04b80f702aa053c07a89a50132280424282370eea054c4ea82a30baa0e2c1c285cf0e92046c50287290986159418f8de91be20d1c33d812d1bba14642fb8707140503ce072815100ae025c07b8155029e03d44d280991402121411b8775122e054c4ea82a3070a173c0798749140a159418f811b09861c9c1a38de91be219ec6ee812d0a2e14644fb8a030c461792096c14f02a605444ea85d5028a20c425788f5059a0b6c3ab89f314061b0c5ba411b8b9e0e143a48696822705440a7891702a62754286851913fa0bcc50140f381ca054402b809701ee05540a780f5134a02645008485046e1dd448b815313aa0a8c0a2869501e628142b2831f0e7623c444485130a1a14644fd89fd14061abc17989f109860b4c2dd40f382a2015c04b80f7029e03d448b80f300ae025c07b80f502a2053c48b8153149602fa072c057012e03dc0a8814f01ea245c0a985c7070a173c1be85890b1a27f426180e50ed61da436d85e50e521d2435886b3017d03960a88057012e03d407b814f0b1627e42c684c3122e0e142e7866701ca0c7c18c8a0513e21d24079c6b30bc9039604b805701ee03d40a781510b1a130c2c589f90cda27bc1a1815313aa245c2c489fd05e6280c16d85b102aa269404c8a01046e1dd40a2879c8133015c04b80f501ee053c0a885d9071e1a3c04c858d0b16130c33089f88133015c04b80f701ea039404c814f02a2245c2ec838f0d1e1a4c0968a05063e15943b882a30baa0e2c0a288890b7a23c43e1873b0d2a03cc501870719721d7439340f3829e054c0a884eb13a903960a7815302a2275428b851913ee03945014099812e053c02b80f701ea054448b85d9071e1a3c349812d140a0c7c3b8864d02aa26940a989d5054605142d9847d090627e44fb80f30cca039426189ef14060d1c11482db1761025e02b82a302aa053c0a28151070a17642e7838f06e2025c49589f5135a046c04c880105b6044c2d9848508fa120c53a8a6d14d21a3c07986650c3619342618a5707ee0d44114832b1761044e02b83710132200428c8145029e054404b89f50ace046c08984c30b1a05a2089c11b00ae0dc404c88010a32053c0a8809713ea159c0a2811302d316f416d82f88227015c04c8801029e054404b89f50ace0dc42c4853b0b1629c453681130cda0782089c519029e24ac2e383850b9e0df43b587690d861b6c39485e50e921a543588c05098229ba079c5d9071e198434740998236053c04b892b00ae05440798113013216242c68a7105e6130a08dc14f012e24ac0a883850bb2173c1c787750ede1dc453a84c314f21a4c1b987488227053c04b805706e20a8c2868a71029e24ac179872b197103962ec838f01c903ce0a78155135a17641c78485090629d453480e58c521a4a04cc057029e054404b89f50ace0dc40a28889106616f447887fb249a1f0c04c8a751a8e293416b80e48133015c0a78151012e27d42b38155135a0dc415185d507160e142e78679046e03cc34a87490e161c1c1fb860b0bee1cf431e863f14d609440898a6f0132053c0a889f5065605a401e811a82d30e142ec85cf071e07ec22385eb02d60ebc31a4113829e05444fa8385071e1a7443f8a5f007a07ec0ae816b149a0b5c0dd40f3829e05444fa83850b9e30e453c87490d52026652f82d301c9025e04b85cf070a14f42408097813205540a8805701e2269c48c858f054617541c5814f028a17641c7809714521a3c349862d0cbe19840968a131442022c07983f7045201a423e8d0b1a321dc43ae88551a2a1c1c68988010de61bd439c409782a2015c0788919029e054c04b8169032e044c400419782aa054407889a7142601a424287750b1e0dc40a28519032e0c4c418419782a224642ea8155029e0e142ec85cf0aca15842988a2d14461d2409680f30bfe199c0458d051a0218342668409143d05a602b80f102a2025c5098155134e163c1b885c7070a173c1be876b0ed2065c36188010a3205a42b28a2d0e921a5460288cf06272a2c60740978132015c2c780f106e2171c0a883850b9e0e3c1be80970ed61da43618197100214640b48565145a1d2434a80f3180a34d446780671a8105a602b83710a320b6c0aa815101e2269c24287750b1e05141c285cf111223640b486950e921ca20cbc15101e224640a7815302270d1417980dc812f05540a880f1134e12143ba89190b1e0dc40a286690cda288403580f3012e20041798a250a1a267a04bc519012d03ce0a88919070a173c2b28561145a288c073ca4b0e91025e0aa8151134e121411b8775028a16f440d8096813305540a8805701e2269c48c8371029e0dbc1a9812b069e0d2c2618a13143218b41a28a29100212143d94057829e05440798a7302262f0402b8353069e130c3168b3480af05440798a27029e29cc4af85d9071e044c5e0868f0d2604b402b832b0ae219340a989e101322f0c28c82db01ce05544dd82a3028a065c261859b0eaa23fc480888907ba11f41148baf0cca2cd20cbc5d9071e1a3c0aa89bb029e29cc0a2862d0cc22cd45d782290b3211f4257412d870a173c42a87488227054c07989e101322f0c28c82db01ce054451381551376051411b8485032e04b40898c1a832f054c4f081551376053c539812b0f6504b611b879c8133) (ReplayFast.packedGroup 6 0x1c3c70d477389ca23023aad16b0e7307f41674403805a100c27983e882d31d540b48d730e711d66216841c8eab386c0b48d730ea91d5e01d80068eab19b47d44739896217847d684bb0e723e9a37bc26b1791106e27884c7095505a670d81690e1e106c25886f71c491cee00c80c08def12ac2f0873a883712ec7e784e51f86005c0ab842d0dee1774919922f08360f4a103c0a7040d1ce600c873909551d4618882608e7b078c6b1437187e60dc239dc0190e732d9c06047378ae6145239ac6ef130508b600b8157017208b48fa4731a4a60c0c5eb89828e4f19b47e1416982d2386c0ab80170e1e1c9c2588d730ffa3e9a393c4b109763f0c00c842d0e2a350c7ab47158a8200ec8e0470f8cda38a220cc41909451be618782608dab140c337c02d07d10c36594842282d30c340b48f6d1f723f0c315c6830cd905a61ce85f3061a386c31581688cdb10b405c462b8c3619b425886d50c56055c44c87e71c3e005c135866e8deb0bfc1ca466d8c36182c00b81570d86473444c85dd017222343f392ed085a0eac68583f10c563e3c13586a50d46059c0b1832905b21be40d787df11a119661358643802e055c8e68899017222343f386a50c86059a0b4cf791efa1a0c30d842d002e177c5c7883d108620fc4438817111a19647c2875d060605a47b9826b0d4a1a8c39686ef0e4a1b94178829522d11966675872f0c961a940f1826b03be1db432c8f728c5310b425884ad018614bc08e91a700763d1230fcd0f11310c3630d86f50c3e3e047b681591f86005c216871518ca1bdc258803b0a5e0c347ab461f8dea0c0c30d84bb0e421d741ce85f30e4e05a400b81570976473405c91c30e1e09ac8b3866d052a187a0b4c75d062218a40b487248e4f005c25d8ceb1efa2e3c421883f102e47cc3148f7304d6459c250829509ba494a314d2510622086c314825c8e433d740ac8f690e2b10b42ee92ed075a0e9c0008abf07922b3237ac6f51f023db47e881590a7e1bdc2168fc28e2707f45c346f78bba46ac97691cd23e610744bf8c6c8deb1bdc37a471187e6328a37bc01702ae12ec37b91cd113202e48f984a30832343a387c42d1f1d1bde25d8f851efa14fc5c7842d107a31745d646f589763d747b881590de714fc8fa46db8f2a489c36bcc8522d51b560a98151017d19be0b381e30d5e077a30fc5df0cde187c37246b198f2077a336c4490bbe22642ee87e70f2a48cc0b383d303c613740ee81fd0cda45ac14a86ec8d5f0bc42d946a7852a1ba234bc4dd052a1bbc374468389621ff233fc1df0cfb1db418b466781d20302181c1f70605198622481fd0ced197e2ac80568cb30bfc1ca862d8552097a315c26104be0c1c17f862985520e5230dc1f10c2708340ee460d8f16128a2ddc039117116e60ad8b208b6b00e460945b382ae475a2d8c14d15ad0d062fc867c84a30d04128459982b6347205cc0170171163e2f78a888b1b008433f458b80ae184a2b6c2131439159e69088b68acb2a1c933455f84122832073c5f701cd03962fb80e48abb15c461c453d804e2e8a0e8c5ed0042136495741cf83a20e240e7453b880e333a29bc01911a514c65508b128a33053c4d44517842e2aba289c365188d0b6e01582da83770d6c0dd450d8a4a3492275c02d11d5130e303899a89830d9c67044858c0e341a240c2ef0ef10fde28f887c87bb125c3c843d986b62e421d7c5810f2d0e1e0158b4c867f161419f437587e60dce364861886e312ec1b7cbbb09ca28ea050c48d01410db619e857d0e8d0d1622d81ff18410c4e17f8cde85f3157c2df855c85e72d2c3f642db8c0a0b0c0d542d38576097a151c5770e89094618c82c90f2506ee39081978b421da20b4c3850b9e1d220a2c5c706fa17dc2fa876a825b477c0c7411b91061a92089c5f51579042e22491b081ef1d3436940f5850a0982079c5d90b9e0e5c21e40e78bce1bf431840e58bce1bf431940e39152196204ccaa30845015e0a781510216015c63e409789ca2f32030cd2d02aa05442138cc1085a01844028d3b1a45015e2ea838b02aa053c0a28151070a173c0a982a300ae025c07b80f513aa269404c8a010eea08dc24280e501e6193407184c30e560d1c3a38755140a23e447e88f50aca0c7c97988b510621cec34185190d2a182c3858a0281c703cc32680e502a2015c04b80f702aa053c07a89a5013228042428775122e05141c285cf0226046c0718c11117a039c44440e380ae025c07b80f5022603cc072815102aa053c4d280991402121411b877502a6275415185d5071605141c285cf071e182c07186c30eba1d1c6f48a050aca0c7c31f883310c2222412892f325421cec34a870b14060b6c30787d306ea27ac4f8834102d61f744f982b90399038e305811b02a2053c48b815313aa17541c583850b9e1c2450182db01c6039e2b28561140a039c4fd40e3822605440aa814f134a12143ba815313aa0514071411b82a205540a789a5090a08dc0a989d50baa0e2c2fa85fd0cd2199c38489ef13f2280c03687b281e7053c0a985c706fa03cc08d876b0db61b7406e411b82361a5407980e502a2015c04b80f702aa053c07a89a50132280424282370eea054c4ea82a3139a05141c285cf09861cac1a387471bd237c4502867b0aca0c7c39d8ddd11e223cc2fd85f911120f746c58dc30a1a))) (q (ReplayFast.packedGroup 6 0x5640ab8fd295130c040ef4a878a822dca541c2470145281637e8a04942f285c0ef4a79835a30ba192c265035a0c9236bc6d723a50d9e1b3876a8cb719e432d4a7793222f7a466c29d22dd03de29f80f7119a129253ac42f1e2127264e4897d1a3d042e2ee91f9021529ce1d28c6494e307040c0410b9136150401d810a94df00e47ab4a1189762842502c603140913b643c84ec8217137408592c48cbf0df42e78385062e197a536c03919ed1cce399816494d7078c0fe89dc8e7b06cc39e4a698b4e1da2504ca090dc5266e132899a94cb1bf4073863704922cba1ebc07707ae21d2530d1cd119603da52fcc871686380a52ec0351dd1295e01c80351da1293e37e86bc949b07d44384a4b8dfa1b8a4d3c159134d29262a28422948f1bf40c28a458d7a0db61b686b894870e5466f830903b105d65d981c1030605d40c043918722063a520cc190095281637486e3140a4b1243ecb4303ea21f251fc9d3042a159251ec6bf0d6e0ba4434499f82b2267a461d2ed2356230c1d44a3b84ca1afa51ac5df0a061ba2516c1530b9e0e140a8838b0baa136c62f4611886a079c3084a2b83ea285c5fe4a29802a3c02510c0171441118e2168a2488bf118c22f8514944f116489d4a25a5da46ac4618c6c935726ac12b441980024bb48fc8419075920f641e83ac944711648d84a2182ae319250fc7f1031d287621a80312429286e0ac815720ad286622c8a48833f15040cf4a1783ba0bc48e448cda3f2233250ac87510862842509d2ed23f228465cf83aa941f1cb435d4a098dd228161b08b04940700ec2a091a88f6700ec3d94a01885a22ba4ffc03b08a6347467849fd85c61c2a4fdc55716fd27e62298adf112d23e633d88f893ef0c2c0f049f589762302457c03b0a8222bc4f9c4bb025d27c64318c2693df11245fd49eb886a079c02449e98eba1caa4f0c0311e8927760d98af9170d197632e86ec93b700cc00349d9848a07ea4ebc7f1102a32524eac2450d2526ee7b385f11f35066e3ae8217033526c610b82da935b477c8b349ab81fa1f2440a49a983a605f24d3c6db113126969718baa933f00dc632499b8e5a1f8a4bfc1b30fca1fc439ec1650e7a2e1a32ec74b0cb9257e3ae867092770a740bd493393a6177c10a81910a7a2a7c41c492b8fce205c669465989761962491c3f31ca9246610a82da8c93069c0d582df03a9185e33d86168c2317748bd89df25da221c8e88c6d0c92184463147338e66192248bc2c3035123fe18881de8c1b150401d860c91f716fc2e5846891f3196c1798b8691eb177c3ae8b81195123ce10e81dc907b2eb441e48f1842e06aa477c1f71a61236e0f881de8e4f167c62141b189ba130a0b4c1b10e4e05a23c8c4fd07d11de60d98e268e4f1de43c8872691af047405e47798ef21c9a46ac5cb0af61cfa3c5c30704c60d740f0433585fe0cd40ef41b18f1606c2468c2e90e1521f60a8815500b503ee08880fa8e430fcc7134663866e0cd443e8383066e0cd4051805a8b2f47441788a8f02cd12fe15c81a4897b198c31d41b182d21c8446884b103623d8c7d68fa9002e055c256852f085a12f4618819f1e9912f60ab82651f621cbc3f181e303be0bc460e41b1896212ac26e826511ae05640d88d131eda005c4ef85dd1f8647448c992332356305c0b38af10076078c7e488d51ead06c646b84b111b606c400b81590956137413289df0bba4744919816702c60f440d683ed03c612c42568547073a17cc0ef81dd0eda0c0c188829300320e2417482210c761a1c21e840f00bd06c600b84bf097a056425884ad0a5e12ac26e826513be473444c85dd23a223943ca923302ce058c1e881e3035e06c41f7859691a7124421e459787a6077c0ee82f103fa45ac2cb8d1915e2234c7e648eb8e5e1c6a46dc159096212b429784ab09ba236c6188f45007606747b448db99d205642588f710bba48cc1e88af11ed20e7c7b588d303c6310246bc4b11eba3df400b815719d612b429784ab09ba099421689df0bba469c8e892330076059c5788f4703c63dfc46acc3111a71db400c861b03be0cb41ca82e704ee02f408e83168fc7059c3258733910e1f8a2cbc71d0e361cbc3b78597069a1ccc68484ae91a305a4393c7271c35233e13b83948e431de40b487210e4f1c9c13286431c5122fe8c784a0917b0d7402547219eca1c847b148b999ce2f2a45bc84f07a122d62e8887f887a1cfa43ec0630922016a43dc355072921862ef84ef0a4612aa41fc02b01d2033c0d481ab04760752155c02b05562c040d4481b86ae06aa400c75d0e451fee22889c88fdb054c0a880ba8fbf08f405147d584ae06b414a81a48fa70d943b447c38d0e123c31d47c1842e2bca3dfc7e7102e1e723dec2170ac905a63c581688f671504211479d82c606b45fc91668f370ae412f478b80321e162f093088e1f0adc12f4629842e069a0b4c1690e1e1e143c586288f3308f4110478b8f161e46258893a8f1b055c44c80170ead1e2e00b815709621e2c44c8d4d0f1a1d5c7a6478d82ae17749198b9309551e2e2588fab095635342ee84ad09ba3d5491991ab0a5e0f4401d839f084518a63c28f5d02b200643148f688f0b12c43c28157002e1e2c6a68f57007631923c5c157096212ec44c8d4d1e9e005c0ab87568f0b3db425d8f648ef338b425d8e248e1f) (q (ReplayFast.packedGroup 6 0x8ac114898f081e2432036c949014601140b689cd02ae056404a890d00da24c403482011012139c41080a705fe0c1c1ca82c7019e256416f81b7836e24e2067c2c702b6056414f40a7929205640518095121a01b449880690402201c41380a7029a01140f489cd02b625740678921059a0cfc4ca8771063e11b4163825107290b3619d81d884a3056c4a480a300da24c40ac8095121a01a41008807104e257406789211016029c0a681e905a225644ae833f132a1dc418f825108da254c16680a912290b464ae894901460254486806d126201a40b68d2703d205641b082b1132e3d1c7c280ef05a22672036c94901460254486806d03c1080e0b6815b02b20b1c1538bb280db028c022816d139a056c0ac830f05fe0c1c1ca8143058e0a9c2d6895912f60a7c036882310160802051c16d06a20d0c1a7899712ba24c41878946812b028c4a48159012a080a051c04503d2028c4a441e9a4a205b204ac949008a05b4928809501471934051898f092e1a3a051c64d0ca2194c4cb897b171a2c1204ac16d24a2029c459804503ba025405140cf81de0c7417e40958b9611d4248849712d6263c340863d0f2e2652022c90302da055c0ac822307060c6c4a48045121a092c1218247175a24e406781e912622ebc4a382d70b5a265c4bd867506a23dfc82f8d830406114c04a90c300364c420f4c16d175a25044a4815702b2051c1a78203100e025494f803d03d223fc1948327132a0b4619f8920819f0114486824b131e0c6c4a4837b02da19343288653132e25ec9288b04812b263c3ba894102ae201c053929f012a2484193846d03d207ac16882d9008e18fc4a9899312d6265435487ea812b25040ab81270b0616144ca8641065207aa022c31b12920e0c111816d02b2033c49c8241049225045d6898f012a24c4034834f040220343db87d1007a0104022892112d6160c093445d85a211b2067c1ad06362524111816d02ae056416b845d1eba07bc4a08bad012a24c467680ce88bb0c6c4a4816d00d224c452d809485af00ac15b81a2819f0d3c06782d70b62245204ac31b12920dec0b68c03128e050c4cb85870b5a16a423e897b1316025449040cf829a0564034834f04020b5c40680a7122a1f6c2368135059616544ac80cf13150c6e1bd816d041a08e422e831b132e23fc3b44781a0c641943a6905e86370dec22e8239047a08ec49c823f131e1dd4414814312620d4c486814d1282088c0ab815905ae24542d8831b12a60b443c0431b9282088c486835305ae24542d8831b0b360d4c0a6816d02ae01040f487ff253e2a2c9598131059603bc4ac825912b916c6190832712a60c6e054892085af05b40ab815b02b20b5c2d881b706420c6c3fa895312ba207412c8bb3853e2562414cce302d911760b688291a4e16b422e4829847a243411d8239041205b44148019117e23f6140817c917f055c0ac8e4a905316fc4a0838302da055c0ac81271242010477d8281162911f62df8383117e049a22ecbb312f5025623e822302ae056403683510caa080c406880b0f6e20a447e809508ba1d6c02084e5128207bc7b24bb382da339452d815702b208241068f5d08b2417a45fc5a9131605b442085af132e16b44bd890302ae056445f8bb30d96256415b80d1001e007400d882d1437286c82c48bf807a05b44e6815702b21dec15d86ed0bbe18142fe8b43117e3d7422d905e976707c40ac81dd041208347c1845921c12ebe1bd823d0486050c5d6c30f03b12dd62e081590b5e14642d48997131639c448186c30d8a1b2c4c9895916ea21546224a1b89ca286a5d2c40f1209163e2c78260974712ac00485ed0b992e7e1ae823f07291c4600b81570e212e4e4c1925924a60b8c2f4870a8b9b17349574b9193321af25c0c035085e108a5bdc53f0e2d2dce44d92610f6517361e285cd09592c3e95783c10a362c3a5b6c401176a18c25b3c1fd14b52ca611c8b2892eb0a444ba4a658bee2992511c039144505a601e816893f300e44fc45b1846616c21a0c02d06812be62f58af8969b179c62c4aa18bce2a824c8c01f132123c630088f0880717e420146d58c061b52298ccb70a61079601581e4966b0b940e54b29821e0d8c1104b2185ce0a4a58fc129021d2c4e00c8f3e96130e648d14325830a0c940c04b03842e18040d34b01841a0e5243ec01b10f928fe2498bbe9267009c49941758bd605d250ac02f147d071601385fb0389000e2a080028f7f00bc00b84bb04d61efc50a4af9801600340ba4697897609ac35184a10d2e459a353c4dd0d4d2b9e1cc861c95af00bc8f14a7988a20f3a36dc29d0db5196e32d8a7890934aac42483ce958313945604ad587ba02221b7c3f306dd2b36425884f23862a463ca8b30872313941c84a79a30245cc1e78a790319274e25d8a90838b274c10a88390a7a077418581c514712b0600b8bfe8db71b6c42744198bba10646324003800600048fa83a5234d22fe82b8d6f16863c2a1c8c8bf094221b443a9173102e2f24132824f072122fe27288bf23a52abe28d86e8938f14fc4e347198ede1dc438c4aa38c6e092434749c7938e2e3a4edc01513b505d62fd817495431bf435b4a9f835a068a539c541007647d453991a68e7b1e5439e497989ca11444bc4a9d88a205c254dc4e518292a668b991d10e792a563a68716951b) (ReplayFast.packedGroup 6 0x140ac892f044e249c49a90e31fe211ec07e87c911ce1c6c31f83290f5e09cc0f54235926e26145c4806f0f32253a118c1b9117d08a615d86ec841b1ff427f82bb0f1e0b4a026c04d1a4108160b68307139a0b941898a508373022c0b68095060e0c3c4e681b902860adc10a809103ba15ac38741b982da025418382ff139a06e4101c209072a0a94015827b04bd06e60b68095060e0bfc4e682b70056036416b82eb0461022e0b680450b4616740b081b9012a01142cf85a10b46167404585c102da0c4418382ff139a0774101839506260834114420382da080c0dec2a704bd06e604a80450b3e16842d1859d0116170c0eb8205037a09140dc868e840b02540eb816d0406097c022859f0b42168c2ce808b060e0bfc4e68a7b054a0e54121820484070254022859f0b42168c2ce808b0b8605b418382ff139a096411a81d70ad608dc53d8517034a17ec34586c1040508de0b689cd037a0914467423582da09dc04a80450b3e16842d1859d011617040b68311060e0bfc4e6839503ba0c4c1068209045106f60ab81590cea252c82f408b82da0a040b6830705fe27340ac825f046a2c5416f83950476091c124808b120a19d44a581bd1efd08d62e1816d060e0bfc4e6815903ae07bc0fa839500da27940dc82a905c62efc4a590e11e26435c219897312de1b144b4423194722d1a036c16d060e0bfc4e6855f072a0a944e6816d05fe0c1c12f827500d908a60ab81591eba417c0b68221071208fc11e82270452261412882d305761b9c37682850bee1c2a114c15702b2417c22d806b20ae244c3bd8250844f24dc497864f126902560f0809502da086c10689cd046208dc1ca409583c208d4114816d044e02541104227844e078215ac85b1152315a150c04b11fd0a7e19e8d3084e305b413a82a5014508d60f0823504e205b44e6829f19be009413d429f866a05b213dc2a705ce0362138c26102d909460ab81590f0108d60f0823502da27341288cd919bd09b619a825a84a305b411bc33504c108d60f08363008a168c0b689cd187a077c118804b0df108c666c816c845318e40b642278472077a102c2450405013e121804f03f5080e0ab859f0b4219d4482894b1ed506e633b86750bea1a4a0dbd0bd0e5e42d2036c55f07290116036804512061eea0adc1d7162901b6036804502da27340ab8159040608a4183831102b6087418981b70552418a0adc16d00da0aec4a4816d00da08a412c895306220c1c17f8203008a019c4e6815702b2418c0db864d03ba056c1ca824313460354420898b0726286a0adc15702b6056416382e305be264c49c8227040a2024273927b03721bc41384229840601b4022816d02ae0564688905f04620d741b082b503d208a2118c16d04c208c403689cd05ba012c0ef4231808a34440ab8159040601b40b69251036e0aec831422f86321172101c16d056e01b20dbc6c302b2055c832905f0eca080a036c06d036d08a6831906504071d344cb406d840601b4022816d139a0cd466f40a7860e0782036c06d008a029c172816d139a07841838a50814f25644a4834900ce05b40ab815b02b224e411382cb04022024273882103720a84048827702da0a14361860b02ae056438290610de2264a048c027034501b60b68281036d01160b6809100da011413d80a6808b02440b6828100da028c02289cd02da0c1c1ca809100da09d40dbc25f02d901b6022806d06ba27340b680910256064e153839482570bfc4c040a785fe096a051c25b02d902460b6815702b202447ae80a3056e064a051c15702b202447ae80a3008a05b44e682b70056029c06c82ff072a033e173825e812305b409582b70256028c048806d008a05b44e6815702b625640c989310696029c17f81d7072a250416380cf1046207c3fc928f036e254c190826c836f0b1c0ab815905ca06da0c9c0a3008a05b44e6819304b6080c13e8394840709dc0b6419382da028c4ac806d042e01144e68157061e0bfc5b78c3d128e0e5401583871316170c2d6899701be1a444bd86cb05de263c373864f213904ae051806d008a05b44e682210c9a04ac498819312b208a41ca80a7061e2dbc61e8947131616b44cb897b069a1b2c101875b104a2402114c16d05fe064c0ef816d05fe25741c0895902ae056469f8d3d0146024403689cd00964a2c4a94193814601b4022822102da2734114839505fe4afc0c94229854e05b20c9c10d00da05b461e82bb16e904ae051804502da27340948d27151a04ac0c982a7072a0bfc4ae80ef12420cdc130419382da055c0ac8d3f1a7a028c048806d008a27344ac80a705fe0c440eb839512820b1c067881d08da0c84194832712a6265449082790b0a1d12053c26302d9028e036816d060e02561ae8262812301b4022815702b2028c4868237131e029c04883630426086c4988f5d00d62cbc4bd409181462434119893900da08bc4a081d7014e0254022816d139a055c0ac856b072a07dc12d81931eba024477d409582da0b9404a40a780da028c486822f1282075c119893902da05ac04a80a3121a08bc4a08233127205ac0f9806d03ae08dc4c7816d139a2e7c12e40a3808a103c4c78231046a250449c80a303ea027a051c06d03ae05b44e680a30326084c2b5825a814701b40eb804502da072c409809585be096a036c94900da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c14887ec80df05540a7806e854300145aa429f800a4852141cc23194109ee59e865517e901be52c827b136a01bc4d7427b82aa053c4df427589a6135c28a4273800a1ad2138c02d13a109be176825d8482074a128c525133106660cc825e849710bc41e42498a4e0372122c52f0f7108fe30284be846b1c244348525095508c60d4823b035508ae4408614844f147c46841c18382215a052c247014905be7bf84511eed05ae0b5816f0d7d088e1af80de840b1da491a876684070b24127826e840307ac8a08545203507ae2a0853f204d07a6496800e837b4bd437d40f98a8203e20dcc3f5143d06de141858e83270b7443d417f85ba23fc45e925082db231c8b9918109ca0a743688bba82af0aa413b825e824f0b0c51b40a7817603042bf81268147139449d40958bf2179202fc25f04c2060c0c282a7056628e2023c21b1601011602285410a8a448a022d0190a7e4032002c047008a0014297816d06221cac4e6805f012a09741b081df167e078204ac04503d2017c02280050a5e05b4188872b139a0d9415040918622499202fc04502da0c4466c404782da0114002852f06220a7c394404582da273402f817f04be098c1838045012a05b40bf8263060e0bfc12f805f139a0824467404582da05fc131830705fe029c02f89cd04060114023816d02ae00140ac852f10821374048805f0c0e1804051819300a605fc13183070c0a1d940538ba51295064e0ab8f451ee233447b1417f82da0adc02f415b8c022ba4338415982b23f9429f8fd882b3151494840a780be05b415b816d008e017c04881590b52029c10982090056037c0b689cd0e1e098c17386f4814f05b4023805f012205642e18519014e055c00280450146251c4a5802b05ae06ac12485fb0d21056604e8142814f014c53f85ad187a499a048c05f012205b2051d09f0a8a3f7a048c839056e0244387409d860e4a12048c215040a024204ac1a50ad6077202fc047008a00140ab8159151a15148324047800a14bc0b689cd1a4e011c04a805f06be02740258ce2813b296c0b6409582da09dc023c16d061e0014297810d1a4e273412d835f14b6077c11c833b032501160b68ce5008a05b413a8047012a0b7c58a4095808a05b4036c27504bd011e0228381008e02540fa812702da09d412f82e1003e02ea023c06d04e101160b689cd008a027402382ff060e0e542af8747000a14bc0ac857d014d011e02280470145029e256808a814726043a1409d99ca05b2022c16d19ca011202fc16d000a14bc693830f139a096c52d81df06c6012a022c04502da27340ef81e1130207bc02f8394808b0274022816d060e273417f83950abe001429781590116028627c8840813b05b44e6804705fe0c1c0db404783c205b4141826102da011c4e682ff03ae0e5411d817e808f0c1c1ae88c4808b05b44e6804503de07cc1ca8307008e017e1ae82810145011e053816c808b05b4095804502da27342af8395060e299a022c0050a5e27340ac80450116210425680950a361454023849100be201422080230be20564002808b073627345a2800e80bf05b44e68127046a0a04932825f060e14cc11d8a50808f02540b68047024e006c140926500be097c04e8532808f00140ac83b9008e437478c86410866125c1114095800a14bc0ac8b690115011e0ac85451fde3ba439780468117022c86685451fd5022e29f85411fed0116002815921ce15147f9400582da27340ac8045012a0c3c17f83070622022c11881eb047e34bc0dc800502b602841ca81ef037a080478a90d9217210d4320824b04450806118816d012a0c1c17f89cd014206de1ca81ef036d06f6118816d012a0c1c17f89cd01420e540f78311008a0a8c0dbcb4702fd0286050823082b707ac62188c8814305b413a81bc800b05b404a831105fe011434a82a3061e08fc697808b03d6001411380a10c8210cc1ee8222808f24944b88047128902860028227046201140b68095061e0c4404581eb05fe1a54151823f1a5e0c1c4e681ef072a09d462188c904be0284171895513121a6c4d040a182da09d40ac81b7086a254434c896f003e0bbc05d4005846201140b68095061e0c440ad82ff0d2a0a8c11f8d2f060e0bc44e6800502b233246658ee91e323c44475872f11ce237449287c9114203f412281e303ae07bc323894d072a0d3c11582c704ea2554191879310160804033806901422442122c04502da025418783110116056c0f5864103ba122c3328c3e847f05b411889cd03ea006c1408b43046f07740be825f0bd63022113c1591cd5088e49e8909123907ae2ba855a82b708c40b68095060e0bfc4e681eb072a09d412f82df02b605b404a830705fe27340f58395008a0c3c118827504be0b840ee81f51a5e02ec00f823083d708c40f7861304a205b404a8307061e022c12281430462157c0f78223008a08dc1ec831105fe0bc40ac823b047e08f40bf81eb054608d4697822721c6435c86f8b331e2508d600d88fc844f0a8c0ac8d2f04e608d4113893f1216111448f80411e2109ce0ac8f851f023df45998ed084a328341184245846207bc10581dc846f05b404a8231060e0bfc4e68245072a07bc11b831303b9091613a862c846f02540b6830f06220c1c0458143008a083417c417f850617bc0bf422780d6193c48741eb82ae) (ReplayFast.packedGroup 6 0x782151caad04b10a0e0dc8c9084b30f44427846d007e282c63e4085829e054c0128c2b010908ce01f8a0b18fa054c0a7803f0baa171c0e6849b18c20a540f28c87196a13945dd884b109e47cc3ca8c1522d6495c65c41cd807e282c0a781530d860aec06e826309ba0c440e6884b23e631f43298c151971073601f814f0576054c5b580dc807f00fc645414588b22a1a08ac54100c103be12c87ec80d305540a789b7165a01a45314087a3e60c6a042c02502aa053c4d1861f010d01be00b816280c31a2c252403f80c213ac01f8c988087129c06e403f839a0184275806f00860a8c0128283029e054c01f84dd01ba0a54042880f11d2459a042d181079e01962298c74807f17642ea81cd00c213ac03784090b8e0a8c012846b00560e2c1c781d3050601940428155029e05440a983d10cca212c8e1814509fe037456789c117b628cc5408295046600fc08a80ef04ad0516151802b00c2010c032824d0716053c0a8837d02a60512223c3cf058f460416842a380c2010c032814f02a2054c306404380c20a8c032404182aa05440218a31137a0104585406f80c2019403782a3829e054c00480d9197a129c14a8011010a054405f826503d30b34517406f80ca01840a7815102a601bc30640ad8bd629c2037c06500c2053c0a8815300de00ac030824d07160df416287fd0bee0e6c126838b070a13443f680ad05250516162806f8bba0372032c061073609341c2837d00ae185418b806f058e01940f481450e460e142e782a283d30e2c1c285e5163a07a2163c061108213fc1cd85c7070a173c1c7837d005617ec2f28b1d0bd62dfc987876b03f62b82037c06109d6073414185d90baa102402b884109fe0b1c1cd85c708d6111c015806f02aa05442ec85cf03ae003c61d803d008610fc3238c74888f018402b884109fe0b1c27585c70bb211ac0e68283095a12c426e8151071e01941e88845109e464c3ca806f03fa075c4b684470756005463744479b5e2b746b342c7849a0e2c0aa814f06fa054c01289cb17310a8e3dc874880df0a0c2ec85d5081201ba0f4c5eb058d073603081b982a2054c26789c4818f133c3fe406580c209341c5814f06fa054c0048cbd01b213fc1624061993e018412681b9001201941c583850fda1a042f8829280cb06e4063806100ca0f1c0068009049a17542ec85e50bee10441c5815502a20e142e787ed0d020a4c5698805088506e6030824d0372008434041b9937212c43f682650d2101860dc806081e300cc166406180c2031c07883970bee1f5a078c0650bb20f1c03085d508220742063c24d00ca0f1c2ea85c7029e054c0634061849a01941e385d50b8e053c0a98061018f1284630406180ca0f1c2ea85c70bb20e3c1be82a308120184004800d0056009414180c724b211c4110806f80de31d2063c24d078e17641c785ef0d26197c2e3815502a20e142ec85cf071e0df421e846b00ba32a40fd80c680c317642ea8065078e0a8c20486950716053c1c7815301b2036c16186d900c217842f781cd0d260a0c007815502a605441c285d90b9e0e3c61d803d088e07ec0218bd513c62f4c565860f10ed01860a78153049a197c06c80db0dbe1b842ec85d500ca0f1c15184090b8e05442e785570bca1c8c0058c0b050607a44b0891b12c603c403042a3829e054c28980d905861bf42fb85e700ca0f1c2ea838b0bb20e3c20586370546072a289c5f70bce00342f244a18baa171c1c5814f06fa054c28282c50056036a032c6b5193e09340a78153193200b403280d901b6190414a84dd0a2612c42508875102e095c17886508a27181c1cc82a3049a171c0a781510bb20e3c0a980bd017e00841329167102a47e4252852f0212197c2f285e70d6626cc32485130e451ad664f824d02a2054c3408021017a1fb425882650d221aa60168c988d23053c0a980d901b60a5426e89768d17001c43a46818baa173c26d815102a602f400f8a2c8cbf171c32f4665800e22da329ccb509fe327a328c5c7029e05442e78057020e155a31cc14f02a618e2327c4330591191e0aa814f137a29f40358bd08c8300bc0a781530a06036a31fd217063d18e615d80d885070a0c64843db87b618b6465831a8c3f07f45914615829e05440844613879e001c427461188a60f3a306c0db0bbb129c05e41b98b8e053c0a885cf0212041c18a8554800b00140dc43f5800a0fd20cec005033916d600287728b63001437545a9800a27d220cc0050831168600289da8b1f00145304587800a187a085c0050215161600286f28a670014539419f800a067a28fc005240d145e0028a2289cf001450e44d3800a27fa25fc0050c2111f600289a488f700148c4446d800a347222ec0050e291116002860c881f00143ab43dd800a1f3a1ecc00518810ee60028b5687270014632435f800a16d21a8c00514d90d3e00291f4869b0014662434b800a46c2108c00504210d0e00288c0816700140594079800a01e219fc00517150cd6002895a8653001455f4327800a1e0a191c0050efd0c7e0028786863b001444c431b800a473217ec00513bd0bbe002917a85b300142ee42d1800a48da166c005245d001e0028006859700145ce4105800a0412164c005234d0a9e2e3837d062249442f2872504c619a415342c785261fb2154c31119710a9e36e876a8547)) (q (ReplayFast.packedGroup 6 0xffc2d283c08f2f0e5c01080c10196097a3c9c6f118a60b423c8c459085e4b6a30ac2dd0c2a07823c7c54505911e1e00f89910306061412082a88f07181c5b04781803e25d23bfc2eb03a51dce5a0804703b919be08c8a6b059d0f0601083c1255e121c13a4413805a19bc06d80eb81d6104a313c62708411dae0d6806e814b268c052808c866f38ec1f98e3e852712ac015883f018202f460c833705251d9621a81e70fc51d6e2ef84ff0dd11d5e3fe8ea08e8b034c08740b59862154c18a80b502191d0e1c1838905251cde18a8d108e6710b423e473188a2111a394c45106511c9e0d9806e8e470fcc74b428389fe0a0c3fe42a189fa0a8238dc45306691c5610482a88e1f10e429b45498a922da2351c6a311060bf2382c4cf18611bd68878f988543210401682a08de70adc93346eba5ba05fc37c40c9865a0d54064451d8a3a0c32370c35507bd06de0db8ba88dbf34cc16746dd865e0c2c15446d18a1e0e7c94d4407880e1fda362c025261d188631085e48d8312742c482f68d6b123c18646b3865a0d5c15446ab8a7e0b22354c01303ce10cc33d87328d331a7438d440983de10240be4693858e2eea2acc4cd0ab1029624680a48d2300cc4f0468b802a3802340c13f026e020c0f08af3062d199666e831a8cbf17fc4174653a1be09ac85546478c8e3982328c13701b1191e737826b1c95190e73a83f31ced0c6672889231c9d080e18c82028c830b448c08587082e0f3a111c4270669050e111814285ab005c5c741bd85aa222c34c81bc8c7310bc877462585e21ca22c6c021099e163230fcbe50df20c3c52d82770c2b077c1ae804a898b167c416445f8c0e130c67e859f06190dd62cf8573098a117c186837515fd183e012813701b518360168790880717e4016882f0f9a13f41a084030b3e175c67e85490619177616185030c0612140178b610bba108431786e88bbb14a437442b588b20ad421240e38cf6038c16845db9d6a39541358e7a8bb3121c20283c08baf12ac39388408bab0e0417280a68ba714fc1a545cf88a633ba2e6c3f3074d171e01c8453154916362c684aa8b8b48a40c6405f84c6097c944832d055100fe01f805e836f00fc0db458d807e17322b5c03f1481011e01f80468acb00fc5874275807e09d22acc03f174505fe01f817e832700fc0c94557807e2be228ac03f14ed05d601f81748a2700fc3de4505807e290a22fc03f08bd13ae01f8730862700fc18944bd807e2fca250c03f19bd11c601f8bd8887f00fc5284409807e2d1a1efc03f14710eee01f8b44872b00fc2b2404b807e012a1c7c03f0b190d0601f8340871700fc2ed4385807e175a1bec03f0ba50dd601f85c4868b00fc2b5430d807e1452154c03f07290a9e62e84bb06190a8e01c8006854300fc2ef92c50b3e33f425588610e6d0a0e2ef802b058606a4374862505da1aac292870a813314fc04c413d827a30a212cc3ad0467464c17e420d8a820b220f2c45325b507362fc8abc837311449214177872e47b20b9c3f30541055626e82ca82a7134414286be829f14fc0a74151802a0a7a0a7c63f084503ce142875081df06cc1ba40d78fce0c72035c3ed0f610196216833e80af00d445240418622098a01fc03f1416053c0a980410576083431c827101ba098c64f80251932137463e831118ea32e42a1845324350106077803f14160194188805704c60a5403580d724a201040fe8cbe81af171c2e7839b0aad010601f81e50622098447f881303c6494413280ef070a173c1c7837d001e00941108041194202146418179193a1d2415340858366052a020c03f03ca0c4413088ff1026494402083ed0baa0e2c42a8707097a2df2035c0ef00ca00fc1888263052a0984132801111fe49440f1817703fa330c6414065807e282c2e385cf00ca32f465c806b0ab202143f6406b82a6053c01f80db004a31d40168c99196a282c63e81551082327c2a18ac509ca2a5c03589ce80cb00fc2ea85c700ca002401680d70a0a097c042c265007e05440a98a07017a06e41428c8309621024648406589ba019401f85d502a2173c0a98c6f00324c3c3f680bd072e0e6c14284da80cb053c0a980d9007a0a54077803f070a0e3c032916b03fa281c0b9406581de00fc50587f1246647e463e8cb9182a327c2758c99010a01941e940ef807e07946434085829e054c0424069806e0b32020c06900820064079404180d2326403481cd007e282c0a7815309d600b406d84dd01de0104656803f141631f464f80610a5e150c15480568083053c0a9802d01b613ac1cc81550bb2173c62489a307aa0f7c61d865103ae01042f283bb087d03be0a9814f007e00b406c84eb1416171c2e7855701de015a0e6c011039a03cc6378013190503ce0aa815100ba03cc354800e839b281c01f4069807e17542e3814f02a60734034829518c208cc12c8a071905096600b8282846708cc0a7815300d20a5406e84dd04b108ce0a7815300d20a5406c802518e901a611983c7007e07942ea814f0bb2054c64f839b08e20a8c06e84dd190e0f441a2884f19561e548b581fd00d21044089840a88e300fc0f2814f02a631d46438085804a31a404242a3807e0a8c26e8cbd095612c450381b90fda13446418c9104ca1026658864319490a8e01f81e507a2213c3ca82a30012321c8b581fd01de) (q (ReplayFast.packedGroup 6 0x1b3a02fc02f0462017c60c825e8d5b1d7492992590d5a1b92464c29d13ad1b5e14e86d6842306a40d581ad03fa0842462c0131c09230601d8f46917f0bac60f42a385460c72108c34d12ae0842096c29d025922f62a085169173004c76a473d8fce1cf245bc29d036604b60968ab8916714fc2cd4631954618c2073c42d171e0ea425883ed01cd0d86377863a832f1bf43db86e906c2065a3cdc03903fe28623bec79b05721df22b7c6890add148e16191d488bf15cc291845e88171bf42f385f701ca18dc249840a915b00845ad45cd87e617345f783d08d5b1ab411340a5804a02920c9c37b0325173e25d85ce8ac3141c2b0420d80760832452c3971725135626a8b908f1f00ec3c7471b80721c6a406c03910191d9600a87648fc707cc3f147a780721e9a204c38908110ad601c82b4827b170c09e44eb8c3613aa08bc32b022d03e601d80f88f2f00ec524451589b21e5a22fc02f08bd0d4e00f8514826b0d4c09a405b8032016a35cc5e70d71083e013820e8d17005c3454899802e0eaa0adc20902b521862f38a4e8dc30b7c370471f88ca21822d7c3330e3d0d9e2d78366911f005c45c45158abe145240dc6fd0bce1adc19c8a4e8b4f1ba42d386e48acb17e42b2414f886600d40a7476d847a1db411045a58b4a169c33b459b810e1292245c48b0ced04d62cd813486af1d241ab46c18e82206a2b0c5610d8115762178edc89db164427641178aba15c408b40ab8156041a418c2cd191913b628483c908f20d96276883086af0d941ab87248c8b393c74581b31cc5039e550864501cd1fb659282d882e700540b941bb85762f8427f81bb0fd9222e2288adf15e11fb612f884109561fb437685f70a1905fe0bf875090f700b467e48498a820d4215fc6d50bf200b416189170c5e2122156c2bf055a0aa243cc27904fe0aa243bc3ed042121ce97691f9142121a621682a690cf0a448dd486180522f7212dc30f04b5217601a842f0669069e0178607034d05d6015817480b7047402d48498a06180c374456587fe1592088c7a1232601241d68111243d206e182872486ab00342f18355103520f63b78bb08da311fc2b486d08a1f15a4287887310ce223a416ce6d03663aca1bfc459069508be3b7834706fe08ba38fc71f128520a601582b70efa097a413c03505911fb613186e90dce17f40dd43c183fe0d321bac77b0a06180c3f687fd05421f341ba83c08efb1df41314825899e12a2411c4cd095909be14888710f0209bc35e482180720cfa1adc6e90dca0d6c534477d846206ac60c86b2894f17a42c64103823a1df205fc4a7020602fa1efc0210be20a041ef825e903f17b42c6481d8bbe1af2273c01509cd204e16c845b169d176639691f323861d7440087250a5e0bc445684a28acb17a41f483e70bb217a42b243c1805a148c2018420829b00bc0a3c5e9078103e60a4814701f101ce0a6814700e649741e947b5804a211a30bc02109ae03022bfc4530ba512f601691e288e30a1416944478afe136a144c28504bd09ee25d8584843f13945a883d319de1a6c42e41c18a5e27e2056c0110456005c0568e53002e02b40e0821f00221a2c015800f0bc6306411881ab04f609f62998e3284f71acc08e8193020e0aa409b86628383005c056827b1c9a087c132801119fe394414a802b0586003c72e839b1ca6459c2728533101e38cc8c08ac9038109ee00b80ad043e09f413b868b013a0aa40f88afa843f005c0568011043e38cc015800f073614cc729421f8022087c115c02b17c5087e00b80ad1ca6005c056868b1a9a12c40088cff1ca2070410f8017015a00041948e56843f114c2288e1b1a0639620e0c017015a004467f8e511cba1394677844908a6114470d8e59043e31320dfc545033906962ce855a83271acc1b18106824b0fcc22340ad802a04940568e0907322b5a056c0ad032617ac23887b50979064e00a81250382384c056827b1c2a383c0f983c70abe0e740088e0d081a0fcc37881bf0326384417e867b0455064e7098e151c1a1bc410b86010a6214640f081a51bfa027c0c989c304a3094438141bf87e6005409280ad1c1e07cc2af81ad037e08441548e11032b18042db40ad802a049400880ad1c1e38341f98ae11c2207740fe8215032a37f213dc55f002a004470782db03fa085c10982151c2214546fe85eb1c1a0fcc0ca41c1802a049400885ef10e20a443c082890f0e26440e081ad042616dc70683f3073a0f1c2068e0f0abe18043f18e110d1a19ec13d86168b6f084c15e41258b6e07d4092480d885a1c6a092c0110249065622d8848824b157c10982150a2a25b42f08125001e0aa40ca890690170fcc5dd43a5874a0d3a404cc4d13de3332403c39b17d50a9622c834c80db0a94036422388a600e411183c48fff174494b47f9807248cc8d582cd002216ea3fac039155519ae094866a8fdb00243f5c60309f6210425592c519fa167c2b9852306190cb6196819289d320c443c84e88fc707bc5c682a88e0f14a438347db84761f5e1c4837b087d15962d285648fa31bf42f385f714120f5453246b98dfa293c2be86b88aaf17ac2ab92748f9f0e6404a43df86aa06140c182df07bd1ef62928aae8f6f17dc525420f841e068a3d7c5fd12bd1e6618d88e511d50c46188861584c21854131406b896201aa1e0cad11622) (ReplayFast.packedGroup 6 0x14541288e49063a14fc1688795118e073c71d8e45136a38fc27281b30d8e1b32128ce33093e022c27784c909360be428a80211c920c7429f87e7039e391471f89d10de206cc009816315ea0994128455b8d562b0c2c2449f899213bc04581cd1c9214fc18d91f31c76008427287ed15c6127a264c08b09de132471e84f18f3e00842679249095613c427c855b0b961d3c20883be8993129c71e41a5899a23dc41184c9034913be2778e468c7b014414a804089df13bc719808b11c20c4432081b30c7a04b471b46fba3860c6a320d03912f63ffa31ed03912de4012277cabd01150f2657b816282ff13bc47b408b811638e2051c74d08a22a5432b863d0839022e0bf89af01163f8c05183c9204913ee1f9864087934144821829985b246ac18d91f305fa464c29f842d0eb231b41e48c888147005c828853f05b246ac5c08ef7003224245848f58811705fc4d7849b01463fdc04588b31fd20b648d58b811dd200645848f47007206747f740a3938205fc4d789c505320fc481e902703660fcc272890b014605ec82784fb20110a6614c83f1916638ea14cd02709ca34e469b860b05a21a4c8c088c707e20fbc1e98af1089e411433684bb096e413c55988890bce1bbc46c895105321bea4e2c17f135e273472443e9938a0fa24e8c3990d974c4c6ff46c78d8e1b2c57a8b3715d5273e21780351449273629f82d923562e046ff8e410032067458480391c31271626e8c889387147c72249c182fe26bc24d8fe502b227047eb88b389ca22ca4e0cfdd085a067441380391dce24947a249bf87e6005c320c64108f926f618e87e70e4e09ac27e8d17209918361f6860c937310b40f249b78366014414e8e36936b068471f49af9c7a26bc71949b3a61e3bca4d7c2d923560bf48c98017135e00e460b8e40935f26641cd89ad9c321b146ff49a5863a0b448b98e37053a205c722916b04d607f4285916881df22147ff80ef1ff526860d9899d852a01420edcb7103b5266e1cc9312933310bc4138c0d0171265e0d0903482e710bc01a8172930b2604820422d897608b24c0c4bb083105fe7238e35130a05fc4c04985930a391a4cac733208526164c28e3493273f547ed8fd7131f13941ee498b8e6640aa44cc3f3113225fa4c4d01d20463fec1358726930b01044c0c2d122e625d671b829d12e925a64b4831a92f709ac4bbc29d0b7125d68b581fd0a1647124b9c9631ff125c69878eec92df0a744b5c1b300a10546217815092d3470c55c4963853a01424afc1d5117e037e06c8b6f01bd247e2728021123d2576272891e8f071d8437241278c0a06b409341b18c0a049a0d3c1a70f0607f414a80b30b1e11240d843df87be49921ffc3ff0da9256e57e8bba80d7008c2f88acd00d50e4601184d9018101ae01185f1072201ac5dd4565805a15924acc45b03fe17124abc7e511c525561cc84bc8a5b180c281802d04e2108429686e892a710d412c42838c0a0e6c14185e4807f007c01f4951a30245cc1e88c5b031d1a8e37786a2929f179c54244fb852a0a22277c4fb09ee13bc2f684cd09920fec186403f850200fa0dbc01f036d1f3e2f387ce929b2bc422891ca92970b0c47846e388b20ca2292c5fd0eba260c29286e280c325f4030494987e6241a4a3c53f104d14762ce851c928b114442e49419c1e10bc746493f969e0b6249ec4531eb113a621584e8927714fc2a28ffc92730994088493789761a8a49ac29d135a45aa371c6e313fa1bb20a1cea50366394a06dc14301b524c617d82548f3f13f43ef41358f3e04d2497c5f110f922ee2f88c36903b00ac0bb47098d6e1c241c082e917ed1ade40e892f0d6d1f7e26784aa876b00941da45758aea15ec25443af89221f7a19cc3af0e8e0ce445d492f86721d1a496c43f03ba2bcc1bd81fa8d6b177c2c64577803a4632264c5ed147a15dc411443b803a17b42668b6308761ad4957443b899210ea1fdc3fb255e0ef40048487163103ee0178176818703ec061492787fe0742492c0191611248e69981e0924317e458e45478a8e2da248fc343156e1a4a1c2c5f10b19028618683850141237643188dc8e2b0b3c56c871488bf181c255845f1081247600a8dfc9237005c51449178bd621f248ac2330751244e70380131c9d1eae00b8e5289831a2c1d443f78bfa1302171c3f705c61c1c1f4457190c2266c550451b885a192a0a4c1490ae22d7a124c51b0491016619d80590dbe1eaa488c2a11509225e27288968c47188c59346b3a17a14fc85842198416086402586b303bd1d9e01d80391d9916ae2d58766846b134411a490f84120bfc15440e38e9a038a113c2270dc9117e017845e921b078c008816480df0bf418e91d10f2a01bc57b818e921712ec5604899a4664bb444c83d0921300e4166489989ba2fb444c49078072114c3094905803e1e12240c271090228d22d7c4dd1a2d08d625685e704c216bc11a48ed85aa10b447649038736187228ac2850a2924061878d1091ff139416c91f918291eb63d68b83258923f6229817091eb00842678222838313740e048e9893a107a473c03906be2fbc14f46d99d7a179c75842358956097c35d82e30db208d21d3c42d05b24bb41d348dd9086305a468c0250119233e173804a89d316441e4850909d1033e17080ce8ba317b42f488f50ba22292316c6f10c5a)))) (q (q (ReplayFast.packedGroup 6 0x3f5c4068f4488bf114c409832d96ba0d2a190c2cb16ba08a2020c2b90081017e045805f065a40347ec9029002e0c844c5901a864300bc8158a1506410f8601c86e287ab0c6c18e91c30fce1e721e5c42f13650ea69878ecc865b017c0458a85126617cc7198911065a3d2c8058245848a0412196c017065a22241f0432da06a407c4a48f52850b00e45104235850a08d202fce3d00be022c1cd832d20164044015838707520b8c80943a980560b648d5845100ae25c2196c05f011638ec16c91ab1c8210b40f2832d0a623862196ce410736390c228805713590b8e10b8629052f065421f405f865a38cc045802f00be40c48069033205610b4289902d05b24bb45128c6d00720fb47a78485052e064202fc08b1c66017c80b801720861fb40178399006a4c3c77b405f80be38e20f6c5af0b1d017e045802f07320cb471987cf00be07b41718513208e412c801872f04d61d941e542e38a2640fa0f6c7cf00be005c16c831d25da1f9c0f6842d0c1a0ea20f6d045208240040d3826b0ed5017e017839900be117c14a82e30f5a035426e8481095e40fc0f680391eaa24cc53d8b6d07aa18c2257c02f0732085c31486210ce112062c78999261e3be21e5d30f1de90d2646f82d0865b022c19683491c660cb471c808b002e07141e5842d07c2239c70c43e19e9a00e43f643cb85463d4a1a4d00d203640ac1a4845308a23d3c298902c869307147a7803906510cb6719808b005e0d04806902b038a0c867a7803905eb118c16c429789ba0a542c7427188a2174a112c2d507961a920f6c0170fd9022e0458e3481cf228407340c9872e17b492c408b864207b4264863d011603247198e3f063647cc17e91d105a245cc0d98e3b031e06341a48e371c920a5c2c28c890a0e138c63f8c7b1c8a09ac2d983e10972058c17a8225095e09c400084770ba503260f680c91c6638fc17e91d103660e5c72088e30d95022e064808b065a1204719857103660b4471d8641a2e646043ae818f031a0a540fe925313de19da2b8c1b305fa474472088e31c8638ec6ff845107821ed470c448183da38fa196c0c9011618f40f6839709020cb492c4481811603241cb81ed099218f42408e33036639042b88e4289033f6c81c8fff04d616e414a84810bc918f647080c88c57126c7eb8fe502b23f7c228858504e61cc42588427165515c643b86d48993022c19081ed019238cc71f851509920b448b98e49136a14fc14a815704c6190458644c9836618f2190c3211c7911c6297810486430324063808a84ff07fc56d427185fa474429f86ab04e600042258163035e31fc63d84ae845318fc2124227804a05da101cbbd1e8907b60648cc7011503ae1ad82628193022c114862b0192089c0f68e3908e2005c07584c905fa0c742b891931a1e049420b8baa81d7005c075888e83db38e4045862b045203247198e490a7e03ac17e831b23a247cc13881b30e4e1b1c6318c8909ba0c840d982d923562e0416891730d2a2e1c0288225052a07b437688030e9649ec101866484e3407414c903481d70b4416c9173235614fc3bd86d5089212243ac80eb04e20a544cb4227819208a4315849b0116089c7ea80452032403c18d91f305a245cc0d08c89052a1374376874b0cca0bc4131422781160324315822904fe11c444c853f17c2089c320c2f10e961992238c49b02b2147c7f0427f88e2022a064c0c91c7109e626e8696819308a4315808b0c8209e4064827f1131032606482d905de47e49208585191212c426e8aa10f6e1cb43a58b7a81932b9c37e80172012409c20c84b110362184132828b0d3e412c02381e101921e0c18b42798c82005c13c888f04ff14fc4e142798bce1bf41698be10eee09fc13c83070faf011c15487d70add226600b888fa08a172c8274641893605643208fdc8aff00e42bf4641833a0bbc16c8001110e4bb4320462b8c5638e2444c0170e6638fa315c62b1c791ae635c87468f17186c477878b055118ae045862b1c6520ee68789f08c5718ac72048238b5e2bc23f6c00711b91dde5f082bb06b508a61148e388e9f004c4b846c7802e1ccc71d4229845238cc71f86a7802e1a8e1688a9905f91a3e1f987308993260481c432d8a061b542408983055e188a114c08b045238cc347832d002e26142e58e44865b2c742f386fd002e132418886fd002e407c80084190962218440d826505161a7c81f875d008e1b943d781e10d120cb234fc5b10d4e16e234bc2bb0dd11a3e1cc808b06222c7416c831d063647e440b888d1c8a005c2e58697200119062e586408cb71bbc34f464181ce3f822e5c4bb07e308cc5c7422987e238f2113c2d30576089c11443f19c720fc47198911002e38fc44c8e3a8ae3035c4c443f187e215c48068fd9205e0c442778ffc8ae30fc40458e33150a15c480a83111ff209ac2dc82950ffa1d6c25886a28ae30c447228e3709df09ac18e85b30fce0bc45478aa887e3022c37e85e707e240347ec801720561794264c49f03c607740fe8777099245cc0c6916b035a0a5407286370dca124c3ae868e899320ec45180e6893f10b400b8571096223b4447872d04ca2d321f8c90301150be6454865a811738d40458e4684a31364415408b89de022c71984c904a2269417c89b71c7d0be649383f11c91094627784c909360be4719808b093e) (q (ReplayFast.packedGroup 6 0x38dc0d9902d0bfa258c81842e3833608fc00683111c6606cc15c82e3204217f44b1902485c700340cd823f1c6617fc301896f20910ae680185ff1ff5066e032800d0bbe0ae40cd82e305b248cc71d8e3d0d1e0d5444b87f906650d5671c8e351c32009c0bb43339fce181480b42e383360ae4032808d001a40a480e8fed08a2181481d84e5127d066e0cd82b9001a177c11f82d923561a8c00080171c7638e43988c2707da109c569419b801a178c0468fdb05723f5c3478fd50bbe066c16c42b9801a09b4719800d0c060c4411f831d0f2a391c0d982b885070fb41e640ef9fda180481b40b98c0a17f47f8406fa3e62b92032c00d00de17f43018605047e177c0328fe91fe2114409280b880cb003403785fd0c0608fc2f185df1c660b448b98065137e03ba032c1b3204232ec7a686a30b1a0094032419b8ff2080a037c00d047e38cc037819b0bbe03be2c68e3880df08fc719808d001a177c03782830b1a03bc81289bf202d03be0d9897312de03ba141c00d0d6a08fc719806f136e0a0a15ccbf11c6d0a0e80b89bd200d01be00685df0b1a08fc71981b300de38e20cdc26d033638ea136c6071c6907b611f800d1c6607b435386030bbe17f4351828300021634045901283db08fc0068e33062209b40f642838b1a402a136c00d011a08fc719831104da17fc077896b002e0a744ca902481df401c07782d084db09b40f6c1b30bbe07b4028829d1c8d09b60c3860909fa12ac258866d1c81019600b8064847f023471f41ed8b1a3fe20f5c6050c063fa20dec6010bfe3fa20cdc3f305b21c4491984b10956137457681899c86180471a408d801a02342fb8e470bea17e471d8e4305b248cc57884e51c79023600685fb011a38d205cc58d1fcd0236046800d0336177c2c685f50bee182c0c481eb1c8e390c1778b4b05b246ac919831b11ca470c57884dd09c221042978e371c9202e414e80a303da2ae489540b98636239446582fd232612ac42084b10a5e0b5405c842b1c6e392414e874d152a16e40de86ce831317dc72385f51c8607ac22881891c71054e0a987b901ea0ccc4a1418986360b64177806f119648cc5a58e49035a0f3c62b874d07da062432b86cf0cf20d820f5c5f91c7506ae0ff8c56811b066c00685f90bea17dc2fd8fd31fca3f8c7eb8fdf08a20b64059923303fa07fc5788f4509ba00942eb84ab108202340a08c42833700342fd8e35001a066c2fb8e4683531ee40f58d1683370b448b9831112e9065601a8eec8117114416c834b24662e52020c84f15e10036045800d1362022c00687c500820ea40ca8e1881d70ae412f826301d60ba4183890f087e08fa0add0031e92402449d8516829b00e422f404181160a0c006c041029a0ea4006808b044e0e540ad902520a240c47ac893d0335056e113815a834b09b47a6415b82b638ec13681959c9238f42b88e4282b700ac10b81950c922ba40ad85ab18d501060a6800d0752069404581a9049a01020a6c1a907520034045814d090206ac2648e47070e00ac17183551c7609b42c5c03908a60ab2136cf5b1eaa2a747a741ab8902053400685e91c7623d470c414d801a053404541a99c6e09b404587f300560adc0d581a908c708c44af426d811600341d484630bd212041369009200e3fec7a488fd11ea3ff2136c08b00560e1c15b826d035513267f28fe31fae3d1447e8fd88903070c045446388c638da23ec1e308f50ea6719800d01160ea44708354882b2a4c23d4355872e00ac1aa43cba46646ac2dd43a9862238da1cac08b01f600321aace45261e09ac6ff801307a90ab62f684d903a220d41f6842718a1084626784ab249207ae26e852f1115039e5a982d880bf00441c940418042129c2678292801b022c02f800d0082039c80c85dd201600ac161894b0322404c7a58451033700e42e940e780823f54006808b12323d2c01c802b05860b6c06f8231042622fc15483031dda004c1c940658e9e3f52020c00d00be022c02080651362066c48c80e6833700ac3be40e7802e039c0f5819a81cf005c1c980391e923d4c16c865905fa4bb40738a6e83d711441c98039024a3d420cdcf55129240da032c041078e003404589190901010602f800d01160104032901f03d624647a680390339019604585dd00190106719805f001a022c020806512320a147a64065923200bc1aa8399002e1efc0cd8b1d00c9066e1e5802f0336246401c8035072a3d4c7aa8f510ece0824108830305590d5600b900109923d22006c08b00be0ea4719800d202e0b6491988971e96070e0c882150a7a20e437081dc801b00340458e47002e139445985b106be412c2988f5a801b005c045800d20861ccc81d81c505463d62006c0171052139416c923323f2163c44b85b50b521294258852f038600347a88531206d003671b81c51eaa00347ab41c387e611f420a83cc801b005c2f38b1d001a070c1ea82650d7a1afc38087410b160d54154458f89ca16c21d4ce331c760ea471c45718a7e145a264c42d104112be29f835088c700bc1c382b70de609b61188213121e09b415443a9811628540178399079600e401a83a8879700bc1cc82d9144a118c1e54065a08229bc0324485802a172a02fc08b00be121480684af1fb112e613583d4895f24641428f4e83cb18fc0f2448580be0a0c04544819fba) (ReplayFast.packedGroup 6 0x10ec0508189012619bc7068e070232078c05a85951c161a5e22980390832001c483835f10c60e7c47445958072242420a87f1102a1b5c2ca83991242384a2cacf391e76127c79a43f58cd21caa049c031087602840c4870d0c960b3c08c866f03c63ac401884150db207f41fa87f1102a1b5c19392250da21bc4889845306be241c8b5807500ee142414d80930b2a1a5a378c39912423a42368c031000e218c21787910992002c1b58ec310aa3b1a325c3230f42001c453843303ce192c23d804904d6045a21dc43b1c3e02840c486d108761bc40088001118a1c0c73d8315059e294c0fe8129170e1fc445583b71cee114c03b4703872e17a42c6836b1cf23a0c0e684751ced1bc600b8e748da310ec312c2a31c3d173e26e85ce8aa70c541678b29023113a627285ce88eb0b1c44b40b58736154c5f380b5062a1d14007443b81421bac0c4438f8a820ab601d81cf88a20d2a0e0c451150d06a622c92da814306a41568547083602842e183110382005c00981cf1c3e1de47108dfd099e10ec3fe838b9c5a04b471741cf894e38820e0c311055a073c0d481c100760b3419382450fe21de41c584811c55070601d84a703810e2e7178e1f0ef22fc2122c4510641073e0d482ad039e005c0098e231c420e2c6fe41cf83520ab40c38e23007609140e787791c4e151c6398c770936106c1ba82a10f9a13f40508e2f0b1a14bc2558d1708ea38842588e2d0e061bc412c875315de13a41a54245807607340e0ce210fda38a20d4c2ad071e06a42679249038212aa0d4c2ad04da005c1c78311030e244c73a8303035219143688e8f048a3a440968e930ffa13fc29241a98a8e00dc0d48e910e9204142d9852f0c4906a61cd81a910aa3a3a1c7c26d055a0e3c1888777099e16342f6879f1d323a7c73b81b3025a1d5a3bbc0170736244c9898e86871f005c25384031d0d0e2e267838f08720e2a3b6ce750fda39f2368ccbb12b21fc426e91ab1082183629787f489171d742fe848b0f5d115e3ca88170dad0ab615684571c4916a61b58fba88af0ab436980170002115c7108c7718e615043068e230da238bc66387790b511b46272815f1135183600b8e21072e004c9898dfc8b53113c2d98c8515b5115e15683111c3d113e164834b05a20d3c23b844f230215a436883d109be4a6a156c6d30026005c00080ed08ae18347448e0b072e0c0c987802d1d2e114c3a7814312c63ab415686ed04fe3aa43ae85a90ba11d3e2f487358ff20b62306c60d08af115c30bc541020916a62d48501019a185c4fd45d1872e496406488a50ffe174222bc6d308ae19861cc84b580224c4222bc73506221b4c25a86610e9e1b0c0648e9f1936325c22b8e9a8e9f198473b874f1d423a6445b8e9e8e9f1d3c750476b808e1d964fb82a88e9f17b42a080110002057c25183c589620f1421382c88cc3150400b911121d206cc34591170bfa1d74000834b0cc22b6a25ac1130969057e43a881710da45cc5f8815f179112d600b8e8688af150400082c906360d3c1a58477086247cc25a845706ca1292345c29d0d151cd618886d30026005c45e8e8f072e1cd474e86030bca35cc7084735917a1cd40c38ec3105a258c73f4735802e004445e8e8f0aca3a72388d1ab05b10f2e1e582d88e0317dc61a46f38076161a376c295055e0b0450b81f10551196e32d898289a71504269450f88fe143a371c45b03fe0be2369c03b07251b3e13280c28d9710cc22e46c78f22496c65d46bda33e1e42264c4c9064508be14e88cd17e2474c5e486d3035e08ba35aca031e691ab600a83928d3f1bbc373469782621a3e1fc88530fb11a2e2dc815f00a1087e14e821e8c8300b40bb463d852a275a318cf61002a3b3a315c68b122518a683d80151e09188601980371d9d18361888e788be71cd430c40c38962127406145bb9d06187474045af853a07a22d5c1e708f516a62fe86ac882b0b3440a826b082a20da270c29f17d20b2a264c93908f512062fe864088571db40ee43cd84aa3a021d4c0131c110cce2fb85f522950b8e01b81ea84db00dc1c94203853a269a0f5c2cd1191069668d82fc8337004c705415b801a0234032818900f239240ad83c70bc63f64171899311fa080a0adce3b0bfe390a03cc189011a00342ef836100f211440ad8e490a7e2a740f582d9246646ac8fc83cf083a2d6409283ed084e12c41de833282b701e41b08189011a056c71f8e4904e20ea418e415b811a19340068079078e11441b081890bbe3f6c092862b1fa901e6326818900ca0234006815b03361b0c13690270402182403c851705e220e40d2426d801a09b40adc36100ca0624046800d1c66056c3018e3a82b7391c32681870c12178c1e681b305a245cc65d82fd23a20bbc920864d030e18242ef842b1c9214fc03c8a9505e21cb42c284b1087e056c14e812d0b7228ec7ab443f8bc600a40ef890d001d10ae21582f11c9214fc03c442b8366267413142b583fe0ad21e6c02d261e3bc401a81771442403a1d4c0010e790d860328e3c817302e482486011fe90b8e7ef85fd1fc507ae7f686052075066e0f590250c0e3fd20c4c00d03360b8c0c443559fd6180481641bd837a3fc4303902085c7066c11f800d06220b8c71b836106a90e56166897e86c30b440b68e470bfa390a1aac065001a0c440cd823f1c66))) (q (ReplayFast.packedGroup 6 0xb3440a87f10dae00a43f58eb688770dac098800b1d4910060d9831d238a1f9c178843e878b00d41c943958a820d9e1e2834e8263012c11382f90016012c0988001002e0e5420081b306ce324c6478e8f043a344416782f1031215042d9844e86cf073c56d854103fa0d9a200c0171d150e560258131002e120a098c36b0262002c7454131809604c40c48315059e0464105813715b2294c0fd436b872a19bc01d818886cf0b3c0c442f98096089c025831105f20d9c18a866f002e004c0508f1a86cf0c440c481311ce90be6188800b1cf50946272859a8263005c37940e5862a062204ac31516f1020e2a0818880df00ec68788b1109e114441d8af10452184c23f85890a6a142417b87750ede195a02cc4512439002e025822700b20254005811903c602d40378eab1d1209ac0d2406f8096025408c82cf062a0b648fc84a30dbe04dc56c405980960254005811903c60b3c0fe83151a2202d402c808300de3a24753849f1d5a0a748ee406f83fa2b6c037831b035a47cc07284a30b763b0c7498e15006a1ca2041c7cf0d2a11ec08c81e301da1c34177831b0f46221c8f98e871d36146c0988017022e00d44f5408186ce1c92005c095016a1bac005808101060e5c2f4802106d639e44ae8e82810739e473a822d1d010206025809502320b3c3758e77124a34cc2fc802902320b3c18a8ad90676020c0868b97258a152c200400b812a04640f182cf03fa012c18a8d11016a1bac02c8e790f9e39dc2f386950a3a39d473f85e3001611442c782f91d061f846318aa9035a099421d405982ee09440408059020d16ee75d8ebf08a2025a072c701147e039228ece7f0b1e16ea200c4010a3916562178f20814304dc52940958096028400880950b2a16a61cd918c8b2b0c4400b8e89072e17a41b58e790d163ab226ac6391e410a7e0038863085e2e04606829e812b012c0508011012a13261cb918c812b06242a080a1002e000404a804b0992135474881cf1d1e1abc68844d5991e324c34a844e8993028400b804b090700445848e8688771354205408789ca021c44d422f924a385204ac04b0142005c18880250129064e014814681431b4c0c4409582ee39d203ac42f13d901ce0f384350991012e02580a1031201cc3bc8074809702840c4822f00e6094c712843b009601cc1eb809503250f5e00b8e20845f01cc025815f802637f203ac73915b501ce03a80a1031210ec025848300e6057c423818704a6050c18a82cf11b6294c4b1836301a63ab4275822082bf004c3828e0a80e710ec03a848300960004050818902be08bc1e3801300021c342298073059e07f47068e150366171413f84dd0ba238420afc43b00ea012c0508189030e0f5c4238315059e046446d8a53094600b41b180d302be3a842e8822087af004c0bb802d1c1101d61eb84830096004c00b843b0142062403a85a9062a0b3c05a81fd22364474229868b036623e452985c52242447c1b184dd09d50f5e03a804b000202840c48595045f114c18a82cf023207f452984a302520f5a039c45309ca225c90e80731096213c29c91c311961e5411745958096005c489448389061d3c2ca45a9816a3ca22cac4830096005c050818912260c5423884728907064c03a804b002202840c4856508f702d474b429b9d42496474e419380ea012c008829b0aca064a14dc43b0096004c00880a10312057c2b281319c12024e18a82cf0946046203ac04b002e1984743404b8142062403a804b0cde389a025c09300ea012c21d80a1031202542f48397026202d42d44131853a0c743ca8754812b0e5c2f4806f06d638ba037c4e5053a471418d82f100dd024e04980a1031219bc03a8e268127012c03a80a10312024c0e680b51f4d024e21d804b00ea02840c48093039a331c7d74093872600d439c829d22d632043f887ef05e247e48e186f7179209942ca847b1dad01d604a804b087602840c4813100ea00e41e3818701260d7c68784dd10c62f9c75685d10cde154c306914e80eb0254025839d087602840c4803908a6241c484835f0a121fc42718327244a0b3c33781fd00e904c605081890876012c04a81310bd20e5c049835f09ba2f9c1b58eac8263182c1ce803908a6241c484835f064e1fc426f84e3244a1ce403ad16b00ee01d414d813109061a3a049c9090fe2024a04ac0950072012c21d80a1031224243f880930cde105474c8eb70c06238475a4095809610ec2f483970142062448487f1012602540c9c5e9072e0dac7504093853a1d52025c093014206240c9804b0cde3e6a025c43b0142062435f84190962012c386866f1db600d43258eb08d7f0b3c08c80b503fa078c4ee8fb28327024c0c980931c41064e0508189032602d471241938142062420c84b10d7e012e00c811d1a9a235c17382cf0232064c02546bf8142062420c84bb09620c5408c81e3034a09942c380351dc2248c2f3833d0d7d11ee1cc89211dc1094e08e801904a5024e0508189012611ec18a80b50de200e400c84730a5e22ac37a82288de3046416783150072001c43a84a288f702840c4811903c602d404983150072001c23d884304ca1bc46a684b1171e3a9a378c03908f6099400388750b29094e5f38be301a6094a368c0e90551128e00c847314a6165429783630946233c25888d68b2b35345d384728127) (q (ReplayFast.packedGroup 6 0x322225cc03900c3018411443e987ae051c3e790b904d617e4085831d011a1f9c619811887ab4c3c70142f590ea32220d3c1930972197c0a385bb005e005c2fc810b05b20f540468a1304ca144c2588909167614f418d88e505b247e401785f905ea00d47718edf1dc23b943a681a70a7e0fa438b862f141d197e0a385bb0f9e071400b802f07320b64484930f05ea00d4770453d8cbe14f233dd30f1e5912e60c985f90cf600bc1cc84b9163a3a4233dc02f0732195e987862a8abb00d435643ff80760b320c9c19307ae39a473182d907fe00a4200c9091c390ffe4c68e03097e39aa17ac2d9005e181c17a855d1449064e0c9802f142a0e6498783ff007200d46fe43ff85b200bc30382f5128228920c9ca151c422cec7038cf3242e144c747845900ae3a320a3c64100de00fc0a38f65005241cc3d58399072600d49878f00828f00fc03790730f560a8a037c06f0802051c01f81931c49051e0a3840100de00e401f861307fe3ab2200c657007e3894200803f006a24947054657807200fc200ca211d110be600b8e88828f01bc01f8e67005e051c32b406f80de0c9c01f83991c4a00e41c980132626382a037c67b007e050c1cc8ea51d5209fc16c8e2500520be40378035085e289430184011d5919ee01f8e6701f6195e01f8e670cae3a22337c0351441198609b81068cbf085409b80a48caf00bc01f83990cbe4c3c70580350cad197e01f85131d52116459d885d1c15195e303803f1c4a382c29e842f035a3a9c51289568573003403c82b88c9700e401a8ed28c63045c024462d919a496c0d446258072184e3458392837b003403c81bc84b310bc00a82588c1b137416245d588661aaa2e2c315059e04646998ad90e820202223c4470181149601a80998a7e10bc2928b9b013107a601c80351db100160028ac703d1111e22380ba8b77181c3df45b78b6e0aa22cdc01516ed13f616c8015085e230a1d2c54100760b241d2899e89e3205c548447b8cf61e6a03ac01500e90fae21681a8807f13f4255803f00520e641f589110bf213f425588410b3600fc01484f108f5017e02f800e87d704dc1f542c58c1e33341708b850589166e01f80290732478c1cc803f005213f4007801117ce1b4c0324597802e005477d4195978e29d2095c03b032901b6036812a8247048c0864593885e005412c8c0d104d149600a8524867f00d419f4581803648422afc0351df91566739878f1c69153600a829e849700541254525885e2c6c5c042b180620e4a095c2b10255108601786070842130a266d07d002a3c1a25ac2650df111be495831c82a703cc0a942a1854239d2210ccfd08de1082254d05500263c22209c29d0807014456385b887fb038c731403f873212d401f43e59cea005c72643d79576392a1e0c91d1c410dd6318801711710d061eb8e1a82bf057c70d4325853a0c92150c0151c09097674a80151c2d05fe71c80151bfd058e74980151c29038e00a80ad1c05036e0178aba807f00fc1ba84130546036c01a8163073200b4007801b1dc6080c76940db86ea00fc2098163030e038c27e8be7005a1f342a680db09560a841a0825c81c70ff40b183c102fe1f34297840305460f947cf8fa51f463e747cd874d01c6321433243fd8f3e0a8c1e0841307ca3e7c7d28fa31f0e3e843a6829d0c5a100c7cd43c18f3e0b648d582a302c60a8432f83e510fa11247ce80571da905fe01185f116c613340bf83c106720ff451e84a910321c2212ec01f01d202c40c2c18304ba061201fc163054200fa1f2c02d09fa21041f284aa846708cc1d541ed850e215a0b1c41302c602d436981ec82c7100c0b185250a6b187c278452582c6187c27e802d0f9a12ac23dc47b1885147601a8ece82ff0f040bf41638a3a189448886030bf217fc20982a30a6a0c740b18f6f1ed63db47b8829d0a49058e3ca87e7082606cc0b1826b17e23f3a29acfc11ece25ec7df40b383fe02ca095c55f02560aa21f2c4b10a5e0d2c17e8449232631541f244f7978e0cd2209c4f70806104a292c74d0c5911be2e0846e8827181c41784fd10f6144c23785ad0f3e104a28ec4fd1a2d13de1518e1c898b21f4784432b807223020a4c32b0291065e2fb8196882721ec2094235802a27aa0a1c15d0285054e11a8152892700544a944838bbe1ada240c2eb0ba911f6109890e8673160419c44098706102223dc59d09890cce2fc833288cb00d43b3404f8676013a005c15d0015044600a8110887f17ac523426f8bde09ba21dc26b05fa165c2d943c18bd217e42ac83c0882b1cbc11243fb8e2206a21edc54506950f065688b11099a13dc1fd846e86d7170c43f4269807615041144267878a3c020dac29d0b72489c1ed862d00a209a413383470b2606d441e43278bfe0e648d184650e3e0874014867301120774249804c8263002c729404b88b20f02005c00b0022012c2d4800b002e04c402582f9844e3a22037c6c51c15002e00580b50875002e21f836b05f2002c0258189007601bc122847d0b5e105423d832722b911f6037843f031200ec17c8245059a20543f8836b001609ac36b8eb7064f13fc3fe8d170a4a456a037c2f9031200ec16688150fe20c9c21f836b0262002c6e386d722a601bc8a78143090111ee10e847d03b910fe1b582f90016012c21d843f016a062221fce990076) (ReplayFast.packedGroup 6 0x16d42dc869b06910f8e2728894876b0854013883903ba0e5617881e305c90e3e01d839486ef0164020435580f200343008fde835700841b3404183560102190c07920950bce0a39068803b007483f41ab804e070c98781aa8387178c0e142e585fa489c8e88295153e059209ec59f0279010610a802703c2070c579804085c301e41aa800c85a70bcc77f42bb8a7e12e215ac5790aa909a61cd930f061e2f940688a5282c339640a6831102c106ee2cb905482c300740a682d3057609a40b0839b0376397c17080650a8a0d041eb82b51cb90b86008830f17ca003c0688a530c55058615b8e5f04c62f94600806502c2137466842db8736463418781370c2509a60a6831104d10b5e5f2807884d300740a681ff894e14d20d5c13704d1053672c801d029a06ac05a807900761ca472b41ab829a0b4c1ce83e5029a0b4c15d80ad1cbe0ddc16b8125073a0d0431583d71caa06ac0ff8e5c85af0e7422d834085a70aec1518e1a80f701ec02d42c3807615140e742bb803a0e6c362845105b246ac72b80571c01066609f8316829b00740a68199000208420ccc0010332117c7b04199802216a20a6c199003a0aec0a68f60857700740cc84510642189c2af4199803a1144267819909550ace3e981e084d329ec4e5823d891a159a0eac0390a39066626e893e808317ec18b837906f607542b6401d9cb2394c020801d047a0aec5f28198847b0c4411e85c108a209a4151423d83320c44187813716f2041c29785790a3e15542cf823d21422a74851423d97ca1be41da8c4d056608f443c40419ca6010416142cb865241aa161c01d08a20b0c70d42c585b60e3c10481b0846308c4315839285871a5c134c00105b248cc1e783a1066907fe2fb82d905a248cc45483d31c96137437681ff0cb908c631086911dcd038609890588083394c00e80410462038422883c720da13941d98079062a0b3c41c8b7903fa414c2a88657184108c6837853f20d6064622882d923561d62070c4510a66038403c4041808200742998079026e2b642d884dd199a0a541578191244d010600e804108a214cc03c83c7026e0c541678ad916f2128429785512436148426e82e10c1d06662998078808300740cc804108a214fc90d84dd058a01e400182688083419485284e508ae01020ccc21510720bc491382d9052a48cc8d58809038201e20c8c4a10a1503ae36d8896803b396400e8e4e80b3027410a82b703ba0b5c1a2825e803b016400e831100b23932058c0790a5e154a00ece5301d6007472682bb17ca056415d8be500f22f8417882d3072e00848c6845104d2070401d924710b6222c094918109ba0f3c06e83ed01621fdc1f140eb8b1e429429f8227020a3dba00ec01d0c0a03ac837891905b614fc7af81fd13f21e9c26e81290a450076118802b072e003c008801d03220b2c27290a52132053c7824191856e08540c882d703320b944964231a0de2a7483641b1870e17ec2db415f88a2118a02cc0591c9d038618a82cf026e2de456c852f0942486c15780e080b301640af82270362331c1f141b18056181416182310362331c1c781d502320c5442383811245057e1138e5308a20e5c0af801d001e00ac1f185e91cbe118e29f827315860d3a0afc81d07c617a42fb8e4b05a21b8c0af867a87c7392c70d8e57009639521c7c60505860b6c0d8802b08c50dde1bb838304422bca133c69f0d410166133805920e617e483d845107663f5418a82cf03fa2f3482a88391ec21e24449894c80b3099c40e805900f20e3c729405980b2423482c8227053a11442a98f6522de14bc01c83e280b3397411385530a5e0162165c2cb06be1472165c4510595099e133907d20f62a74839426784ce197c01d860c8cbf423c3fd908c8b8317047b74267872e099c0008011231a003c015860d211e423433590588c1b163c13890a484cf01e4133824d0c1a423c8469059035611447b287b5058a3c0426e803505951836126865f214a114429f8351243618347b7465f844e1a3a133c65f0056211c133465f8056211c1c982270cbe1a3e272835f0b8119ee7b48f71029e3b3a335c1ab1ec9197e7b780311e09195e14a85208c7f0fcc168918107a22fbc11942f38c7e1e420d5c8cd05e606aa313c39b0d89189658f80768c27301c1304521804a04dc2908ccc8bf341cc272907a8b9b13fc42045c1953a3dc22ddc03b00c914f614a866a8357116c0d5450388b630921eac70b161a17043e9425b852a096a117c2d924664bb42e640b388b602ca0ddc4ff0376210206dc02f02ee036a0c9c603045d036e06d8039032600bc0148e1c8327036c01a839907aa036c01a803901ee0e6498789191bf9036e0c980db072508be36a85030586189a0c9c3990cae0e4a07bc02d02ee03da085c5410216177c1b340f7805a064c0a380f70406005c0058ecb0a7e0b648d58909170208bc71743e9a61e385a07bc19301ee0fa41cc8393006a19ea07bc53d0bf2064c14e800b030e051c1268e950a7e184c1938e8f01ee16ec26e82c50119184e3128e208a7b064c0c3864512c50fa600082598c263a4a0d3c4bb04b1064e01683e9034e0f5c0c987cf0bf2051c1cc82d910e64c3c2ae8f1487d300b40d3824d07ae064c2fc8147007e0fa485e86b3097214f47ba45bb85f6272229ec5f902160b6404691f90c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x94401780e1053e05841e380e708ea13742e88e5c859712ec27342c58652426a14fc29f08a600e42e98e5e853f094414f86c31aa2353c2298039066a039c16c834b0ac61624919861108fe142417b429f9ca60b6491984530072225c14f42bfa0e620348444297852e41ba15cc57f20f90ade13a840706190aae2bf90a4853f174c85242978c3e0562149c2fb23a509b6297841e84af00fc7284251807e070c728423182ae1e2a0d1c02f1c95037e1659066813b022c7cf402f805e187c01582b7013a185412f80df03ba0d140d1403380663d2a06fc2b7005611f417380de8457388c74e85711d45085e0768392842b07f40f18bac8363114c09241178eba06c4256402f805e026408b81608413232c17883e2806f46042814031806e00c477641c5886a0f62091c0370245047e219871a8133047c008809906820e5c9844099823e00441158099005e207408f801705f211d44d88e92813300bc40e811f002e026417c8e8f0c56005c000827106ee3a52093c64b0695047e08f8e1f103a00bc08f8e75101a39f208fc2a3023e0264017881d038a0b64919831d0fce0c6c8e18127104638aa0e2c1c51c4a3884718853f04a238bc10489b11c550826718853f032238a20eac0351da9071671082cf042e38ac228885d06ee37f20e1c45300720cb407341b1900215f45bf411f8546047a0c9c03908a6053629f8228823f10ec71640998132047c40e83e4823f026408f8e36824700c4775411f84da387c04cc02b0131036e2288334817309ac4984099805e036c00b809902ee048c74740998172005c0bb862b023e026417c411f88a218ac00081c10766217c74987c7238647cc162811f06063a5206dc02f0da602e60c38189001a019403c860101720b847aa88fd209502661cd930e8093114c921402f81b600bc0248f63005600e48438123029a05dc83880ad095e41fc1cd930f05a500be06d8e4d1676064c06d802f0c0e051c0ea853f02ee18ac25c8ecf01323d820c9c0db0092397a0b2c01911ae2c846a64145806a16aa06dc0db1c4605141cd80db078607120a2c0db038a051402480db1d463a5c29f82aa828b18043e0829e824f180410b8ae103c2078c17887d502c9048e10b8ae111e22c0c37081e081b7048c06d8e1e8247036c01f8e7901b6048c59d88c5005e181c15d41238092036c742411f85f6150c60a811f04ad036e0c380da823f14f407e41158af610f207dc42f085a3c0a040c57b09b501260248e77009203ec70f803f010204542899104822b00fc87583e122050206289802f0326047c08a82b9059e046418a821304120e1c0d88715067a020208ac03707ca00bc1cc8115000e137443184c308924c3c2a08145083e070c878411f807e39e40178193023e00bc1cc81270572144c98785c4822b00dc08a411f824e0ae428984210c0e0b3c109802f023215ac1048399261e181c01f84f31a66047c41f8381024632ca093c3e50a2600dc21084dd022903b601880371ddd01260938049103a41c4076907f015a0852076c049103a41c47b18039015a001c43180ed2106085c1678fd71406420210acf6300721fb484041178c020852076c84906aa0b3c18a81fd022d01261cc802f01f601249878ecf01da144c11881930b8908c67b0803f1eca069c7b640ed807e3d947b08355033e3da2024c0fb007e0bcc2898399005e4c3c11880ed0232078c024411780720c7c3d4835108b214bc31240498c5600bc303870d1c02393c72c8039085e1e4442c885f0f42464c45091f30092284408b851b1cad083e5138fa6824f00ac0bb820f05260a5c74b8e87002e049c1bb8189057e067c7d442bf86ee0c0c015930f0bc60a7c15f437780564c3c2f1830300320b3c08c811d042608242b586d101750afe0c488490b32218c5019144855700e41bf8e9c824f005c76b803912120c7c3f29217045a3ce435a8189059e046410b81e30b8a049c631429f8056186c10b81b10c910a4e14982978bba03da0c9c2bf03250a4e3378e86842b085c694851905560a5a107c293042a083c009803f053e3a1a172ce9d0a2e388a10ac215052700842c684cf103e129c2ef8292842b083c015803f07364c3c79380170fda3cd2107c03f007200ec05a8f4c838b0ea41514073802601ca06ac42f0221010600b80131e5d009e0138041011202d4032803b07362c5c0e280110ed9009e0208089016a019401d839b004e4c3c06a41c59266163404440d5842a078417881dd15e602241cd8b1712ca07ec4e587db041e04a414a80d5109a26aa0e1c42f1e4505360a69082828315144754089942a0222091c54b06fa048a044c21506ee49442988089003a39e410a81c3072a2c5a044c377042a49440e181dd03c620e417889190a62009c58b80110112117c87f83b52109022610a837715e620e492881c303ba2c5c4b289cb004e0504044853108d21224243801103c60bc40e283bd05ca39da1dec215004e077457981c3162e25944e58141011214c42348489090e39440e2c21506ee20e492881c303ba2c5c013801103c60bc42988161038a05dc36282e51cea381425f8e7c838b14c41bb81c5042a0b3c0c48161107249440e181dd162e00440f182f1004e0ef4299845a872b009c0ee883900220e521dec4e512660ef4258834288bf05841728e8288b70b94876434989ca) (q (ReplayFast.packedGroup 6 0x2f4066817681bf133c4158427115a10142ba8825056e14bc2a785bb059101be1cb8021231a01bc0ae82ab0be2008406f8fb50796190489c41418bfa169437340df80de057415585f1004221f406f8fc705ee3b7206fc06f02ba0aac01080390be2156c760408583de071c616407d84320772037c2bf010a037c0a0807d084e07441f68021072e46340a1806f18e20b4490b9181035229e47d3406f80fa109c28a806f07f63e2a0a1c07d084e07441f68515220a01bc19e414180fa109c0108397231a05040a186410a7e31c43559217007210742288e22828705041cb8021231a01f421381d107da190463882d1242e46040d48a791f6105061cb8021231a01f42138ec50d5600e4715408581be02141cb8021231a0afc0a081b31d5209fc71241419d4a38942f4856507963a5a042c3970042463406f82bf0282182c0cd81430c820214115419b82820afc1cb8021231a037c0a182d923561904115896b052a15fc71581c105ad057e03c8e42828706cc1cb8021231a3b1413f8e3082830e5c010918d01be050475c853f1d66389c0a18c7082830e5c010918d01be05040cd85e902be0cb20cdc5e900420d2a0a0c0210aca0e5c8c680df02820d0a0a1d2170fe9050629f82e481bf044c15f8021072e066c06f85ed09b2074492c83ed0282088c0a181b305a2221430c86c9044e3eea0a1c2271f6505060e8814100fa123c1e384110b9214a42958321088505062f6839724b207441f686931d95037e08982bf01be050c0a08adb03fa078475586af1cf1050615f811301be08c40a18adb03fa296c18d88e503c23a9c7558e3d05e20502118ceaf01bf066c08982bf01be08c4042c31b11ca0c743ca82fd23a214fc1ce831f170e1cf40fe800103c2161417880850e3232bc227431f8636239418e881705fa220c29f8e7b0bb63ad4758835504ce459a118ceb903660c7456d87e703fa0e3418f40df8336044c15f823101be0ce418e879506aa0d9c18d88e5063a14fc1b58d110e7a0bc4009834511d6383a1b5c4650ba6114c71482971bf90ce606f8021072e055c2fe9259254e003419c84b106d50d5601083971d6e23f48c68e268463044c15f819b04623ae41bb85fd254e00342a08354846308c475c8377863a1e541b38ecb010e39220cdc113072e066c2f6851524b219041bb90f5040644fa1bbc1d100fa123c21384110b9214a42958ea30642251c704432180fa109c26c820909061e3c006419b86423a5c4cd819b064e07a60f48392810b07740f081e305e21a6404243678e26296a190c113057e0d9c19083770a7e0df474c8e9f1cee22dc750437d81ee39f414f899b1c090c8615f811306ce0ddc18d88e5111a14fc3208e991d3e39dc1908e9a86ef3b047518eb903660c744cd87e711c6385a1b3c113057e00841cb83770a7e0b641be91f90002004c2e9836701be322470484490bbe1374964437d85b2187c1ff8e3b0bfe00321bbcea31d823ae418e81b30fce238c01683e886d700ec3c782d9084e47e41df8c890c4613743748295059a25ac0098e0c86ab3b0414f8e1686970f2c71843458026384a1a1c0210aca3a8a19ed13b1a1a3eda19cc541069d0cb61e58e2a8643099c4b5431f9d0a3b245538eb8856f008415b42f7806a156a15cd18d01050aae15c82ab057d0bd60d68ada8557061c17a82ab04a10bd61138e2507be089c71885f10042387c2ad803505ea14fc2f8802106360c74201888d11ca13c41338e2e85eb21f47704267852a0b648fc872f0f32129438b824f09ba1d2c13342f3853e3b5a170c4330f1d0afe113808284a321c43c0825104821dfa15cc0670106190415c85f100420afa05bcc370b0207d40e380b712d90b4e0238773058f07840f782c586120aa215fc3cb00423a5c01c85f10ab50ae62f8802107963a8a155c4d903a21e0403e82910c5e0ce435d429f806a193a14bc0350ba906561ce8194849700d412541498ee205220cdc19b1ca509e60c483208083010426642778b2e12a207bc15d01ed094614883908413006446b41ed8112416204cc15d0131009e013802e839307240f64089811200ba0d1c4e508ae0bd2041c0831c3503ae2df836a8107020c0758e5081e70a5429640eb854619044cd862a81bf1614258878b04ee033c39d408384a2020c7294097858e1842041c1a30106094407580df012e11d4079906c82b314bc2a08189062a0fd416740978072114c2c5834b0a82062416781fd012e41ec194909881bf0584128808301d600e422981590622032406f415982c2039422982d281d703ac0ac8453055623f414b921c82b303ac0b085fd08a6082437e857f20de187c0ac8279243503ae14f80eb05550a7e0b085fd0072114c06482090dfa0a7c162907c853f00e422985c70a7e137421286e9235618f2104c03908a608241948125212108260b080c9057106ee14e816d1016203c436884b0412474a070c2d924660f441d183428107094407082bf01c20a7c017808320c2415417981610d2e0b840dd42f389d2418a170c3030c361dac1bc85cf09d5020e14f80e105c200e422980df0c3e020c08242e18072114c07082e105e60ca484c821f212d0bce83c821f20f50b86229829f02c20394169d21b09ba494c14a803908a646b44eb40e58a5e150407289e881cf0c6c1a1888d0bb2137432d40e1853e) (ReplayFast.packedGroup 6 0x25405a803f08a609b419b8611108a464c2cd8dfe84db0ca470781bb802a10bc2d084e110c609b2002c095016a21f41cd801f100e08645e78465000a022c7e581bb1dbd001604584530652458c14e80051e810ce62688866864b0254025823105eb070c710423187361eea04ec04b0256070c04e41bb885e044600a801f064a16bc0f18265037502560488111012a39e2088c09102210886150839282f70cf47c7411192aa0d1404a801f02f604442f785eb04420c0c0fa81dd03fa128414382f502f9044600f887d04320884438829103c604441188f1c82230ce4216819d05fa3c7c01a8110844308841aacf1d21f2121487e422184420ce67908173220d08860ce9109090a3c7a0bdc345012a08842f5817b06723e220bdc5eb0bde0cb40fa811902f643e40cf8ffa82f707d408c803908a60ca40bd9106865b0c8419690f91c1e0d548834221868a0254110435792ce192c1948f8f221a1b1c790422190fa012c110832d21f2441c7c78f210c720d562298c4e865b192c1aa832d1f110d5604b86ad1e390d2e3258967066a0ca42ca4221932221f40e48085055208844b3864b0652135419a4349a31a3e1a1a2c0950687012c73a433d8b963e4a04bc45307260cd41d0809686733e3c196c19d1f190c8e00a8e0a864310b42178e0e845700e401a8eda83ab106425d855d1c25028601c81d4806700547084031806200cc76a409592aa02540508e96812b02841158125012a07d408c82c99d36067c71d4095824a007c0c3809510e20a4413781e309620b2479a8231885e08c2164c42d033e124c1dc834f1dde1cb42978b48812b02548a381a71e69025670482d9033e10b400a8485104e2424811852f012a3eb2092c04b1d0d028600f80a101cf07d45fe81dd05e2039c191817c81cf07f417a40a181ce0284190812502e63cf2092c31d08ae0fcc2168733074e04941ee8001002a112c1648cd519ae1582191c2650df60952190c0a104563a9218fc04b1d11039e0258e89014308ac07380a0846300d40dd40e78f0221c452681ef01cd087e012831e81cf06b400f818715b607f416780e6823f019c08f41bb802a044419140e78902074a050c0e70456007c11880a1037605cc10f819d1e863f1443e82f78bc246320cec3f30e660f74000819c843f203475f40a18462087c101915922be067c242903b062a028210fc45300720ca48ac821f22ad08c60258231059605b416842cb80963a4a118d127224a0a741a440e78456007c17b82cb01ce21f40fa85e1023246340bd8e29033e38620bdc3f3101a184475e8e41109647cc4f940e785960fcc3988173003e05ec2f08e0f231a203476f80e71dc105ee025844105960fcc3988173003e061c20683211bfa46341188961030610b40d6817b1e810c864068e0e8597007c0c383210bc2463416581f502323ad47588a011c7d0c8600f887d059600941188183030a0c7e17582af063d0b2e7068eb51c4e0b2c75842f78456012c00f82f70bc2463419081f50232388430b8e38864317848c6811f8096047a17bc04b003e061c43e811f004a0bdc118829503060614175831f8ca2120208fce8d1c42047c70342f7803e100a172ce23000a3822170c137004a0362050cf3f1f82028481d417b87e617f43ae817b052a494c37284dd0dde227c55a417b831e05ec3f484dd110217ca0cec3a7093a067216bcfc113724562073c4bb01cd08ae0e4822b10e207bc36e8781035a062e0c58ada857f453479d9149090a44fa15ccf972226445c88a8f27086618b2115c1c90bd6264404282a90616007c2f581e103be07f456d81ad0456060a037cfa302c600e44184005802a0012035c633147e18da025c06f0016012c2c685f1057d012e025806f00160afa025c641009601ac1ef8e76856f14bc14f404b8c82012a107c29d1d41012e035804b004217c4107831c84430c2c2fa875f043619c406f868708d6167c395420f89e23a82025c5f110fa01bc1cb85f10bca180c5e7899124b2061c099806b00420bbc90b822700960e3c7989139041e015a025c3970bca180c92c81870442012c8104221859e046411c822080973d3480f804b20390aae10e81dd198e09463d7848b13a901ae113806a843326440e4808509421d92035c06f0016020c2f8887d00d506ae09c8a5280d7061c037800b010604cc0d583df0be200840358991023207bc11082191f1625747ca413382660942035c1ab00de002c04185f10042061c4c8811903de08841558187004201bc00580830be206ac4c8811903de08840358ea7023e382a035c06b1d7e047c70a4221859e0e5c92c8553044220641ab41ab80de002c04185f110fa06aa118c28704610aae712806b1c5d09fe2a0829e8357086471282190356150470c41ab80de002c04185f108ca06aa118c22b03021f6c0e9422b83de1f8c36e8b7c843301bc005808303ff17c439a418d8be20f2a099c39703a204cc3c040df808e19da05ec18f031a0a540fe836880df037c497806f099e037c3d88cfb091e00843ef80bd0885066e3cb889d1261050e76b8fa91e9a0b847d840df80de07fc1cb8021057200841cb918d00de00fc06f8143103e066c73b81a98386387a0cdc03f05b2066c0e189090d163a820cdc7790715050e063806e81bf01bc267882b115a1014010853b01be13e418680bd8b06))) (q (ReplayFast.packedGroup 6 0x204001801f05ed000e02580031cea012c00180810bd617bc2ef8187063a205c22b80c1028601ba060c26502f21ac2052c01f050e199a040c87d0182001405289910101029600280a50183012c0018e890096000c06080310442012c00180c1000a01140258031000a007c025831d05b20e4c20180cb069e1f2c8fc817f04ca093c06184a4819f0994065c31d0726205c12e893102fd0306060804b00063a22060c955000a012c00180c121e63e1c2bf90e881830b648fc831d102e007c0028403052a03040c181ad03162b6c3c381fd01d2037a060c991003e0994143821704aa0aa417882188007007c00180a7850207cc67280ce80fb0bfc06580a68007000c0fa807d000a061c0ea887d0007007c00182f71322000c002807d0103076409f407d803e012c06081f5149a050408e853703a601f48dd80bb0a4e0202060c01f1156007c06085e1231a000a03ec179050e01f2001c003064607a2060c005014a000c191817d003e060c0d6800303161e1c0e480e9018212c411987231d4905f64c8801f0006001414382d3063a1e547548e25197645bc0d682950302085c0be41d58bd6075207fc0ff00b505ee02381208007255400f8003050205ec0f9c58103ea08da0bdc0030502339400f80cf84c20c1c17f80a7019e10241544003803e000c17b887d02f607644c88003000a04fe33f81ef027d076600f82870902060a09fc4a1055204fc118417b8006007c0bd81f500b6074c2f091db03b9074e0fa801f023a026c4c88b390a0905ee00f800305ee000c00280a59322007c04a81370462074c0eb8b40800700140c380030bd605ec05281f503ab04f433f417b814a05060fa805b0a6e03fe1d781dc814b000c05285eb0bde012c07f82a1065a05ea07fc31d08ae058c0ea403783e62a22001c04b006e03fc2c0800308ca0e4a07fc037014a0014132829101fe080418e851f102e45345e490fc81ff21f41174037803e00dc0c181ad05b22b6c028818b23f207f414a878705d6037e06080bb0962078407f8ba101b900de4c880a504ca0a44143803710fa048415f81fd126a0d5201bc0a501be007c4c8828705a60b4473f8e83006e387a06fc01f13220a1c1698265000a0c742018817052a050410b82a8814b007c06f81d905ee007c2c081831322087c2408787094207841ac80a4843f264400f81830b02087c0e941d981be0a1c14684a103b205e40ee41d9850e037c14684a1000a076443e81e104770c5c1ac823191a208f44d141d9850e0a340e9c4a1024105f60f782a882430b1c0ee40df8096061c06f81210bbe17bc2f58143803e05f42048142837703a4053417d855e03a406087bd088d050e0e9817d03e61f8c15482c11619048600280df0b02012c0908003045e0b6448481428243061c00280df0242007c0c181ad009606ec17582df018202ec2238adb049207f407f81e08377007c0c181ad0f0e062e184818a81bf00141488287051a06ec06f4003800605fa06fc0df051a0a1c1488005003e061c0ec823106f6074c61b822f02a20752117c22f08ca025a118c317055208660f792a503010766146828704ca001400f82d3063a205c0a082a90582085a0a0c01f03de06040d682470476016c0ec82f104aa0d5a06fc287051a0a4404282a9000a0b0410b80df0402147c7d683a52045037e1328085055217dc06f887d0431037e18e88170bee011c3b0867101be1a1c23585ad02820da437782f1126e0f3210cc219045f247470f84651061086616886e3074a390a10bc1390612043c0838579015215542ce80dc8377177c2f5817903be07740fe8047037607e614a91dc83770f541ad41b5842e054600a8e0882430a443c088710bde007c21f8120827b007c1c18381051a07e44d44121830a09bc176836c823f10bc4a341178a7e21a2088c0e90ca1039e29f824a813b00d427e409596f200943308121027a1552048ced709263ea2002c091012a00fc04e8e77003e039c002809d012a02d42f585ef0a8e0e6c00f804b05a20b6446392ed235603b48c68321007e1194211852f095a21045bf84b109ba1d2c1d680151e723cd47998ed70d9a11ec79d875d1e6d03b601f8e86813b00142f58095013a03b4088842d1cf904461178e7a81db025405a801f01ce0c842f5839b038608bc3dd84650a9a3b6a04ec0950736007c025809d03860d2204ec095016a001400f809d01da0c0c0fa861b14561dac14a829d050e05f4176875b059503b604a85eb0bde0e6c00f815d0096047c8c6864d0e1a26ec67a8fa11f3a3b5414f81b50a5e045c7d1409d803e0c7440b809d03ea2ff40ee82f103fa09544c38ada813b0e6c00f918d0139001604a803f000a39dc0028095007e09b410c82311c46025401f80b510fa2a1407681510c9a38242178095007e0e6c088829a82a300fc07681870c1205440dd8f3682a31a0c0a8421984da001404a80b510fa00fc1cd801f04322f3c1928faf08ca0a741724325812a0e6c5e7826d000a02d443e8a85007e007c076832508263cea192c42f0d7a0444199426d800a025401f81248377145c29785cc800b0254002826d037608c419284531c3d0c9643e8e05085e313c73d41bb812a001413680b510fa201c10c864b007e259c194808b200206ec791426d8686001604a80b510fa0c94002823108ca09b448e839284db) (q (ReplayFast.packedGroup 6 0xa5455c929a815702ac86090c90b9a070c2978f7d039e00d43138f10815702a40638e6681531b0c16891811cc6005c216866d122a12c43fe90bf1aea35dc0c883ef0ac22bc2052c0a502ba009c73040a581ee0292053c035015102960ae80271ce2057401380a5014e3992054c7b51e15029e1cb8021014e02a48c68f7e815311d40e190ca814f114405380010b1e084473340a780420e5c8c682d92466242421d8f81103e07441418f78814b057401382d9014a029c86590b70736005c3378f130d8a24247bf40a785b2057401380a7215e42fc00b839b13323c2c36289091eed029e16c815d004e029c858839b01521b147ba83d71211029e16c815d004e005c0538e6707361b1420040a984ee0f1478440a782ba009c4a28e02814b05740138e6d02ba009c16c91ab25da0c743d2858f218242bc16a842d033e005c32c84b3096206f423782651a9a3c2c01a8b8110ba079c4a382350a7211340a483b881474744042409f809641ea048c39d063102160d983c912d501f609b823080df48cc31e40538bea17ac0e3856f0d121c1c31a4037806a3bd2019c72f02360bf2018c30506761982003d18d1f81001627f81971081000e001800524ca0a0412f839b003e33940f9807c800b000c1cd801f231a001c70f80070006012c01985eb073600140c3806f00720882003c031006617ac001839b000a012c0c3800700de0f0401f8393014a12c404880a0800f00cc0188287070217ac001839b000a007c0c3806f063a06ec02584570072001c074816301760abc2e684ff02020372018c0311c3e012c0188e75006e00c40c38005006617ac001804b073601bc04240378062061c00280330bd6000c1cd806f009600dc0bd8e75007e0d2a018c0530066061c00285eb00060e6c03785ef0062027c18e8817134e0a5420d870b0eb6032a018c04b00620e4c12e817f05f647149138163052a106c385875a813f00cc0c380050bd6000c1cd806f007e06d40e1800280a700cc0c380050bd6000c1cd806f0bde012c01b812103fa106c385805307820c741c982030f2a45ac14a875b00f5014e01c831d07261e5422b916b02c60a543ad40338066387c002800300a600cc01f804b10fa048c04f90e921e63fe422983da813f00cc0298005000621f40258085807e048c0428ffb220206fc87c408588a60cd4194894080a700cc001803f003e050402981c9050e2d0405281e30962192c02582a105b20bf49768e75075603543218f1e80a7007c01f814113220b4c053896705520c2409c810f0a5e049a019c05301be012c0198005030e014c00f80851f4a3d2c04f818504ca1bec498409f810a014c019800500963e947a582fb0006012c04080c0810b0014029804b006621f40188187003e02140678184810b000c01f804b0102201c743887d000a007c025831d0f2a205c04285991662058a042d019202602cc80b40538066000c01f839b003e012c0a0800f010a0e240e4828701d2029404f840d0306131c26581ad05be030c220830d00a2014c14e8c4b1d2502160258033000605044c880a705520c2409c8085021e3e7415b8ed4810b012c0a08003003e26441698039000a00fc18480ab02720ae408781070a5e153c3b1845313f2109426e885b22e602f40d68183015203741ae81208067021401980a301be02140c3801f030a00cc00280030146264433f81ef0fc60aa45c2813d027d028e0258003007e05041e080a3014a12c4048c0910e4208ca051c0031322028c05382a8806702dc01980df96720762019c085030e007c0c280b700062644002804b10fa19fc3f181ef05522e1409e831d01be086c019413d89fe1ff428686e6816f000c01f839b003e003c042804b0282103405b813d07120a1c07480a5013e060c26384cb035a0b7c0618441061a014c625820f00a104f605b80031322029c15480ab027902de001803f0736007c00780850096050420680b707120a1c07480a5013e060c26384cb035a0b7c22080c3061a014c62582d900a246ac14e81b105ad014e34680530931030e27c813b01b902de0018991014e030c15440a78736007c00781ef077502164c881c9010a0aa405380a3000a000c01f80b71e9a3ec417d91c501023eba05bc005000602dc09fc31d102e032e70c8e31052638ba05bc39b24b238647188e291c5615140c840a3800600fc0a083090272043c29780a305e63ea2051c01f13220b4c002800301560c2409c810f0a5e0bbc92082d923560b444548e311c5e38a40518e2a814f07244c880050006029c04282a9016e032c09e80051322000c01f831d10fa19fc0a881e30b32408c80f9027038a3bba09ec991000600fc00f814105a60c2418e81390f2a043c297813d119a3cdc14f9144827b452c35e8f3a8197030c00f804b063a1e5440b89171662032a06fc8170f2a007c02581e105e2032c14e8bf1158e45a2019c79510fa00cc46680cb82c6166472340339c8600cc1718ec281870c2409c8471021d02de001803f0736496400f81c91322021415480ab03860c74061859902a202dc3fe40c3a03e0f8481040ab861213fc3fe82c1027202ac06e40c1a38a3e8a053c4d110e21e043dc833902d60cec4a1408187362f3a03dc039006a3b8a001c01f014e00140c380810bc217ac001806f83ea2ff4987813d03ba19f403d81408007) (ReplayFast.packedGroup 6 0x90c15482af0221001e003804b0c0217f42ff80070122024c73285df013a1cd47c1409d88ea3872049c6010bfe39940498601000e17f404e80a9014e3c5a054c5e30aed027604880070bbe247a049c0930c02392a049c0910c0217f400380230bbe02744ae85e30bbe1cd48c68f8281231804733804b000f024c00380a90122000c839831d05f21cf2049c0070bfa3a4c00380a90bfe024c05b80bd800641c40059118816f024c00380a9000602f405b907c817b024c00380a90133002c74a40938bfe024c05480070122026418e8795018e06cc05e8bf10185031e001907111fe056a061cff911fe43a204cc091000e02a42ff861f063a0b6422b923321d202645dd4091800e02a400185ff0bfa17d488d9127222241d400591290122403c30f81a321d9024647f911a800f17d40038ea50152001c2f180910d46001c05480031ca50246001801712361b1404140078152000c2fe8091000e005c72e40078186024405480030bfa17d40039093033a4262003c0a90016030c04885fd0bea178c00383f30e7a25fc4278843079e2eac20b82cc800f45842bf855d1626001a061c0910152000c2ff85fd0bea02ec84286a3228502462ff80a90006024472882030bfe000c05d85f5018643dc30f82d907fe4072061c00301761a8a05ec9a1051102ee00b8e508123139405480030bfe17d41ee8091001602f4101861f017502f64598533207902ee459910a8123024434940b181620e4a05bc003010634440ac831105e2224483340b189ca0382055cfef033a3fb2054c09d015217f430080b70162024c2fa80ab09ca434c0ce90da815702c42fe85f50c02177c32680bd10fa0f7407780ab20b60c5400b80ba817b17f430080bd018605cc78b88b31e31030e2fe85f50c02030c7748f1702320b3c1b782390cd212c4360826f03f5030e00a80c18e6639aa05ec5fd0bea180432680ef01563c3c18a8015017734441af8f7a816f180405480b38a66398a055d0d311664352054c601216202a430090b10126005400b8f0d149a07b2054c6010bfe42fc2fa90c70e664322049c0930152180473340a9812602a405580b18c02398a055c6010bea02ac05883711cd102c62fe86011ce102ae2fe860121ca17d44c790d08153024c04ec5ff0c023992049c5ff01263a1c16880a90126000c83c800b226a17d489285fd22663a248c0816d013a2eea054c0931d1202a42fa800320ea002c89485fd224e0c7447f8817201e1bdc30f90ec8153024c0018e4f012602a42fe8e92815306cc00580931d1204b44ad8e95013b024c74480998bfe190c30f88ff1c71024e2fa80030bfe17f40498099227a45548a8908b07e606cc17e82d111020dca04cc0930bfe3a7c2fe85f51d6a0fcc34980030d4e4282049c093013208b404e40a580163a8a04ec0030bfe39440018083097617f42f183f313a6139436286291e0a039c22290a50e6e3f8a04cc0930bfe17f4001809920fe44fc0d987230f25026600187ab09f5024e2fa8ea50bea08b40018e5480e702940398919013101ce73080099cda05740028147001200840398b09039a39a47358e1d117a02ac152407382ba00140a380731c3a15c473940738012008458480048013001405280a902ba051c55d8009216a01cc85e87cf2172024c04e8f74812709ac49281451e1101ce1cc84af1eea00a4987814f1e110026305815d028e2aec3018399001217943e7809300e63df404ec351109202c2039c15d028e01cc1428f80812705740a38029124a024c36c81a71e21024e0ae8147157610b4039833f1e2901ce0ae826b10d2280425d82250a5e01e43968b48801305740a38abb0126002486e84af1ef90026049815d028e2aec4cd809d14ae00240398f19095e3b42049c15d028e180c0148925012602760ae81470c06065404e87d1140a127c1f384dd03ce0fb478c84c110d6322204ec09d1e32045c78a40a9800a0294301815d157602a485a90b30c8a0b6435489091e1224947ba40a9815202cc1518f7c81670b648d583eb1c3902a6014892501523c444e782d88153380c21a833e812743742928f1080af00fc73340059cda02940028e650152331c0638e6b05b247e48d5815d00ae399c0e0809280af114402b8f0d1e1e07041a680ab8e7201e2054c0ab016639ac22882d9235619b43ac80b7015102ce16c91f9235611440ae90b52162015c0e08f090127024c03c40ab82ba02d42e680650a5e0ab2053c0130789001605390e32186029486b8005216e02ac865857f052e3dfc3da8f128157435c87184ff0ffa23dc25886530066437a002c0a721ae438c86180a5002e10b439990cf000a432c29f89c710d2064c25890df1efe2184550881b04ca0a2c3a3819b094223ec6268ff0800b438c3fe80050962194c20a90de814f029405580a7218235fc6be90dd08a214fc2c2827105a209cc01a918115e20f3c271850e814f02ac36182d9235647e405980bb1ae235b4862853f191216143fa85071eee029c35585d3086210a422a8364817739cc22882d1230214fc2c282730962109c1e783ed160d02ce18e881705b247e48d580b31ae235b486290af0a7e32242c28017085a12dc48a84ed0eb102ce0ae8451038201e405990bd0cda064405bc49d0b6102ce29f8c890b0a0a642bf827309ba138c26f8d691aca3dd42188429199a)))) (q (q (ReplayFast.packedGroup 6 0x1406140cb893605740444071802a00e403840898112031a002c24d000902560178094816b032c0b740538712014a056c06f04f1026e001815a80ff207c056406d80ce020a00fce6300da2c2400f8e4a80db01b407180cf1c05002601f90b1073201fc2ff8603216e42ec05a8fe70c3e429c00484bd20a901fe01f90b1005a266c03f90a70136255482a407f807e01fc85885410d661bac7f3407f807e42c47848035005a01fc16c40bd8006061c0e58b35070202f206bc003001a056c30180f681a7073c85b40d196e62b0c2da40cd8076042a062c0070c1102d64bc90af216a08344cd8bc6813703dc301824d1576057401f83c7001202d425c80e50d65023e06f839280e310bc0f2405d87fa0e4a02dc7351c3900be017811d00b6026c06b84d700ba294c08483150aaa170c070805b01ae1364080802f00ba294c18a811d021214bc17884b10032026c025808901063874737803900e2109c211885910be485c44188e5011e09ac40886a521921cbc866408fa15223ac8564071823a0174084805b01ae135c0178a53062a15542e1809b00321cfa02ec05b01ae026c0258397023a006409493090276387413a80390872017404780c5059e07f407d8070818b040402d80d709b200bc42380c5020604ec13a870f03ea49dc17480d101a610e400c811d00ba026c0f8849516ca012c0418497019a039c10281d70ce201ca070c805150622ea06bc05b108e082406282091a9a0b9c04d8a5306020c2415480ef03e203fa04dc7b500b700bc00c80cd0136016c044878506a5026e066802f023a00641048103013607c40fb82a905ba0a2c17088d5116a136a04dc2090a6e038408a405b819a047400c80e901ae0c0415481f10c36016c04d842a81af03a40668a5511b60aa2066c3090355010e33a83f70ce500be31380cd098e132c2678019023a03ac18680e103ea033426384cb0032133c08e802f01d60c3407081e317c6094c2688101021e040c132874324ee0b741bc804301a60ba408387dd01ae1f0c343805d092a18ea06bc0830ed21b9c06b8aa902ce000455d825907c9041e26384cb061a038400c8be3021e040c13284cf0106078c083404380860422087c0e9018a294c19781f10589041e18e87e7155219140a5402f803200bc06684c70996133c08e80eb061a07d4070c05b092214da066c01917c60404083862701c208240668d16820f04740fa88050a6e24bc2a488d282030c3c5298ce303c207c40fb836319b20aa207dc7a905dd03be08e801900ba090c29b40e788e6294c2d185550ae60314104404783ba077c180804681c300640b286631a9901fe8d591f900fe109206fc03b14b9016615481f100b10376167821d00e503568c68e1c819f0ac470e40cb88a6116486140c780e6030e0b09056817b1ae45a640bb83fa477205bc039012d02b600388e080db1a140414033806601b470e40338066155c017406d807e388c036800300660e6c17e82ef2326485c0568e2b02262fac30f8e29068238840b48465182d02b60568e310372022c032803504d237f2036c0030066179c1779217073600cc5f58e2b015a38c401f8e230372187c0324033806601b40258e1c8147000c04182fd0146389a036c02f070a00ce0198e1d005e49540198e1d00da00ba019c15300660a5405d80bd016d02ee05d8392817b09a405e40bb8006020c00b896b1f3500ce716818704be02ec13280330006020c17e91d101861c9c7ce40c38006020c5108f9a817b000c04182fd23a20dd40428f9b13323b6a05dc25f0006020c0c38001051238b401982fd23a202147de40b7800616ea019c265006602b47184033807e387400180830e5e0b6401982fd063a0bbc91984b111061e5492084ad09561a8429784dd0a221e6438b82f1068e098c14a80b71f2e0f440c7916b03420f4c23c83f9035e19541038850816f00cc25884ad0a5e1e641788263052a0bf418e879523a2000c0418aa903c6076a056c0b7005e0e1401f80bb1f2e02dc05680bb007e3ea401f80bb063a0fc42588c31081e3d3205dc0b7005e0e1471080b7005e007c0ba80b71c4e02b431f40b79c3a000c0058082816b42bc1938f748153029c12189e680fb087403e40a7989a24a44f3409f872e008c8c6409d889205542eb4093a2d6099412d406f80ca001c006405983ba0c4c0ef4027804e0164017401d803a00c6018800300160584041821d059e056c01d839b0006020c55883928063000c005816101060874167815b1a220bc401881310a8214cc448809e8063002c0018161000e020c688830b043a2bcc479875d0f5e094433b8689089207ec3b584eb0dfe1374372806f07a50076001800b010600740a3803102b62c2400880030106012c492809301f61172049c00320ee1b2c77e40318016000c04182cf041604640148399261e00c40fd401d8016000c840870d0126012c05e842d003a062405a8315059e046483f81e307720c7416c87a523f2128c77f8015006a1214318401d8016000c840870d009602f416c803b25da46ac501801d0176305a049c0030016020c386864d064e23cc10e8d110126078c16782f102b600ec04e80bd085a471484285fd0eba1ebc33b867908920ec204ec0030016020c68882f1064e0aac8e290848127020c84083272129024610e88f31a22279c0128af30612) (q (ReplayFast.packedGroup 6 0x2601880430c4e004c0128005001601740fe8009026e2b6402684a0801300c4002800300122882026c0e903f20362009c0050016004a021c39b231a00440128043000a00c40058027009a134468b87b90d8a1ff4009805d00a604dc56c84a1051603a405f8651052a0152029c005025607ac029405d83ba078457980a90475004e10e801300790136013804f1d21010e021804f007e3a0468b84dd0b6239fa021c0050062002c1cd88f3043a3444579918d00861a04230804d1345013e038803100e6126c002800300ba0d84027803f00163a1416c91ab0092387a039c03f038600cc038c0050936000c02e836100760e6c8c680110b0d017601f805d03860b6c019405d805e00c402e804f0cde381202ec04f000a012c73a803f05b60bd202cc2951011013e01f80050006126c02c805d0386013c0388360809f0164002804b00620c6c8e180b9009d01c6002804b073638843fe84ff231a02bc307405d806209ac02e805900cb0b2c002405d92ee001202dce2f0d8a385202cc4ef006100fe002804b09360014001805b06c200ec01f8e8705b2016401f8e9a80b700c401f802f01da26647044059a3564bb40188017182d015e0b3821522d5015600280bb03c1014e01f9117048a44ba027c005013200c2021cc4d03322342018c0050006020c02981611a22087457988f3009e010c02a803103f60dec12189e7062d01560028003009e3932029c0050006095a027c005000600fc02781611ca1013e00280030106189c0028003007e013c77f8593009641c2027c49b000a000c30f83610076020c10e8af311e60c4401380430c56013c2ef89d9013a19ca027c043000a000c013839b0c562fac7278005000618fc72a4043800a000c3138082807b0874468802515aa010a01bc01700571a8c002402780960012010c31d0fce021200fcccd16f2198428082b48037169c372835b0565005617f830700b1004e3408230801f005c17e91d103ce10d424981670d3a0ee2004c03b00f200da002c009000a003c1a9821300560af42f191e2801f00144828009804e001600f8015002600241e3800f1c3a00e400d8005004239c4058807f1cc5008600a801b00120f1c00f8005001e38742298039002603241eb814d04520394739401b80363982007c01f001e004c00483c700a6008406187370045008600f800f003600540098053004201cc011c025026e344410e88f315b20c2411889e7189a186c027896508ce0aa40848d79128615542b98cda803f008c01e8057003e003a011c02300aa00243948e6a804700f401180130bde131201ec05700aa008c004803d0aba42dc85a845109ed015e0118e630012004c2f7887d00ae38740388e0280af004c2f7887d001e087447981ef014d015600985ef006a297a007c05500ae005400d8053002600241e38089001e00441eb85ed019239c427280d080af004c526813307f9015600983930076037c526800e8037004c0db861f003600547318533001d006e28a8012802b014c733401380a6399c7378055002a00241e380130186016c02b8e1d00ba006c0328097031a3f9a032c009078e004c00a80c31cde015402b805d003602d470e805b0a822a1c42f91f313e604bc258807501a5017600a8009078e02d470e8e6f00aa004c061805b00ca150402e8a8710be47cc09784b109a6004403ac5f1044501960048e6f00aa00541e380130186016c04b81ff1fcd015e02d800900ae01947f88ee9013e3f9c21780da80cb150404f800900bb073c7898075216d015e02d800900ae150449781cf216e280486b40579fe23fbc394805680b7000401d80df0656260402bc7b51fcd005602a80131cde00540418fd311e6015c82a839715621b4a02bc0ef115d005602a8e6f0046015c43e805b1fce3ba400a808e80b721f402d8195115d016e43e90b504fe3c2202bc0090bd602cc0558fe68047008c1cb80d5004617c41e5800880ab004c00480e700aa015c2f8822700b5015e01e8009078e030c03e808280ab039c01a803d00b9007e0178f128027007c00980e7003e005c008815d0012003c2a081051c3a1324731401f82ba007c38680550da602b202ac01f0dd60a8c06e8e1c80431bac00483c70e6e032a00fce730a7e39bc00f88691cd5007e29f8009020a019470e400f80f201bc7f840099cca00b4732801f0102003c0de80210f1a0022010c081001e06f402b8e650042033200fc01f1cc9003e732800f003f05dc00f400f816e39941cc800f010203047398119062a031c297810d00aa0cec36f40c79cca015c03983271c3a014c0038399001e004425c40c19cca015c03983271c3a014c0038399001e004415d40b79cca05dc004830f0dd639cc07580570a7e0a9c07a8e6e80af015c73240819cca02040ae801e810319047324053807e3994070805300cb089c7314053816e387406388f3073a019472581f507fa014a032c01700a7014c0608e6880a7014c0328e4a80a7031c2fa894f016e387468888f3065e020402981c902f61dac071855880cb031c2fa894f016e387447981e302ba069413286470c3e1d440328e7301c61e3a077c42d032a07d482e40eb885e039e0178e0281c710b473540c781c639b406380e700ca0b0c1888e7281cf070c16d8e1c818f00fc06380e387361eec070c1c31c39033e920871c800b) (ReplayFast.packedGroup 6 0x14006800b0b6625a41788295003d0056002802d001a002c0038027002a0b6401080170006003c015802f0afe0094484402f85de490417e888319f23e9467a853f04ce00bc050803e8057009c007802d001a001400a85b305e2008414a800b002e007e004801e802b006c0138014804300b44d380048037005c01580270bce003c37e8005004200b4006800b003600dc14a8031142e0a3c52240378dfa17dc00286e909ea102c05e83890482011a018c2af05821f5a00dc5f7000a006c14a82af0582285c01882a9048201aa018c0050006061c1c181cb00d500ae002800d000e009c0018e8b1c72004c0154021800a001c01381870006005c3e7864501e60144002400d800a012c0028003002e001c7ea8009000a000c0039073001a419c041802f004200cc01480130c06157c00e80610a7e41f2010c0050006020c0488160802f00140258017004100b600680050096001c73a4021800e003473a4017800a080c0038064801b003400b8327004e001c010802380723882010c00d005a0e6402f40178012009c00b8019800e3a2200bc017001a249430f82d9000e009c0068b09002204ac1664017804e0c440038e211d1e15c474a400d801200340198311000e009c16c83b72356005c89186f51f32012401c8105001e14bc693812916ce01da00bc0070066009c00b800d1c41005e0048311000e04142bf8475008a4a9c89b4015800e3a42007c007000a000c037807920250036126803d001a00140038003001e012c7278e071d1a079c16c831d01e21f9c71c84b502cd0036002800d001f055c00a8614801b000c025862a800f001c007800d000a000c188804d009d003e004800500060034729830f005e03d4705800f1d550036006802f000a006416c83110006020c00b890900ad00360068005000600640418017062200844cf899b00ad0086002800300de057a006c0050006006404182d923f248cc18e8017062200cc00680210082391c01980050006202c11f402188da38c454d8e2e801b001400c80030106005c95380210bee14cc006402185fa47440018083010a0b6405180691c7d006612680050032008401b85330aba4a9c6ff4021800a000c00c832705b246ac010861f02bd00862a08a031702383a00cc925049a001400180330032010c13e4019800a005c0108003005e14cc11f40078012001400380531cf2047c702802f0a6638da003c009000a000c0118083000e05840198b091ca60064700801d023e397a011c02300320014011800b05b246ac00b8003005e00c448a804f00061ecc06b808d066d013e00483610f1e3aba018c023005e001400582fd23a20b643e48003084e00c40f18c63009a06cc11f842d007603e47608ca7007d00c6031803103bd0136004842d1d4d008e0048005000e000c0118e0b009a3aa2007c00f1d4d01360a389450065008e00282d9002e002c0038023006619bc20c91ab2466384470b845114f214fc1cf841c8047005c00282d9121247e48d5800b01ee180c02b8029139e385c29f8c891c1e25f43ac4007800a0134011800b002e013c16c80551212001c019832700af37f408f8e30800f002400b800505b224249198007000600ac299883109de1064101800d096211bc13280571a2208741788059244d015e115807b10c238b202ac04d009e00240118017000a161c01a8e0a809f01340118017063a00ac0028003005e103c11f4023801200140018e5300120014001801d010614cc04d8e5f04f6008c72d404d801239e40048005000e000c2ae8533001a00bc70240218042001201fc31b23e6161435585d3191215a42c884770a0e20cc4328437072500ce002804b00660014001803f005e01bc03c9020807f3a1c002878d007d00ce0198e86808300146718a5b03c607f418e81a50f2a024a019c03300820bbc90b853f17023822020c041014a0012020c005007f000c728403d800a00de00480371cf2002418f80090006394c1888003144200ec1b08009007d00de01e8037008201340278053800639340058e84809f0024272853f02e22a742248e7f094a001c688821d0cee21bc178874b019d013618888b3010e01341878d110096163c898404d8012000c0c3800d011a0312020c125007b00dc01e8041005e0b22020c00309ca14cc1ee8040808705844808e4c808300bc11f403d807a00da01fc30f012900f601f8e09007a00d421786ab1d4500fe00184e50a660f7411f803f06220c3c68888b30b623b1201fc0031c9a002c459855d1e4900f600183110016393201bc00300ce3a0c02580371d26178c299861f001900de0258e930aba016a019c0091d2d00c6198867e804b00bc0204013805e18aa004c00902a60014025849b000a000c00480370c3e0d8401d801300660094027803f0062002c1cd91350d8a151401e84490bae13748cd40378012004c0198025000a00fc1cd803700960b6c362812b011500de0128009009e001402581532259009600480050062005c01286f917ca099414a831d0fce1e5402b4025800a126c00183610f1a00c2004c03f038600940048f8f0012001401b82031c5d00de004804f1c5a207c0188043006e3882021c009009e38b41cd861d1c4d00960048013009e38b440f8e21004a00c40028009002619b425882030ffa38ba012c03f001206a2009c1c3007d))) (q (ReplayFast.packedGroup 2 0x4002800b001200b400680071d2a150c17d831d05b20d3c3e5881723f2095436784a4801300140258009003100360048027000e3a240068005000e009c001800f0026008c1c9400d802e0054019860300360014006800b000e009c58480290022007c89a853f00c200d44928f2a803f005c013800f005a) (q (ReplayFast.packedGroup 1 0xb400482d923f246ac18e87cb00da003400e803b0a821ecc212889b025e41f423b85690b22141c17d85bd0cca04d407e4001801a1b4c002804b0022) (ReplayFast.packedGroup 0 0x140258007000a000c0008d491a8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39299 : (runProg 6 (evenMask 217) (s39299,get4 s39299 0) p39299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 53] [63] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h37 h50 h51 h53 h57 h68 h69 h74 h75 h85 h101 h117 h118 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s39299 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,(R Z7439 u118 118),(R u1 Z4 1)⟩,⟨(R Z1169 u21 21),Z5069,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1850,Z5793,Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R (R Z6717 u4 4) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z3758,(R Z7534 u118 118),Z343⟩,⟨(R u74 Z1341 74),Z5271,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2047 48),(R (R Z5972 u4 4) u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2864,(R (R Z6836 u4 4) u68 68),Z2864,Z2864⟩⟩,⟨⟨Z648,Z3886,Z7704,Z648⟩,⟨(R u85 Z1500 85),Z5415,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u75 Z2234 75),Z6142,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3093,Z6952,Z3093,Z3093⟩⟩,⟨⟨(R Z932 u81 81),Z4641,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1648 96),Z5668,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R Z6432 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3318,Z7104,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3575,Z7457,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1199,Z5140,Z1199,Z1199⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),Z5823,(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨Z2667,(R (R Z6738 u4 4) u68 68),Z2667,Z2667⟩⟩,⟨⟨Z403,Z3810,Z7564,Z403⟩,⟨Z1382,Z5309,Z1382,Z1382⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6006 u4 4) u68 68),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6854 u4 4) u68 68),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4169,Z7752,(R u74 Z704 74)⟩,⟨(R u32 Z1530 32),Z5503,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2275 112),Z6308,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3147,(R Z6987 u118 118),Z3147,Z3147⟩⟩,⟨⟨Z981,Z4721,Z981,Z981⟩,⟨Z1725,Z5706,Z1725,Z1725⟩,⟨(R u112 Z2430 112),Z6532,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3372,Z7134,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z261,Z3639,(R Z7480 u118 118),Z261⟩,⟨(R u96 Z1238 96),Z5178,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z1973 u101 101) u118 118),Z5851,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨Z2750,(R (R (R Z6788 u4 4) u68 68) u118 118),Z2750,Z2750⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3842,(R Z7600 u118 118),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u75 Z1405 75),Z5368,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2159 u10 10),Z6042,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2998,(R (R (R Z6877 u4 4) u68 68) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u75 Z768 75),Z4349,Z7781,(R u75 Z768 75)⟩,⟨(R u32 Z1573 32),Z5549,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u37 Z2313 37),Z6352,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3191,(R Z7027 u118 118),Z3191,Z3191⟩⟩,⟨⟨Z1019,Z4862,Z1019,Z1019⟩,⟨Z1761,Z5743,Z1761,Z1761⟩,⟨(R u112 Z2473 112),Z6596,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3437,Z7161,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3668,Z7498,(R Z297 u69 69)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5242,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2013,Z5871,Z2013,Z2013⟩,⟨Z2821,(R (R Z6807 u4 4) u68 68),Z2821,Z2821⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3868,Z7628,(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1445 96),Z5393,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2197,Z6096,Z2197,Z2197⟩,⟨Z3045,Z6898,Z3045,Z3045⟩⟩,⟨⟨Z904,Z4556,Z7842,Z904⟩,⟨(R u96 Z1605 96),Z5581,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),Z6400,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3255,Z7085,Z3255,Z3255⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5007,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1810,Z5766,Z1810,Z1810⟩,⟨(R u113 Z2509 113),(R Z6676 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,Z7408,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3539,Z7443,(R u65 Z19 65)⟩,⟨(R u85 Z1175 85),Z5083,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1865,Z5803,Z1865,Z1865⟩,⟨Z2626,(R (R Z6722 u4 4) u68 68),Z2626,Z2626⟩⟩,⟨⟨(R Z349 u69 69),Z3762,(R Z7547 u118 118),(R Z349 u69 69)⟩,⟨Z1348,Z5283,Z1348,Z1348⟩,⟨(R u112 Z2061 112),(R (R Z5980 u4 4) u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2873,(R (R Z6841 u4 4) u68 68),Z2873,Z2873⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4013,Z7720,(R (R Z666 u69 69) u73 73)⟩,⟨(R u85 Z1506 85),Z5459,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2247 48),(R Z6149 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3103,Z6961,Z3103,Z3103⟩⟩,⟨⟨Z941,Z4665,Z941,Z941⟩,⟨(R u96 Z1652 96),Z5681,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z6444,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3322,Z7119,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7468,(R u65 Z127 65)⟩,⟨(R u32 Z1209 32),Z5144,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u37 Z1927 37),Z5827,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2671,(R (R (R Z6743 u4 4) u68 68) u118 118),Z2671,Z2671⟩⟩,⟨⟨(R u74 Z497 74),Z3820,(R Z7583 u118 118),(R u74 Z497 74)⟩,⟨Z1390,Z5334,Z1390,Z1390⟩,⟨(R Z2130 u121 121),(R (R (R Z6012 u4 4) u68 68) u118 118),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2985,(R (R Z6865 u4 4) u68 68),Z2985,Z2985⟩⟩,⟨⟨Z724,Z4197,Z7758,Z724⟩,⟨(R u32 Z1534 32),Z5508,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2285 112),Z6324,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3156 u117 117) u121 121),Z6994,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R Z986 u81 81),Z4758,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5714,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R Z6552 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3385,(R Z7140 u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z272,Z3645,Z7484,Z272⟩,⟨(R u96 Z1245 96),Z5186,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1977,Z5857,Z1977,Z1977⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6792 u4 4) u68 68),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u75 Z545 75),Z3854,(R Z7613 u118 118),(R u75 Z545 75)⟩,⟨(R u32 Z1414 32),Z5372,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2167,Z6049,Z2167,Z2167⟩,⟨Z3009,(R (R Z6882 u4 4) u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4401,(R Z7789 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1577 32),Z5557,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2328,Z6363,Z2328,Z2328⟩,⟨(R Z3210 u118 118),Z7071,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z1030,Z4875,Z1030,Z1030⟩,⟨Z1770,Z5747,Z1770,Z1770⟩,⟨(R u112 Z2477 112),Z6632,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3447,Z7167,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z308,Z3686,Z7515,Z308⟩,⟨Z1314,Z5258,Z1314,Z1314⟩,⟨(R Z2024 u101 101),Z5926,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2831,(R (R Z6812 u4 4) u68 68),Z2831,Z2831⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3872,Z7688,(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1452 96),Z5399,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2211 u11 11),Z6114,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R Z3049 u121 121),Z6933,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z908 u50 50),Z4597,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1624,Z5594,Z1624,Z1624⟩,⟨(R u48 Z2359 48),Z6411,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3261,(R Z7090 u118 118),Z3261,Z3261⟩⟩,⟨⟨(R Z1116 u21 21),Z5053,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1815,Z5776,Z1815,Z1815⟩,⟨(R u113 Z2551 113),(R Z6686 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,Z7414,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3557,(R Z7448 u118 118),Z35⟩,⟨Z1181,Z5103,Z1181,Z1181⟩,⟨(R Z1869 u68 68),Z5809,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2647,(R (R Z6727 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨Z356,Z3767,(R Z7552 u118 118),Z356⟩,⟨(R u74 Z1353 74),Z5289,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2071 112),(R (R Z5990 u4 4) u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2891,(R (R Z6845 u4 4) u68 68),Z2891,Z2891⟩⟩,⟨⟨Z671,Z4041,Z7735,Z671⟩,⟨(R u85 Z1510 85),Z5477,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2254 48),Z6156,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3109,(R Z6966 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4696,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1656 96),Z5694,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),Z6500,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3326,Z7124,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3617,Z7472,(R u1 Z195 1)⟩,⟨(R u32 Z1216 32),Z5148,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u37 Z1932 37),Z5831,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z2675,(R (R Z6747 u4 4) u68 68),Z2675,Z2675⟩⟩,⟨⟨(R u74 Z501 74),Z3825,Z7590,(R u74 Z501 74)⟩,⟨Z1397,Z5353,Z1397,Z1397⟩,⟨Z2136,(R (R Z6018 u4 4) u68 68),Z2136,Z2136⟩,⟨Z2989,(R (R (R Z6869 u4 4) u68 68) u118 118),Z2989,Z2989⟩⟩,⟨⟨(R Z747 u11 11),Z4233,Z7765,(R Z747 u11 11)⟩,⟨(R u96 Z1548 96),Z5526,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2302,Z6336,Z2302,Z2302⟩,⟨Z3164,Z7002,Z3164,Z3164⟩⟩,⟨⟨Z991,Z4779,Z991,Z991⟩,⟨Z1750,Z5729,Z1750,Z1750⟩,⟨(R u48 Z2457 48),Z6564,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3393,Z7144,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z288,Z3652,Z7488,Z288⟩,⟨(R Z1275 u9 9),Z5211,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u37 Z1989 37),Z5861,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2796,(R (R Z6797 u4 4) u68 68),Z2796,Z2796⟩⟩,⟨⟨(R u75 Z555 75),Z3859,Z7620,(R u75 Z555 75)⟩,⟨(R u32 Z1424 32),Z5377,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2172 74),Z6062,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6888,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4433,Z7820,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1581 32),Z5562,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2337,Z6375,Z2337,Z2337⟩,⟨Z3228,Z7076,Z3228,Z3228⟩⟩,⟨⟨(R Z1039 u68 68),Z4900,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5753,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z6648,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3455,Z7171,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3703,Z7522,(R Z321 u3 3)⟩,⟨(R Z1331 u10 10),Z5262,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2028,(R (R Z5956 u4 4) u68 68),Z2028,Z2028⟩,⟨(R Z2835 u117 117),(R (R Z6816 u4 4) u68 68),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z622,Z3878,Z7693,Z622⟩,⟨Z1466,Z5407,Z1466,Z1466⟩,⟨(R u75 Z2219 75),Z6126,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3054,Z6940,Z3054,Z3054⟩⟩,⟨⟨Z923,Z4613,Z923,Z923⟩,⟨(R u32 Z1631 32),Z5624,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2364 48),Z6415,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7094,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u85 Z1124 85),Z5060,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1820,Z5780,Z1820,Z1820⟩,⟨(R u113 Z2558 113),Z6698,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3505,Z7419,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3564,Z7452,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1188 85),Z5127,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1880 37),Z5814,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6733 u4 4) u68 68),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z379 u4 4),Z3774,(R Z7559 u118 118),(R Z379 u4 4)⟩,⟨Z1369,Z5303,Z1369,Z1369⟩,⟨Z2079,(R (R Z5994 u4 4) u68 68),Z2079,Z2079⟩,⟨Z2959,(R (R Z6850 u4 4) u68 68),Z2959,Z2959⟩⟩,⟨⟨Z695,Z4148,Z7740,Z695⟩,⟨(R u32 Z1520 32),Z5482,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2261 48),Z6166,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6970,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z971,Z4708,Z971,Z971⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5699,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2410 48),(R Z6516 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3333,Z7130,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3632,Z7476,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u96 Z1229 96),Z5160,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1963,Z5836,Z1963,Z1963⟩,⟨Z2679,(R (R Z6783 u4 4) u68 68),Z2679,Z2679⟩⟩,⟨⟨(R u74 Z505 74),Z3829,Z7594,(R u74 Z505 74)⟩,⟨Z1401,Z5360,Z1401,Z1401⟩,⟨Z2142,(R (R Z6026 u4 4) u68 68),Z2142,Z2142⟩,⟨(R Z2994 u121 121),(R (R Z6873 u4 4) u68 68),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u75 Z762 75),Z4293,(R Z7777 u118 118),(R u75 Z762 75)⟩,⟨(R u96 Z1558 96),Z5541,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u37 Z2306 37),Z6347,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3176,Z7006,Z3176,Z3176⟩⟩,⟨⟨Z1011,Z4848,Z1011,Z1011⟩,⟨Z1754,Z5738,Z1754,Z1754⟩,⟨(R u48 Z2466 48),(R Z6582 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3399,Z7155,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z293,Z3661,Z7494,Z293⟩,⟨Z1281,Z5225,Z1281,Z1281⟩,⟨(R u37 Z1993 37),Z5866,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6802 u4 4) u68 68),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3863,(R Z7624 u118 118),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1431 32),Z5388,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2182 74),Z6080,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3035,Z6894,Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4493,(R Z7835 u118 118),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1601 96),Z5573,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2344,Z6388,Z2344,Z2344⟩,⟨Z3235,Z7080,Z3235,Z3235⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4916,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1798,Z5760,Z1798,Z1798⟩,⟨(R u112 Z2485 112),Z6664,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3463,Z7404,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z331,Z3716,Z7528,Z331⟩,⟨Z1337,Z5266,Z1337,Z1337⟩,⟨(R u48 Z2035 48),(R (R Z5960 u4 4) u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,(R (R Z6832 u4 4) u68 68),Z2840,Z2840⟩⟩,⟨⟨(R Z640 u9 9),Z3882,(R Z7700 u118 118),(R Z640 u9 9)⟩,⟨Z1482,Z5411,Z1482,Z1482⟩,⟨(R u75 Z2228 75),Z6131,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3077,Z6945,Z3077,Z3077⟩⟩,⟨⟨Z927,Z4628,Z927,Z927⟩,⟨(R u96 Z1644 96),Z5649,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),Z6424,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7100,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1138,Z5065,Z1138,Z1138⟩,⟨(R Z1844 u4 4),Z5787,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2604 113),Z6710,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3512,Z7434,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,Z7440,(R u1 Z6 1)⟩,⟨(R Z1170 u21 21),Z5070,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1852,Z5794,Z1852,Z1852⟩,⟨(R u113 Z2615 113),(R (R Z6718 u4 4) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z346,Z3759,Z7535,Z346⟩,⟨Z1342,Z5272,Z1342,Z1342⟩,⟨(R u48 Z2048 48),(R (R Z5974 u4 4) u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2865,(R (R Z6837 u4 4) u68 68),Z2865,Z2865⟩⟩,⟨⟨Z654,Z3954,(R Z7713 u118 118),Z654⟩,⟨(R u85 Z1501 85),Z5416,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u75 Z2235 75),Z6144,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3099,(R Z6954 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R Z933 u81 81),Z4644,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1649 96),Z5669,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),Z6433,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3319,Z7105,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3577,Z7458,(R u65 Z71 65)⟩,⟨Z1201,Z5141,Z1201,Z1201⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),Z5824,(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨Z2668,(R (R Z6739 u4 4) u68 68),Z2668,Z2668⟩⟩,⟨⟨(R Z404 u68 68),Z3811,Z7565,(R Z404 u68 68)⟩,⟨(R Z1383 u11 11),Z5325,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6008 u4 4) u68 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6855 u4 4) u68 68),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z707,Z4172,Z7753,Z707⟩,⟨(R u32 Z1531 32),Z5504,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2279 112),Z6310,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3152 u117 117) u121 121),Z6988,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R Z983 u81 81),Z4732,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1727,Z5707,Z1727,Z1727⟩,⟨(R u112 Z2431 112),Z6536,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3375,Z7135,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z262,Z3641,(R Z7481 u118 118),Z262⟩,⟨(R u96 Z1241 96),Z5183,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z1974 u101 101) u118 118),Z5854,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2754,(R (R Z6789 u4 4) u68 68),Z2754,Z2754⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3847,Z7601,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u75 Z1406 75),Z5369,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2162 u10 10),Z6044,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2999,(R (R Z6879 u4 4) u68 68),Z2999,Z2999⟩⟩,⟨⟨Z774,Z4353,Z7785,Z774⟩,⟨(R u32 Z1574 32),Z5551,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2314,Z6360,Z2314,Z2314⟩,⟨(R Z3206 u118 118),(R Z7029 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1022,Z4865,Z1022,Z1022⟩,⟨Z1762,Z5744,Z1762,Z1762⟩,⟨(R u112 Z2474 112),Z6598,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3439,(R Z7164 u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3670,Z7499,(R Z298 u69 69)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5248,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2021,Z5872,Z2021,Z2021⟩,⟨Z2822,(R (R Z6808 u4 4) u68 68),Z2822,Z2822⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3869,Z7629,(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1446 96),Z5394,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2200,Z6100,Z2200,Z2200⟩,⟨(R Z3046 u121 121),Z6899,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z905 u50 50),Z4572,(R Z7844 u118 118),(R Z905 u50 50)⟩,⟨(R u96 Z1606 96),Z5585,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),Z6408,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3258,Z7086,Z3258,Z3258⟩⟩,⟨⟨Z1095,Z5012,Z1095,Z1095⟩,⟨Z1811,Z5767,Z1811,Z1811⟩,⟨(R u113 Z2513 113),(R Z6678 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3491,Z7409,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,Z7444,(R u65 Z23 65)⟩,⟨(R u85 Z1177 85),Z5092,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1866 u68 68),Z5805,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2628,(R (R Z6724 u4 4) u68 68),Z2628,Z2628⟩⟩,⟨⟨(R Z350 u69 69),Z3763,Z7549,(R Z350 u69 69)⟩,⟨(R u74 Z1349 74),Z5284,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2064 112),(R (R Z5986 u4 4) u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2887 u118 118),(R (R Z6842 u4 4) u68 68),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z668 u69 69),Z4017,Z7722,(R Z668 u69 69)⟩,⟨(R u85 Z1507 85),Z5464,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2248 48),(R Z6150 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3104,Z6962,Z3104,Z3104⟩⟩,⟨⟨(R Z958 u51 51),Z4673,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1653 96),Z5683,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),Z6446,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3323,Z7121,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3614,(R Z7469 u118 118),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u32 Z1210 32),Z5145,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u37 Z1929 37),Z5828,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2672,(R (R Z6744 u4 4) u68 68),Z2672,Z2672⟩⟩,⟨⟨(R u74 Z498 74),Z3821,Z7584,(R u74 Z498 74)⟩,⟨(R u75 Z1394 75),Z5336,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z6014 u4 4) u68 68),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2986,(R (R Z6866 u4 4) u68 68),Z2986,Z2986⟩⟩,⟨⟨Z738,Z4212,(R Z7760 u118 118),Z738⟩,⟨(R u32 Z1535 32),Z5513,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2286 112),Z6328,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3157 u117 117) u121 121),Z6998,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z988 u81 81),Z4763,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5720,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z6556,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3388,Z7141,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z284,Z3647,Z7485,Z284⟩,⟨(R u96 Z1247 96),Z5189,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u37 Z1978 37),Z5858,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6793 u4 4) u68 68),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u75 Z546 75),Z3855,Z7614,(R u75 Z546 75)⟩,⟨(R u32 Z1418 32),Z5373,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2169 74),Z6051,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3018,(R (R Z6883 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4405,Z7792,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1578 32),Z5558,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2331,Z6364,Z2331,Z2331⟩,⟨Z3211,Z7072,Z3211,Z3211⟩⟩,⟨⟨(R Z1036 u68 68),Z4880,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5748,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z6636 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3449,Z7168,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z309,Z3697,(R Z7517 u118 118),Z309⟩,⟨Z1316,Z5259,Z1316,Z1316⟩,⟨(R Z2025 u101 101),Z5930,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2832,(R (R (R Z6813 u4 4) u68 68) u118 118),Z2832,Z2832⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3874,Z7690,(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1456 96),Z5403,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2212 u11 11),Z6118,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3050,Z6935,Z3050,Z3050⟩⟩,⟨⟨Z920,Z4601,Z920,Z920⟩,⟨(R u32 Z1627 32),Z5597,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2360 48),Z6412,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3262,Z7091,Z3262,Z3262⟩⟩,⟨⟨(R Z1117 u21 21),Z5057,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1817,Z5777,Z1817,Z1817⟩,⟨(R u113 Z2552 113),(R Z6688 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3500,Z7416,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3559,Z7449,(R u1 Z41 1)⟩,⟨(R u85 Z1185 85),Z5104,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z1870 u68 68),Z5811,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2648,(R (R Z6728 u4 4) u68 68),Z2648,Z2648⟩⟩,⟨⟨Z357,Z3769,Z7555,Z357⟩,⟨Z1355,Z5291,Z1355,Z1355⟩,⟨(R u112 Z2073 112),(R (R Z5991 u4 4) u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2892 u118 118),(R (R Z6846 u4 4) u68 68),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z679,Z4045,(R Z7736 u118 118),Z679⟩,⟨Z1511,Z5478,Z1511,Z1511⟩,⟨(R u48 Z2255 48),Z6158,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,Z6967,Z3115,Z3115⟩⟩,⟨⟨Z967,Z4697,Z967,Z967⟩,⟨(R u96 Z1657 96),Z5695,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),Z6508,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3327,Z7125,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3618,Z7473,(R u1 Z199 1)⟩,⟨(R u32 Z1218 32),Z5151,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u37 Z1934 37),Z5832,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2676,(R (R Z6779 u4 4) u68 68),Z2676,Z2676⟩⟩,⟨⟨(R u74 Z502 74),Z3826,Z7591,(R u74 Z502 74)⟩,⟨(R u75 Z1398 75),Z5357,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2138,(R (R Z6020 u4 4) u68 68),Z2138,Z2138⟩,⟨Z2990,(R (R Z6870 u4 4) u68 68),Z2990,Z2990⟩⟩,⟨⟨Z748,Z4236,Z7766,Z748⟩,⟨(R u96 Z1549 96),Z5529,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u37 Z2303 37),Z6340,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3165,Z7003,Z3165,Z3165⟩⟩,⟨⟨Z993,Z4803,Z993,Z993⟩,⟨Z1751,Z5730,Z1751,Z1751⟩,⟨(R u48 Z2458 48),Z6568,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3394,Z7152,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z289,Z3654,Z7490,Z289⟩,⟨(R (R Z1278 u9 9) u57 57),Z5213,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u37 Z1990 37),Z5863,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2797,(R (R Z6799 u4 4) u68 68),Z2797,Z2797⟩⟩,⟨⟨(R u75 Z556 75),Z3860,Z7621,(R u75 Z556 75)⟩,⟨(R u32 Z1425 32),Z5379,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2177 74),Z6064,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6890,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4449,Z7821,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1582 32),Z5563,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2340,Z6376,Z2340,Z2340⟩,⟨Z3229,(R Z7077 u118 118),Z3229,Z3229⟩⟩,⟨⟨(R Z1040 u68 68),Z4903,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5757,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z6652,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3456,Z7398,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3704,Z7524,(R Z322 u3 3)⟩,⟨(R Z1333 u10 10),Z5263,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2029 u101 101),(R (R Z5957 u4 4) u68 68),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z2836 u117 117),(R (R Z6817 u4 4) u68 68),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z626,Z3879,Z7696,Z626⟩,⟨Z1472,Z5408,Z1472,Z1472⟩,⟨(R u75 Z2224 75),Z6128,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3055,(R Z6941 u118 118),Z3055,Z3055⟩⟩,⟨⟨Z924,Z4617,Z924,Z924⟩,⟨(R u32 Z1636 32),Z5628,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),Z6416,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7096,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u85 Z1126 85),Z5061,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1821,Z5784,Z1821,Z1821⟩,⟨(R Z2574 u118 118),Z6700,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3506,Z7420,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3566,Z7454,(R u65 Z67 65)⟩,⟨(R u85 Z1189 85),Z5133,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1886 37),Z5815,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2660,(R (R Z6734 u4 4) u68 68),Z2660,Z2660⟩⟩,⟨⟨Z382,Z3793,(R Z7560 u118 118),Z382⟩,⟨Z1371,Z5304,Z1371,Z1371⟩,⟨Z2083,(R (R Z5995 u4 4) u68 68),Z2083,Z2083⟩,⟨Z2962,(R (R (R Z6851 u4 4) u68 68) u118 118),Z2962,Z2962⟩⟩,⟨⟨(R Z697 u10 10),Z4152,Z7748,(R Z697 u10 10)⟩,⟨(R u32 Z1521 32),Z5483,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2269 112),Z6168,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6982,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z972,Z4713,Z972,Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5700,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2411 48),Z6520,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3335,Z7131,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3633,Z7477,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u96 Z1232 96),Z5164,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1968,Z5837,Z1968,Z1968⟩,⟨Z2680,(R (R Z6784 u4 4) u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3830,Z7595,(R u74 (R Z506 u73 73) 74)⟩,⟨(R u75 Z1402 75),Z5362,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2144,(R (R Z6028 u4 4) u68 68),Z2144,Z2144⟩,⟨(R Z2995 u121 121),(R (R (R Z6874 u4 4) u68 68) u118 118),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u75 Z763 75),Z4301,Z7778,(R u75 Z763 75)⟩,⟨(R u96 Z1559 96),Z5543,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2308,Z6348,Z2308,Z2308⟩,⟨Z3181,Z7007,Z3181,Z3181⟩⟩,⟨⟨(R Z1015 u4 4),Z4854,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1757,Z5740,Z1757,Z1757⟩,⟨(R u48 Z2467 48),(R Z6584 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3433,Z7156,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3663,Z7495,(R Z294 u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5227,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1996,Z5867,Z1996,Z1996⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6803 u4 4) u68 68),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3864,(R Z7625 u118 118),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1432 32),Z5389,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,(R Z6084 u118 118),Z2183,Z2183⟩,⟨Z3042,Z6895,Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4512,Z7837,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1602 96),Z5574,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u101 101),Z6392,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3236,Z7081,Z3236,Z3236⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4926,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1799,Z5762,Z1799,Z1799⟩,⟨(R u112 Z2487 112),Z6668,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3465,Z7405,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z332,Z3719,Z7529,Z332⟩,⟨Z1338,Z5267,Z1338,Z1338⟩,⟨(R u48 Z2038 48),(R (R Z5969 u4 4) u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2841,(R (R Z6833 u4 4) u68 68),Z2841,Z2841⟩⟩,⟨⟨(R Z643 u9 9),Z3883,Z7701,(R Z643 u9 9)⟩,⟨Z1485,Z5412,Z1485,Z1485⟩,⟨Z2229,Z6132,Z2229,Z2229⟩,⟨Z3078,Z6946,Z3078,Z3078⟩⟩,⟨⟨Z929,Z4629,Z929,Z929⟩,⟨(R u96 Z1645 96),Z5658,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),Z6428,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7101,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1147 u118 118),Z5066,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1845,Z5788,Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6712,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3514,Z7435,Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3536,Z7441,(R u1 Z13 1)⟩,⟨(R Z1171 u21 21),Z5071,(R Z1171 u21 21),(R Z1171 u21 21)⟩,⟨Z1856,Z5798,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R (R Z6720 u4 4) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3760,Z7537,(R Z347 u69 69)⟩,⟨(R u74 Z1343 74),Z5274,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2050 48),(R (R Z5976 u4 4) u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2866,(R (R Z6838 u4 4) u68 68),Z2866,Z2866⟩⟩,⟨⟨Z660,Z3981,Z7714,Z660⟩,⟨Z1502,Z5417,Z1502,Z1502⟩,⟨Z2236,Z6146,Z2236,Z2236⟩,⟨Z3100,Z6957,Z3100,Z3100⟩⟩,⟨⟨(R Z934 u81 81),Z4645,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1650 96),Z5671,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),Z6436,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3320,Z7106,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3579,Z7459,(R u75 (R u65 Z125 65) 75)⟩,⟨(R u32 Z1203 32),Z5142,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z5825,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨Z2669,(R (R Z6741 u4 4) u68 68),Z2669,Z2669⟩⟩,⟨⟨(R Z405 u68 68),Z3813,Z7566,(R Z405 u68 68)⟩,⟨Z1388,Z5330,Z1388,Z1388⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z6010 u4 4) u68 68) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6863 u4 4) u68 68),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4181,Z7756,(R u74 Z714 74)⟩,⟨(R u32 Z1532 32),Z5505,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2280 112),Z6312,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3153 u117 117) u121 121),Z6991,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R Z984 u81 81),Z4751,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1730,Z5712,Z1730,Z1730⟩,⟨(R u112 Z2432 112),Z6544,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3380,Z7136,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z263,Z3642,(R Z7482 u118 118),Z263⟩,⟨(R u96 Z1242 96),Z5184,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z1975 u101 101) u118 118),Z5855,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6790 u4 4) u68 68),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u75 Z543 75),Z3848,Z7604,(R u75 Z543 75)⟩,⟨Z1408,Z5370,Z1408,Z1408⟩,⟨Z2164,Z6046,Z2164,Z2164⟩,⟨Z3005,(R (R Z6880 u4 4) u68 68),Z3005,Z3005⟩⟩,⟨⟨Z777,Z4361,(R Z7787 u118 118),Z777⟩,⟨(R u32 Z1575 32),Z5555,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u37 Z2315 37),Z6361,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3207,Z7068,Z3207,Z3207⟩⟩,⟨⟨Z1024,Z4871,Z1024,Z1024⟩,⟨Z1763,Z5745,Z1763,Z1763⟩,⟨(R u112 Z2475 112),Z6600,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3445,(R Z7165 u118 118),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z299,Z3672,Z7500,Z299⟩,⟨Z1307,Z5253,Z1307,Z1307⟩,⟨Z2022,Z5882,Z2022,Z2022⟩,⟨Z2823,(R (R Z6809 u4 4) u68 68),Z2823,Z2823⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z3870,Z7630,(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1450 96),Z5395,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2203,Z6110,Z2203,Z2203⟩,⟨(R Z3047 u121 121),Z6900,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z906 u50 50),Z4589,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1607 96),Z5586,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),Z6409,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3259,Z7088,Z3259,Z3259⟩⟩,⟨⟨Z1113,Z5020,Z1113,Z1113⟩,⟨Z1813,Z5774,Z1813,Z1813⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R Z6680 u118 118),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,⟨Z3495,Z7410,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3542,Z7446,(R u65 Z27 65)⟩,⟨(R u85 Z1178 85),Z5093,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z1867 u68 68),Z5806,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2645,(R (R Z6725 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨(R Z352 u69 69),Z3764,Z7550,(R Z352 u69 69)⟩,⟨(R u74 Z1350 74),Z5287,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2065 112),(R (R Z5988 u4 4) u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2888 u118 118),(R (R (R Z6843 u4 4) u68 68) u118 118),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4029,(R Z7723 u118 118),(R (R Z669 u69 69) u73 73)⟩,⟨Z1508,Z5473,Z1508,Z1508⟩,⟨(R u48 Z2249 48),(R Z6152 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3105,Z6964,Z3105,Z3105⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4676,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1654 96),Z5684,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),Z6448,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3324,Z7122,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3615,Z7470,(R u75 (R u65 Z129 65) 75)⟩,⟨(R u32 Z1212 32),Z5146,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u37 Z1930 37),Z5829,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2673,(R (R Z6745 u4 4) u68 68),Z2673,Z2673⟩⟩,⟨⟨(R u74 Z499 74),Z3823,Z7587,(R u74 Z499 74)⟩,⟨Z1395,Z5337,Z1395,Z1395⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z6016 u4 4) u68 68),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2987,(R (R Z6867 u4 4) u68 68),Z2987,Z2987⟩⟩,⟨⟨Z739,Z4216,Z7763,Z739⟩,⟨(R u96 Z1546 96),Z5522,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2287 112),(R Z6330 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3158,Z6999,Z3158,Z3158⟩⟩,⟨⟨Z989,Z4773,Z989,Z989⟩,⟨(R (R Z1737 u33 33) u50 50),Z5726,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),Z6560,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3390,Z7142,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z285,Z3649,Z7486,Z285⟩,⟨Z1254,Z5197,Z1254,Z1254⟩,⟨(R u37 Z1980 37),Z5859,(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨Z2787,(R (R Z6795 u4 4) u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u75 Z547 75),Z3856,Z7617,(R u75 Z547 75)⟩,⟨(R u32 Z1419 32),Z5374,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2170,Z6052,Z2170,Z2170⟩,⟨(R (R Z3020 u51 51) u57 57),Z6886,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4413,Z7794,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1579 32),Z5560,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2333,Z6368,Z2333,Z2333⟩,⟨Z3222,Z7073,Z3222,Z3222⟩⟩,⟨⟨Z1037,Z4882,Z1037,Z1037⟩,⟨(R (R Z1787 u3 3) u33 33),Z5750,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2479 112),Z6640,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3452,Z7169,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z310,Z3699,Z7520,Z310⟩,⟨(R Z1328 u10 10),Z5260,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2026 u101 101),Z5942,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2833,(R (R Z6814 u4 4) u68 68),Z2833,Z2833⟩⟩,⟨⟨Z618,Z3875,Z7691,Z618⟩,⟨(R u96 Z1457 96),Z5404,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2214 u11 11),Z6119,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3051 u121 121),Z6936,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z921,Z4605,Z921,Z921⟩,⟨(R u32 Z1628 32),Z5603,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),Z6413,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3264,Z7092,Z3264,Z3264⟩⟩,⟨⟨(R Z1119 u21 21),Z5058,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1818,Z5778,Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z6692,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3501,Z7417,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3560,Z7450,(R u1 Z42 1)⟩,⟨(R u85 Z1186 85),Z5110,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1873 37),Z5812,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6729 u4 4) u68 68),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z377,Z3771,(R Z7557 u118 118),Z377⟩,⟨Z1360,Z5293,Z1360,Z1360⟩,⟨(R u112 Z2074 112),(R (R Z5992 u4 4) u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,(R (R Z6847 u4 4) u68 68),Z2946,Z2946⟩⟩,⟨⟨(R Z692 u10 10),Z4101,Z7737,(R Z692 u10 10)⟩,⟨(R u85 Z1512 85),Z5479,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2259 48),Z6162,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3121,Z6968,Z3121,Z3121⟩⟩,⟨⟨Z968,Z4701,Z968,Z968⟩,⟨(R u96 Z1658 96),Z5696,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),Z6510,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3328,Z7126,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3619,(R Z7474 u118 118),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u32 Z1219 32),Z5152,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1943,Z5833,Z1943,Z1943⟩,⟨Z2677,(R (R Z6780 u4 4) u68 68),Z2677,Z2677⟩⟩,⟨⟨(R u74 Z503 74),Z3827,(R Z7592 u118 118),(R u74 Z503 74)⟩,⟨Z1399,Z5358,Z1399,Z1399⟩,⟨Z2139,(R (R Z6022 u4 4) u68 68),Z2139,Z2139⟩,⟨Z2992,(R (R Z6871 u4 4) u68 68),Z2992,Z2992⟩⟩,⟨⟨(R Z749 u11 11),Z4237,Z7767,(R Z749 u11 11)⟩,⟨(R u96 Z1556 96),Z5537,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2304 37),Z6344,(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3166,(R Z7004 u118 118),Z3166,Z3166⟩⟩,⟨⟨Z996,Z4816,Z996,Z996⟩,⟨Z1752,Z5731,Z1752,Z1752⟩,⟨(R u48 Z2461 48),Z6576,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3395,(R Z7153 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z290,Z3656,Z7491,Z290⟩,⟨(R (R Z1279 u9 9) u57 57),Z5217,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u37 Z1991 37),Z5864,(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨Z2807,(R (R Z6800 u4 4) u68 68),Z2807,Z2807⟩⟩,⟨⟨(R u75 Z557 75),Z3861,Z7622,(R u75 Z557 75)⟩,⟨(R u32 Z1426 32),Z5381,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2178 74),Z6073,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3031,Z6891,Z3031,Z3031⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4461,Z7830,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1599 96),Z5564,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2342 u101 101),Z6380,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3233,Z7078,Z3233,Z3233⟩⟩,⟨⟨(R Z1041 u68 68),Z4904,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1796,Z5758,Z1796,Z1796⟩,⟨(R u112 Z2483 112),(R Z6656 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3460,Z7401,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3706,Z7525,(R Z323 u3 3)⟩,⟨Z1335,Z5264,Z1335,Z1335⟩,⟨Z2030,(R (R Z5958 u4 4) u68 68),Z2030,Z2030⟩,⟨(R Z2837 u117 117),(R (R Z6829 u4 4) u68 68),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z628,Z3880,Z7698,Z628⟩,⟨Z1473,Z5409,Z1473,Z1473⟩,⟨(R u75 Z2225 75),Z6129,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3056,Z6942,Z3056,Z3056⟩⟩,⟨⟨Z925,Z4620,Z925,Z925⟩,⟨(R u32 Z1642 32),Z5644,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),Z6421,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7097,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u85 Z1127 85),Z5062,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1839,Z5785,Z1839,Z1839⟩,⟨(R u113 Z2602 113),Z6704,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3508,Z7421,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3572,Z7455,(R u65 Z68 65)⟩,⟨(R u85 Z1190 85),Z5137,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5816,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z2664,(R (R Z6735 u4 4) u68 68),Z2664,Z2664⟩⟩,⟨⟨Z395,Z3794,Z7562,Z395⟩,⟨Z1375,Z5305,Z1375,Z1375⟩,⟨Z2084,(R (R Z5996 u4 4) u68 68),Z2084,Z2084⟩,⟨Z2965,(R (R Z6852 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u74 Z702 74),Z4153,(R Z7749 u118 118),(R u74 Z702 74)⟩,⟨(R u32 Z1522 32),Z5487,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2273 112),Z6296,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6983,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z979,Z4717,Z979,Z979⟩,⟨Z1712,Z5702,Z1712,Z1712⟩,⟨(R u112 Z2428 112),Z6524,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3337,(R Z7132 u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z247,Z3635,Z7478,Z247⟩,⟨(R u96 Z1235 96),Z5167,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z1971 u101 101) u118 118),Z5844,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2748,(R (R Z6786 u4 4) u68 68),Z2748,Z2748⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3831,Z7596,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u75 Z1403 75),Z5363,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2150,Z6030,Z2150,Z2150⟩,⟨(R Z2996 u121 121),(R (R (R Z6875 u4 4) u68 68) u118 118),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z765,Z4333,Z7779,Z765⟩,⟨(R u96 Z1560 96),Z5547,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2311,Z6349,Z2311,Z2311⟩,⟨Z3182,(R Z7017 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z1016,Z4859,Z1016,Z1016⟩,⟨Z1759,Z5741,Z1759,Z1759⟩,⟨(R u48 Z2471 48),Z6588,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3434,(R Z7158 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3665,(R Z7496 u118 118),(R Z295 u69 69)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5230,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2002,Z5869,Z2002,Z2002⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6804 u4 4) u68 68),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3865,(R Z7626 u118 118),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1440 96),Z5391,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,Z6088,Z2189,Z2189⟩,⟨Z3043,(R Z6896 u118 118),Z3043,Z3043⟩⟩,⟨⟨Z883,Z4533,Z7838,Z883⟩,⟨(R u96 Z1603 96),Z5576,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2346 u101 101),Z6396,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3248,Z7082,Z3248,Z3248⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4932,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1801,Z5764,Z1801,Z1801⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z6670,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3467,(R Z7406 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z333,Z3724,Z7530,Z333⟩,⟨(R u74 Z1339 74),Z5268,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2039 48),(R (R Z5970 u4 4) u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2843,(R (R (R Z6834 u4 4) u68 68) u118 118),Z2843,Z2843⟩⟩,⟨⟨(R Z644 u9 9),Z3884,Z7702,(R Z644 u9 9)⟩,⟨(R Z1487 u21 21),Z5413,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u75 Z2230 75),Z6134,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3080,Z6949,Z3080,Z3080⟩⟩,⟨⟨(R Z930 u81 81),Z4632,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1646 96),Z5661,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),(R Z6429 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7102 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1148,Z5067,Z1148,Z1148⟩,⟨Z1846,Z5789,Z1846,Z1846⟩,⟨(R u113 Z2612 113),(R (R Z6713 u4 4) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3515,Z7437,Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3538,Z7442,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R Z1172 u21 21),Z5072,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1858,Z5801,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R (R Z6721 u4 4) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3761,Z7538,(R Z348 u69 69)⟩,⟨(R u74 Z1347 74),Z5280,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2058 112),(R (R Z5978 u4 4) u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2872,(R (R Z6839 u4 4) u68 68),Z2872,Z2872⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3993,(R Z7718 u118 118),(R (R Z665 u69 69) u73 73)⟩,⟨(R u85 Z1503 85),Z5453,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2243 48),Z6148,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3101,Z6958,Z3101,Z3101⟩⟩,⟨⟨Z936,Z4648,Z936,Z936⟩,⟨(R u96 Z1651 96),Z5679,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,Z6440,Z2401,Z2401⟩,⟨Z3321,Z7118,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,Z7460,(R u65 Z126 65)⟩,⟨(R u32 Z1206 32),Z5143,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1924,Z5826,Z1924,Z1924⟩,⟨Z2670,(R (R Z6742 u4 4) u68 68),Z2670,Z2670⟩⟩,⟨⟨(R u74 Z496 74),Z3817,Z7578,(R u74 Z496 74)⟩,⟨(R u75 Z1389 75),Z5332,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2110,(R (R (R Z6011 u4 4) u68 68) u118 118),Z2110,Z2110⟩,⟨Z2984,(R (R (R Z6864 u4 4) u68 68) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z721,Z4193,Z7757,Z721⟩,⟨(R u32 Z1533 32),Z5506,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2281 112),Z6316,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3155 u117 117),Z6992,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z985 u81 81),Z4757,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5713,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z6548,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3384,Z7138,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z267,Z3644,Z7483,Z267⟩,⟨(R u96 Z1244 96),Z5185,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z1976 u118 118),Z5856,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6791 u4 4) u68 68),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u75 Z544 75),Z3852,Z7612,(R u75 Z544 75)⟩,⟨Z1413,Z5371,Z1413,Z1413⟩,⟨(R u74 Z2166 74),Z6048,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3006,(R (R Z6881 u4 4) u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4389,(R Z7788 u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1576 32),Z5556,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2327,Z6362,Z2327,Z2327⟩,⟨(R Z3208 u118 118),Z7069,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z1028,Z4874,Z1028,Z1028⟩,⟨Z1765,Z5746,Z1765,Z1765⟩,⟨(R u112 Z2476 112),Z6629,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3446,(R Z7166 u118 118),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z300,Z3675,Z7512,Z300⟩,⟨Z1311,Z5257,Z1311,Z1311⟩,⟨Z2023,Z5883,Z2023,Z2023⟩,⟨Z2830,(R (R Z6811 u4 4) u68 68),Z2830,Z2830⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z3871,Z7631,(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1451 96),Z5396,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2206,Z6112,Z2206,Z2206⟩,⟨(R Z3048 u121 121),Z6932,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z907 u50 50),Z4593,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1608 96),Z5590,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z6410,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3260,Z7089,Z3260,Z3260⟩⟩,⟨⟨Z1114,Z5028,Z1114,Z1114⟩,⟨Z1814,Z5775,Z1814,Z1814⟩,⟨(R u113 Z2550 113),(R Z6684 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3496,Z7413,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3555,Z7447,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1180,Z5097,Z1180,Z1180⟩,⟨(R Z1868 u68 68),Z5807,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2646,(R (R (R Z6726 u4 4) u68 68) u118 118),Z2646,Z2646⟩⟩,⟨⟨Z353,Z3765,Z7551,Z353⟩,⟨(R u74 Z1352 74),Z5288,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2067 112),(R (R Z5989 u4 4) u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2890 u118 118),(R (R Z6844 u4 4) u68 68),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4033,Z7734,(R (R Z670 u69 69) u73 73)⟩,⟨(R u85 Z1509 85),Z5476,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2253 48),Z6154,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3108,Z6965,Z3108,Z3108⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4693,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1655 96),Z5692,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),Z6496,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3325,(R Z7123 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,Z7471,(R u65 Z130 65)⟩,⟨(R u32 Z1215 32),Z5147,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u37 Z1931 37),Z5830,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2674,(R (R Z6746 u4 4) u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u74 Z500 74),Z3824,Z7588,(R u74 Z500 74)⟩,⟨(R u75 Z1396 75),Z5348,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z6017 u4 4) u68 68),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2988,(R (R Z6868 u4 4) u68 68),Z2988,Z2988⟩⟩,⟨⟨(R Z746 u11 11),Z4221,Z7764,(R Z746 u11 11)⟩,⟨(R u96 Z1547 96),Z5524,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2295,(R Z6332 u118 118),Z2295,Z2295⟩,⟨Z3163,Z7000,Z3163,Z3163⟩⟩,⟨⟨Z990,Z4774,Z990,Z990⟩,⟨Z1749,Z5727,Z1749,Z1749⟩,⟨(R u112 Z2437 112),Z6562,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3392,Z7143,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z287,Z3651,Z7487,Z287⟩,⟨Z1255,Z5203,Z1255,Z1255⟩,⟨(R u37 Z1988 37),Z5860,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2795,(R (R Z6796 u4 4) u68 68),Z2795,Z2795⟩⟩,⟨⟨(R u75 Z548 75),Z3858,Z7619,(R u75 Z548 75)⟩,⟨(R u32 Z1420 32),Z5376,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2171 74),Z6060,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6887,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4417,Z7819,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1580 32),Z5561,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,Z6373,Z2334,Z2334⟩,⟨Z3225,Z7075,Z3225,Z3225⟩⟩,⟨⟨(R Z1038 u68 68),Z4889,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5751,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6644,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3454,Z7170,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z320,Z3701,Z7521,Z320⟩,⟨(R Z1330 u10 10),Z5261,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2027 u101 101),(R (R Z5954 u4 4) u68 68),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R Z2834 u117 117),(R (R Z6815 u4 4) u68 68),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z621,Z3877,(R Z7692 u118 118),Z621⟩,⟨(R u96 Z1458 96),Z5405,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2217,Z6120,Z2217,Z2217⟩,⟨Z3052,Z6937,Z3052,Z3052⟩⟩,⟨⟨Z922,Z4609,Z922,Z922⟩,⟨(R u32 Z1629 32),Z5621,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),Z6414,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7093,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u85 Z1122 85),Z5059,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1819,Z5779,Z1819,Z1819⟩,⟨(R u113 Z2557 113),Z6696,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3503,(R Z7418 u118 118),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3561,Z7451,(R u1 Z45 1)⟩,⟨(R u85 Z1187 85),Z5122,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1875 37),Z5813,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6730 u4 4) u68 68),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z378 u4 4),Z3773,(R Z7558 u118 118),(R Z378 u4 4)⟩,⟨Z1362,Z5298,Z1362,Z1362⟩,⟨(R u112 Z2076 112),(R (R Z5993 u4 4) u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,(R (R Z6849 u4 4) u68 68),Z2958,Z2958⟩⟩,⟨⟨(R Z694 u10 10),Z4124,Z7739,(R Z694 u10 10)⟩,⟨Z1515,Z5480,Z1515,Z1515⟩,⟨(R u48 Z2260 48),Z6164,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6969,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z969,Z4705,Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5698,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2409 48),Z6512,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3331,Z7128,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3620,Z7475,(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z5156,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1950,Z5834,Z1950,Z1950⟩,⟨Z2678,(R (R Z6782 u4 4) u68 68),Z2678,Z2678⟩⟩,⟨⟨(R u74 Z504 74),Z3828,Z7593,(R u74 Z504 74)⟩,⟨(R u75 Z1400 75),Z5359,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2141,(R (R Z6024 u4 4) u68 68),Z2141,Z2141⟩,⟨(R Z2993 u121 121),(R (R Z6872 u4 4) u68 68),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u75 Z761 75),Z4249,Z7768,(R u75 Z761 75)⟩,⟨(R u96 Z1557 96),Z5540,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2305,Z6345,Z2305,Z2305⟩,⟨Z3175,Z7005,Z3175,Z3175⟩⟩,⟨⟨(R Z1010 u4 4),Z4839,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1753,Z5733,Z1753,Z1753⟩,⟨(R u48 Z2462 48),Z6580,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3397,Z7154,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z292,Z3660,Z7492,Z292⟩,⟨(R (R Z1280 u9 9) u57 57),Z5224,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u37 Z1992 37),Z5865,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R (R Z6801 u4 4) u68 68) u118 118),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u75 Z558 75),Z3862,(R Z7623 u118 118),(R u75 Z558 75)⟩,⟨(R u32 Z1430 32),Z5386,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2180 74),Z6075,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3032,Z6892,Z3032,Z3032⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4481,(R Z7834 u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1600 96),Z5565,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u101 101),(R Z6384 u118 118),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3234,Z7079,Z3234,Z3234⟩⟩,⟨⟨(R u85 Z1070 85),Z4910,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1797,Z5759,Z1797,Z1797⟩,⟨(R u112 Z2484 112),Z6660,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3462,Z7402,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3708,(R Z7526 u118 118),(R Z326 u3 3)⟩,⟨(R u74 Z1336 74),Z5265,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2032 48),(R (R Z5959 u4 4) u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2839 u117 117),(R (R Z6830 u4 4) u68 68),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z634,Z3881,Z7699,Z634⟩,⟨Z1476,Z5410,Z1476,Z1476⟩,⟨Z2226,Z6130,Z2226,Z2226⟩,⟨Z3075,Z6944,Z3075,Z3075⟩⟩,⟨⟨Z926,Z4625,Z926,Z926⟩,⟨(R u96 Z1643 96),Z5647,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),Z6423,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7098,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u85 Z1129 85),Z5063,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1843 u4 4),Z5786,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2603 113),Z6708,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3510,Z7422,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3574,(R Z7456 u118 118),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1193,Z5138,Z1193,Z1193⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5819,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2665,(R (R Z6737 u4 4) u68 68),Z2665,Z2665⟩⟩,⟨⟨(R Z400 u68 68),Z3799,Z7563,(R Z400 u68 68)⟩,⟨(R Z1381 u11 11),Z5306,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6002 u4 4) u68 68),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6853 u4 4) u68 68),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4157,Z7750,(R u74 Z703 74)⟩,⟨(R u32 Z1523 32),Z5501,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2274 112),Z6300,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,Z6986,Z3141,Z3141⟩⟩,⟨⟨Z980,Z4720,Z980,Z980⟩,⟨Z1723,Z5704,Z1723,Z1723⟩,⟨(R u112 Z2429 112),Z6528,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3339,Z7133,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z258,Z3637,(R Z7479 u118 118),Z258⟩,⟨(R u96 Z1236 96),Z5173,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1972 u101 101),Z5849,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2749,(R (R Z6787 u4 4) u68 68),Z2749,Z2749⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3832,Z7598,(R u74 (R Z508 u73 73) 74)⟩,⟨Z1404,Z5365,Z1404,Z1404⟩,⟨Z2153,Z6032,Z2153,Z2153⟩,⟨(R Z2997 u121 121),(R (R (R Z6876 u4 4) u68 68) u118 118),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u75 Z767 75),Z4337,Z7780,(R u75 Z767 75)⟩,⟨(R u96 Z1561 96),Z5548,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u37 Z2312 37),Z6351,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3184,Z7025,Z3184,Z3184⟩⟩,⟨⟨Z1017,Z4860,Z1017,Z1017⟩,⟨Z1760,Z5742,Z1760,Z1760⟩,⟨(R u112 Z2472 112),Z6592,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3436,Z7160,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3666,Z7497,(R Z296 u69 69)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5236,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2010,Z5870,Z2010,Z2010⟩,⟨Z2818,(R (R Z6805 u4 4) u68 68),Z2818,Z2818⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3866,Z7627,(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1444 96),Z5392,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2191,Z6092,Z2191,Z2191⟩,⟨Z3044,Z6897,Z3044,Z3044⟩⟩,⟨⟨Z897,Z4536,Z7840,Z897⟩,⟨(R u96 Z1604 96),Z5580,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2347 u101 101),Z6398,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3252,Z7084,Z3252,Z3252⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5001,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1808,Z5765,Z1808,Z1808⟩,⟨(R u113 Z2506 113),Z6672,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,Z7407,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z336,Z3756,Z7532,Z336⟩,⟨Z1340,Z5269,Z1340,Z1340⟩,⟨(R u48 Z2041 48),(R (R Z5971 u4 4) u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2844,(R (R Z6835 u4 4) u68 68),Z2844,Z2844⟩⟩,⟨⟨Z647,Z3885,Z7703,Z647⟩,⟨(R u85 Z1497 85),Z5414,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u75 Z2231 75),Z6136,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3087,Z6950,Z3087,Z3087⟩⟩,⟨⟨(R Z931 u81 81),Z4633,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1647 96),Z5666,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),(R Z6431 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3317,Z7103,Z3317,Z3317⟩⟩,⟨⟨Z1167,Z5068,Z1167,Z1167⟩,⟨Z1847,Z5792,Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R (R Z6716 u4 4) u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3527,Z7438,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39299 ok39299)
