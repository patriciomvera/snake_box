import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s9610 : Store4 := (node (node (node (node (node (lf 1188989886728962057) (lf 2072701) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1417261) (lf 141301337702442) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 882790193923702810) (lf 114912455614601) (lf 114912455614601)) (node (lf 138003542139091) (lf 129749620441138) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 112161729937549) (lf 3277077) (lf 112161729937549) (lf 112161729937549)) (node (lf 103366442524820) (lf 76969169731596) (lf 103366442524820) (lf 103366442524820)) (node (lf 130305886822541) (lf 8707745992987516633114) (lf 130305886822541) (lf 130305886822541)) (lf 17114587351)) (node (node (lf 1220629) (lf 3293509) (lf 1220629) (lf 1220629)) (node (lf 17114325175) (lf 693635709294297108) (lf 17114325175) (lf 17114325175)) (node (lf 1728595) (lf 4966400036) (lf 1728595) (lf 1728595)) (lf 2056431)) (node (node (lf 1319057) (lf 3482023) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 8707556839604143472662) (lf 1630279) (lf 1630279)) (node (lf 12617996333166656897046) (lf 130849266090026) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 679987))) (node (node (node (lf 109962438312073) (lf 17114816703) (lf 109962438312073) (lf 109962438312073)) (node (lf 59926403915789) (lf 141301337702474) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 1044919782924959770) (lf 128107132035269) (lf 128107132035269)) (node (lf 6241820749) (lf 945864778902487110) (lf 6241820749) (lf 6241820749))) (node (node (lf 113261375783055) (lf 3260709) (lf 113261375783055) (lf 113261375783055)) (node (lf 12416639157) (lf 945832893065281548) (lf 12416639157) (lf 12416639157)) (node (lf 122609439662223) (lf 8707755000186771390490) (lf 122609439662223) (lf 122609439662223)) (lf 1827033)) (node (node (lf 13745439023113) (lf 3293511) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564849) (lf 9224065672569438814228) (lf 1564849) (lf 1564849)) (node (lf 48933972254741) (lf 137447141359652) (lf 48933972254741) (lf 48933972254741)) (lf 1639371844329504812)) (node (node (lf 161631296618535) (lf 3187075) (lf 161631296618535) (lf 161631296618535)) (node (lf 13826064583) (lf 82468338548758) (lf 13826064583) (lf 13826064583)) (node (lf 14967038163) (lf 108856617779242) (lf 14967038163) (lf 14967038163)) (lf 16913170612))) (node (node (node (lf 352271) (lf 2105599) (lf 352271) (lf 352271)) (node (lf 130854635831471) (lf 74771757088776) (lf 130854635831471) (lf 130854635831471)) (node (lf 128107132035209) (lf 891797393312727066) (lf 128107132035209) (lf 128107132035209)) (node (lf 14832804045) (lf 1126015363751493706) (lf 14832804045) (lf 14832804045))) (node (node (lf 7674638256168252850316) (lf 3211559) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 78070291922958) (lf 12416622745) (lf 12416622745)) (node (lf 14027448525) (lf 1062934181703139354) (lf 14027448525) (lf 14027448525)) (lf 9445732885817342951584)) (node (node (lf 7969822190145161576596) (lf 3440993) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2105529) (lf 81368826920980) (lf 2105529) (lf 2105529)) (node (lf 14295916741) (lf 4966465574) (lf 14295916741) (lf 14295916741)) (lf 17114734831)) (node (node (lf 22542605918217) (lf 88521021407258) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 84665214205978) (lf 57729259987013) (lf 57729259987013)) (node (lf 14430036119) (lf 137447141359658) (lf 14430036119) (lf 14430036119)) (lf 16644751542))) (node (node (node (lf 614443) (lf 3350935) (lf 614443) (lf 614443)) (node (lf 16174686381) (lf 693631310845132812) (lf 16174686381) (lf 16174686381)) (node (lf 59928820162629) (lf 1071941381091901466) (lf 59928820162629) (lf 59928820162629)) (lf 6376054863)) (node (node (lf 1269911) (lf 3457325) (lf 1269911) (lf 1269911)) (node (lf 4094074925) (lf 78070292037646) (lf 4094074925) (lf 4094074925)) (node (lf 16174948557) (lf 8707908122574102265882) (lf 16174948557) (lf 16174948557)) (lf 136355549880488)) (node (node (lf 8191210140627843104918) (lf 3244397) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 178126521466949) (lf 9224317874148572020756) (lf 178126521466949) (lf 178126521466949)) (node (lf 14295802005) (lf 4966465578) (lf 14295802005) (lf 14295802005)) (lf 9445818464107210014928)) (node (node (lf 101166882300040) (lf 4966400033) (lf 101166882300040) (lf 101166882300040)) (node (lf 114912455614661) (lf 84665214222362) (lf 114912455614661) (lf 114912455614661)) (node (lf 14564368585) (lf 107757106135090) (lf 14564368585) (lf 14564368585)) (lf 2040025)))) (node (node (node (node (lf 92369178460297) (lf 16980599021) (lf 92369178460297) (lf 92369178460297)) (node (lf 24741897609229) (lf 10805133362) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906183) (lf 891797393312661530) (lf 128107668906183) (lf 128107668906183)) (node (lf 138003676356819) (lf 130849266286642) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 112161730035853) (lf 3178789) (lf 112161730035853) (lf 112161730035853)) (node (lf 30239992635415) (lf 76970780344332) (lf 30239992635415) (lf 30239992635415)) (node (lf 1062970472298815684) (lf 8781532969282489057306) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 14966972575)) (node (node (lf 46732801155093) (lf 3342661) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226783) (lf 7305604288900155785236) (lf 12819226783) (lf 12819226783)) (node (lf 119861130461395) (lf 115454224187428) (lf 119861130461395) (lf 119861130461395)) (lf 1941613)) (node (node (lf 160531650773029) (lf 3252619) (lf 160531650773029) (lf 160531650773029)) (node (lf 179225630408775) (lf 82466727870486) (lf 179225630408775) (lf 179225630408775)) (node (lf 119311441748167) (lf 137447141163050) (lf 119311441748167) (lf 119311441748167)) (lf 16913465556))) (node (node (node (lf 352269) (lf 9445881521099197104318) (lf 352269) (lf 352269)) (node (lf 90673421238059478307651596) (lf 693629112224530440) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455598217) (lf 1062934181702877210) (lf 114912455598217) (lf 114912455598217)) (node (lf 14832853197) (lf 1044950569250865226) (lf 14832853197) (lf 14832853197))) (node (node (lf 113261375897743) (lf 3309861) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416639145) (lf 693632410759413774) (lf 12416639145) (lf 12416639145)) (node (lf 131405532684431) (lf 8781541976481743814682) (lf 131405532684431) (lf 131405532684431)) (lf 1827025)) (node (node (lf 119309428007049) (lf 3342663) (lf 119309428007049) (lf 119309428007049)) (node (lf 2105535) (lf 81367216242708) (lf 2105535) (lf 2105535)) (node (lf 14564368595) (lf 3355787302) (lf 14564368595) (lf 14564368595)) (lf 16980484301)) (node (node (lf 161631833489447) (lf 3219847) (lf 161631833489447) (lf 161631833489447)) (node (lf 14362935495) (lf 945838390623420438) (lf 14362935495) (lf 14362935495)) (node (lf 14430134471) (lf 115454224449578) (lf 14430134471) (lf 14430134471)) (lf 17114800343))) (node (node (node (lf 614415) (lf 2105597) (lf 614415) (lf 614415)) (node (lf 7583703087) (lf 945830694041763848) (lf 7583703087) (lf 7583703087)) (node (lf 8560262142083443769480) (lf 84667361804314) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16980353237)) (node (node (lf 1237141) (lf 3227943) (lf 1237141) (lf 1237141)) (node (lf 16711622837) (lf 78068681359374) (lf 16711622837) (lf 16711622837)) (node (lf 14027448521) (lf 1125984577425850394) (lf 14027448521) (lf 14027448521)) (lf 1621357445551554600)) (node (node (lf 1269787) (lf 3178857) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1071938082557018132) (lf 1613893) (lf 1613893)) (node (lf 14295916693) (lf 115454224449574) (lf 14295916693) (lf 14295916693)) (lf 1974385)) (node (node (lf 57727112241189) (lf 10805133348) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 891797393312612378) (lf 40136939708425) (lf 40136939708425)) (node (lf 8120901717) (lf 1044950569250865194) (lf 8120901717) (lf 8120901717)) (lf 2039929))) (node (node (node (lf 5167751181) (lf 3482023) (lf 5167751181) (lf 5167751181)) (node (lf 16174686377) (lf 693631311247785996) (lf 16174686377) (lf 16174686377)) (node (lf 59928551661581) (lf 7305793443383040573466) (lf 59928551661581) (lf 59928551661581)) (lf 14967070927)) (node (node (lf 1728663) (lf 3350935) (lf 1728663) (lf 1728663)) (node (lf 12685107381) (lf 945833992576712718) (lf 12685107381) (lf 12685107381)) (node (lf 16174948553) (lf 9224416956638909235226) (lf 16174948553) (lf 16174948553)) (lf 136355079848104)) (node (node (lf 1319071) (lf 3244399) (lf 1319071) (lf 1319071)) (node (lf 13691846853) (lf 693636808805924886) (lf 13691846853) (lf 13691846853)) (node (lf 8117540287063797563540) (lf 115454224252970) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445818464107209818288)) (node (node (lf 127555698294953) (lf 10805133354) (lf 127555698294953) (lf 127555698294953)) (node (lf 119310502125765) (lf 891797393312628762) (lf 119310502125765) (lf 119310502125765)) (node (lf 14564368537) (lf 108856617779250) (lf 14564368537) (lf 14564368537)) (lf 17114833147)))) (node (node (node (node (lf 109961364504713) (lf 16980599005) (lf 109961364504713) (lf 109961364504713)) (node (lf 59926403964965) (lf 17247584306) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125705) (lf 84667361738778) (lf 119310502125705) (lf 119310502125705)) (node (lf 1126021967399051474) (lf 137447141359666) (lf 1126021967399051474) (lf 1126021967399051474))) (node (node (lf 95668115996815) (lf 3195173) (lf 95668115996815) (lf 95668115996815)) (node (lf 104465954168982) (lf 945832893065019404) (lf 104465954168982) (lf 104465954168982)) (node (lf 1062970472298815628) (lf 891797393581326362) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 106390194915959185433296928)) (node (node (lf 1243039680132481045) (lf 3162439) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1564861) (lf 693635711441780756) (lf 1564861) (lf 1564861)) (node (lf 1744981) (lf 4966465572) (lf 1744981) (lf 1744981)) (lf 62129722466349)) (node (node (lf 160532187643941) (lf 3449251) (lf 160532187643941) (lf 160532187643941)) (node (lf 179226167279687) (lf 82468338483222) (lf 179226167279687) (lf 179226167279687)) (node (lf 14564384979) (lf 107757106135082) (lf 14564384979) (lf 14564384979)) (lf 16913465524))) (node (node (node (lf 614413) (lf 1056889) (lf 614413) (lf 614413)) (node (lf 1433647) (lf 693629114372014088) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 1071941381091835930) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980353243) (lf 1062964968028782666) (lf 16980353243) (lf 16980353243))) (node (node (lf 79724190736521) (lf 3326245) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622839) (lf 693632411296284686) (lf 16711622839) (lf 16711622839)) (node (lf 1071978771065200838) (lf 945840589646675994) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 1810649)) (node (node (lf 6789122479188201341064) (lf 3424599) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548465) (lf 81368826855444) (lf 1548465) (lf 1548465)) (node (lf 121510330785989) (lf 4966400038) (lf 121510330785989) (lf 121510330785989)) (lf 1957999)) (node (node (lf 161631833538599) (lf 8855193843688383250456) (lf 161631833538599) (lf 161631833538599)) (node (lf 14362984647) (lf 8707809041183276679190) (lf 14362984647) (lf 14362984647)) (node (lf 14430134423) (lf 127550328750122) (lf 14430134423) (lf 14430134423)) (lf 17047683286))) (node (node (node (lf 352283) (lf 2105593) (lf 352283) (lf 352283)) (node (lf 7583703085) (lf 74771757154312) (lf 7583703085) (lf 7583703085)) (node (lf 1679437) (lf 945840589646479386) (lf 1679437) (lf 1679437)) (lf 16980353229)) (node (node (lf 1269909) (lf 3309863) (lf 1269909) (lf 1269909)) (node (lf 12416524441) (lf 78070291972110) (lf 12416524441) (lf 12416524441)) (node (lf 16174948559) (lf 8707809043382299934746) (lf 16174948559) (lf 16174948559)) (lf 1621361843598065704)) (node (node (lf 121506572230797) (lf 3211625) (lf 121506572230797) (lf 121506572230797)) (node (lf 178125984563269) (lf 945837291111792660) (lf 178125984563269) (lf 178125984563269)) (node (lf 14564368581) (lf 107756703334442) (lf 14564368581) (lf 14564368581)) (lf 62129856946281)) (node (node (lf 57727112241161) (lf 10804936746) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 84667361689626) (lf 57729259986953) (lf 57729259986953)) (node (lf 14564384981) (lf 1062964968028782634) (lf 14564384981) (lf 14564384981)) (lf 1693423836756377656))) (node (node (node (lf 94568470151309) (lf 3178761) (lf 94568470151309) (lf 94568470151309)) (node (lf 1482805) (lf 693631313395269644) (lf 1482805) (lf 1482805)) (node (lf 130306960629957) (lf 882790194326568986) (lf 130306960629957) (lf 130306960629957)) (lf 14967070879)) (node (node (lf 1728667) (lf 3178821) (lf 1728667) (lf 1728667)) (node (lf 12685058221) (lf 945833992576909326) (lf 12685058221) (lf 12685058221)) (node (lf 14027399313) (lf 8781713113267584204826) (lf 14027399313) (lf 14027399313)) (lf 1958125)) (node (node (lf 1319069) (lf 3285391) (lf 1319069) (lf 1319069)) (node (lf 14228717765) (lf 7305604289999667413014) (lf 14228717765) (lf 14228717765)) (node (lf 1761367) (lf 127550328553514) (lf 1761367) (lf 1761367)) (lf 1007699)) (node (node (lf 127555161366664) (lf 8657649706) (lf 127555161366664) (lf 127555161366664)) (node (lf 128106595147973) (lf 84667361706010) (lf 128106595147973) (lf 128106595147973)) (node (lf 14564270233) (lf 115454224449586) (lf 14564270233) (lf 14564270233)) (lf 16980599003)))) (node (node (node (node (lf 109962438246537) (lf 9445872513899808129212) (lf 109962438246537) (lf 109962438246537)) (node (lf 59926403964941) (lf 115459526115402) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147913) (lf 945840589646413850) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126021967399051418) (lf 945863679390859332) (lf 1126021967399051418) (lf 1126021967399051418))) (node (node (lf 113260302041231) (lf 3227941) (lf 113260302041231) (lf 113260302041231)) (node (lf 8120639543) (lf 76970780409868) (lf 8120639543) (lf 8120639543)) (node (lf 61028197556295) (lf 8560181047596826542106) (lf 61028197556295) (lf 61028197556295)) (lf 1827037)) (node (node (lf 1237015) (lf 3211591) (lf 1237015) (lf 1237015)) (node (lf 1564857) (lf 8707556838504631844884) (lf 1564857) (lf 1564857)) (node (lf 46734814781461) (lf 115454224449572) (lf 46734814781461) (lf 46734814781461)) (lf 1639378441600868428)) (node (node (lf 160532187676709) (lf 3473785) (lf 160532187676709) (lf 160532187676709)) (node (lf 179226167328839) (lf 945838390623158294) (lf 179226167328839) (lf 179226167328839)) (node (lf 14564384967) (lf 945863679390810154) (lf 14564384967) (lf 14564384967)) (lf 16644735156))) (node (node (node (lf 221199) (lf 1056881) (lf 221199) (lf 221199)) (node (lf 61026049810471) (lf 74770146476040) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 1125984577425588250) (lf 128106595131529) (lf 128106595131529)) (node (lf 14832853149) (lf 1071972167417741386) (lf 14832853149) (lf 14832853149))) (node (node (lf 97316511015049) (lf 3162407) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622761) (lf 9224065669270903930894) (lf 12416622761) (lf 12416622761)) (node (lf 7583965261) (lf 1044919782925221914) (lf 7583965261) (lf 7583965261)) (lf 1777873)) (node (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515697) (lf 945837291111530516) (lf 1515697) (lf 1515697)) (node (lf 14832804051) (lf 115454224187430) (lf 14832804051) (lf 14832804051)) (lf 1648379043718479918)) (node (node (lf 1384489) (lf 88521021145114) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 9224317875248083648534) (lf 1646665) (lf 1646665)) (node (lf 14967038151) (lf 129749620441130) (lf 14967038151) (lf 14967038151)) (lf 17047683254))) (node (node (node (lf 614427) (lf 2105585) (lf 614427) (lf 614427)) (node (lf 16174686383) (lf 945830694042025992) (lf 16174686383) (lf 16174686383)) (node (lf 59928551710789) (lf 1044919782925025306) (lf 59928551710789) (lf 59928551710789)) (lf 14832738461)) (node (node (lf 1728661) (lf 3326247) (lf 1728661) (lf 1728661)) (node (lf 16711622809) (lf 945833992576647182) (lf 16711622809) (lf 16711622809)) (node (lf 14027432137) (lf 9224317877447106904090) (lf 14027432137) (lf 14027432137)) (lf 136355549880520)) (node (node (lf 8117414157133615939732) (lf 3309929) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 178126521434181) (lf 8707809040083765051412) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832804037) (lf 108856349179946) (lf 14832804037) (lf 14832804037)) (lf 111225898279995991998988336)) (node (node (lf 57727112224777) (lf 17247387690) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 1062934181702828058) (lf 57729259970569) (lf 57729259970569)) (node (lf 14564384921) (lf 1126015363751493674) (lf 14564384921) (lf 14564384921)) (lf 2040041))) (node (node (node (lf 112160656195725) (lf 3326217) (lf 112160656195725) (lf 112160656195725)) (node (lf 29140480991253) (lf 8707556834106585333772) (lf 29140480991253) (lf 29140480991253)) (node (lf 121509793800333) (lf 8560172040397571784730) (lf 121509793800333) (lf 121509793800333)) (lf 14967038159)) (node (node (lf 115459056910484) (lf 3227973) (lf 115459056910484) (lf 115459056910484)) (node (lf 16980091061) (lf 675621312932266004) (lf 16980091061) (lf 16980091061)) (node (lf 16174948497) (lf 3355787300) (lf 16174948497) (lf 16174948497)) (lf 2056429)) (node (node (lf 1319065) (lf 3457393) (lf 1319065) (lf 1319065)) (node (lf 14228750533) (lf 693636810953408534) (lf 14228750533) (lf 14228750533)) (node (lf 47834326425623) (lf 129749620244522) (lf 47834326425623) (lf 47834326425623)) (lf 1007667)) (node (node (lf 127555698237576) (lf 115459526115370) (lf 127555698237576) (lf 127555698237576)) (node (lf 110514274869385) (lf 84665751126042) (lf 110514274869385) (lf 110514274869385)) (node (lf 16711884953) (lf 127550328750130) (lf 16711884953) (lf 16711884953)) (lf 1144052860663316666)))))
set_option maxRecDepth 524288 in
private def p9610 : Prog := (q (q (ReplayFast.packedGroup 6 0x28c02381e1056e0a941308041045e0dcc0838293020301c407bc24f04d1020604080d986960d42040c1e1069d01561db837c803f0a0c0a38041008e09cc0ea80f7052a036408a811b003e0a9a00ec2750082011c13981c301a6075407b81c9051e02040448105054202d400f802d0202048c02a801c831b09fc1c840d785c60e9205ec1e1060e0662011c03d008205ac07680eb04ae03bc06b80d5028a045408d811702860a74138819b05c2061c0c7818d004607a405980bc82b707dc0f381e50326056a16cc01300320aca164c2d9006e00f4164426184c200dc01e82c083db07dc0f681fb03c90b4e169803506310f3e00c8360879b00641ae434b80320d2a1e5c1e106a10f260f083c783ba0d8a0f3c1f703cd0f161e281e105c50f160f083a48787006416543c183820d8200fc129020a007a11dc1e1047509ce13981e1068a0efe00c833e877b00540bb430780320c1a1bbc37703be00641be437780320e420bbc37703be0d6a0acc1e703ca08140ad410782b2041c0bb43bb83ee07b2184c01906110c1e18383ab80720b9a0bbc1770009098613082ce85b30b6401a833685c30aec065427384e60b841db839f807a0d2600b83aa85c309cc15fc23b05c109fe00c837684df00f40b582570032004c13f826f073e0c3a139c273057e0d241dac01906850d2601e82b180320bc2139c01703be0d241a38273068205ac12b801105620e7e094816f0577052c0fc814303fb07f40f1412b82e204aa156c2bb007a0ab200fc02d016a007c08083b48477005c1cf406180c208ea0b7c1b10196053c0a1412982de04a407643b9802a0daa0bbc17701690be617e801905f10d3e1a98019069d0ede00c835a85970bfc01a82ca876b01540d843b3802e006418543b180320d5a1d7c01106b1036609e80d8875b07841d5c01905fd059e1cf82d0820b059c08280ea8207040c1d4c16701d50e96174803906250b8e00c82e300720bfa1d1c2e900720e86189839f802a0d621cec01906010cd600c830685a30c4c01a82d085c30df401e8312857f0d1c01e82f48333066401e803b05bd0666196803905d5016e0cc805a80670afc01b803305d50afe16a803b057d0b5e16b8037006a0cb216bc2d5007a0b12163c2d7007a00dc16342d785ae00d419a425384a600f401d82e085130dd401e830a850f07841a34281801a0a92129c2ed00720cd202cc1a300b108be1298073045e088c1344261806a0c1a018c07305020982004c003006200220bdc17902f60012134c09f00c9096e127806483e707cc0da4067813e019a129c0a304b508ce0168002842f03cc12941db84660722022c1db00890846079817d828e05f205ac02d0169073e07980e2816b001405a8006832f0134001413d84d208fa061c1cf027a0982013c02d0186067401340f7828e01dc02480f70422085c00040c3805a0e6401380c300b105f606b839f00af057c0724051828e057c07883a2809b0134028817d000d008600e8021032e015a13fc019002e0aaa120c071074908ce0d2822682ff023c1304159820e03aa099c0f300e20902067c131026501fe0ac80dc80fb01fc067807c816f02dc0bf421181ee035a05ac0b500a104ce09980da827b04f411941b983ee06da0b0c1f70371016e02d821102c1055e0aa81570361095e075813301d902f605e80a080c30184112422981fe03aa059c1e3016607a20edc1db045108b613f825700320784141406d845a01b2142c06f03750a06116806284ff09bc1408019007a09fa140c03d050d09be137827b002a09c2137c017003209ba11ec1f703c9010e11e822301ae010c032413583ee06ea02fc13500bd06460c881b0842f085c12142778092000212bc1e104e906ce07881b301c6092412b41818276017a0bfc17f00a1032e06581808363032c0d842418482035a002c02d000909ae028800484d306940e4426580e20852131c17101d5098603980688197032c131826103c20064142426184c20a22131c28103c209da130c019050109761ce80d484b701cc0354259842e092a12ac0f104a703541cf80e2812f025c0ec409981320762128c10f01b9093607780e48307054406e41818302060c0d8423b83aa06ca11cc0ff01b903e607c80e8844301c40314067810a019a10fc0f501c9047e08f80de84030214100420f81e60392106c117028e0362100c07700c5071e10081d3038d024e107809283eb08340fa42178476087a109c26104710846132824c83b7097411041a584c60962030c26b04a90176134825280b709440d2403180c200c202bc05d00ad016602d805883b3085c0ed405f842e0762027c05f009d014602f80508417084410542078426081a095c12b01d9091e123822483af0e84071413d84c6096a018c13d0061024e04981d6834f069c0d58124842b085403543a7848203521d2c0d904830904032425f81aa0904031421b8436097a1d1c0e50743035c1cfc23d04890e7612180d100cd093e116806a848308ac11bc24f04810876134821c842b08dc10a80e4809b017c0264249849e09221cdc06900ca08b6111822e8433086411b40e7846e039c10ac2190495034610c822c8197085410880d1019607b40f7816d0149088e1348222873300b4014423d84d208f21cbc15101bd0e5608b80d8848f09ac123423184d608c21c9c12701cd) (q (ReplayFast.packedGroup 6 0xdc01d8083056201d40c180ef010a01fc0858397002600c403980090056041406d8059004e0ab40ef82ae805705740b480e5011609140ca805d03e6078a004c39702a200ec01b81bd023a04840e580fd03d2078c0598169014202dc08280c5019a01640ce807b012200ac004407f80fe02160d681a9030e03e203ac01b00c600dc0a8807500fe0e5c06e81370126035c0b4810301a607a40f180b3014207ac05d81fe80eb03e40fc81fc80db006c03a804480c7007c00d808500da02140a8809500c6032c06f4097848a01c410e8276810b011419a8077806e07dc0a8809500c6079c05081fb01cd00c619d81df062d006e00d8045003200a618781df05fd006e00d801f875a011200dc04500520ac403b81c1037e006c190831b063e0c8c04e83008037006c08b830900e600c4042825f003e03c40ea832a80630c0c186812704a9006e19c833d06520c2c093808f003600c203bc045037e0e7400e83b28053011419a8045037e070402882b1006e00641d981f706020c0c16082ff061a045c0938217051600ec16d80a301ee01bc0b081bb03a604ec07780d50026076404b807705560324014405183ee00ec0b583bb03e208240fd8051014902760ea8127011e030a03ac0b9066901b619b81df0629013602680ea80d707dc03681bb018e02ac057807503de01ac11e81fb0415011602281e10625011619682f506260b5c01d8045065e0b7c11782fc808b01141dd832d03ee07c4060803b0626029405481df03da0cca03fc151072e02b406e404581a20c740ae82fd008a0cbc04e831305ea03b41928073042a03dc077807f0589034604e8045065e03b419282fd02ba034417a409d85fa0cb404e8312800301240004045808a0bf204ec0a302da0b7a032c20f048e0192022c2f5065a05740b6816502d20b7c18980a3008a0c740a8803704a20b14080828c808b07dc19680ed064a0114146809d02a6053c162808b01ee0444142409d83ee018c0f3809d04b6077c037833303760814088808a81db0cb4084831d017305ac082839701ea02e407641098626077c19981bf003a0cc207ec10d01f9041e1a483a0804b00940d1812c820b05440a14103820603f406e4103829a047a07ec10b0115035609e80d480cb01c403240fb850e0d1207cc14b02ca050a07ac0fb02c603aa074c0fb0751017e0c0805f01d1038e08b839501aa051407780e281b7062c0d38186817f08a407f804d817e013407440bf819e03e205cc18b017102560fb81e3017e079a03ac1f1034207ba000c0f500ea000410f408181b602540dc81f70356020202cc18b0336061401e805881cf02a40f740e380c6071c0dc40d78126050a014c02d0051034e10182050249026e07e809a819706540e5820680db07dc036409581ba06e409c8094813703ac074809b009902f60e081d88173066c098808a809b067c02640ad826e044a000c259000102260798071074d021e08d808904b9020e16182dd05e60c9c188822f05f501de041829905e2021c17b406180ee01841004083815a0224041830a815b0a7c042829a814f0d0c0f0833e813704c408480da80d3039c034404d845a013204ac22d02ad024e11680ca811708b40d8406b83de07440db401b80e603c412a81b30136038c0eb812f048a092c111805d043201940da806b00d202e405381730036022c13381f481170254109821b0116023c049409b84aa07140d94099811e01a203cc071073501660c581868053009402c8028808708740388043000101b60dd81b7013601e2028c0a9015a0792026c0dd01b605d40c8404581e60992003c02d000d00fe09d8098800b08ec1e2823b03c200fc06b805103c208ec06b8005079a0dfa002c03f02fa03bc1088041004606fc0e081e1008e05040698045001a004c00c82a105660a3c002802d016a06e405e80b1009a06bc0364045852a07dc0dc80bd0376026c0ec80af0089035e1e182d0807f00fc0f083b106f5008e0ee81e102820e1400c802281a303c40398214817b07dc0f3815b02f206bc0dc8081837601b604d81d880c707dc0f14045835e04fc135403f8282011401f801d03ba018a033c01706e1018e1b181bf06bd011601f81dd003a00641c081bf070900fe0f0801d007e0e340df81df072100fe0f08045008e018c020803f00a60074033801902ed019e0df80190511018e0f0806300ce06fc0bb406780c6078400e837480c700540f0801d058e06fc0ef82c8808b00740ef81e1008a00e403183bd066d018e00e81e1037e0dd400a8252808b0bb40df82ee80470f1c1ad401d804600740a08045057d008e01181df008a007400a816b04ae09ec1b882bb02de04a400782b48047011400e8037007a09cc162802304860c140688066808b00741cf81df003a005c137401f83b6018a00ec01d003e005c1ac80150039007e0f0801d0772005c00ec06d00aa0774036801d070a01b400e835904e6021404080d703820e0c005801105720b440a38041008e034c01f801f054e0dfc0fb8103020e056414a809d00920114110401d80da00640ee836304e6020403680d7022e00641e082cb028e083411f82d9034a0104006804701a60bfc150801d06ba07dc081810702b20a3c04e824080db020405e80a303c2077c139810505ae0e440e0836b071e019c047806c820b09cc009800d0032) (ReplayFast.packedGroup 5 0x160038005001707041e74005800e00740098017001200d41e18073008e001400181cd00320d5c1aa800b017e06fc074804900fa013c02f801b06bd004e0098006803b078400e8006801702fc147400783c200bc00781670082001c1d1804702be0004032835900160a54153802701de015c12581c1043205fc1c14007805e0194003837b06b206fc0e0804d07020e0c0778060800f01940078003000e011c0b3804106f60d6414a800b01fe08e401882a6800f00141bc800706b100be001837e8027000c1e6400785d20dec1bf817104c604ac0df822901de0e0c1c080610529000e0098003001e00fc0178017001200f401c8019002e098417380a301ee01bc0388293021e001c140403f800600640078003002600bc00b8009007a00d4006803904c20d9c17382a5013e0114051802d04b601bc1198197009602dc02c403182f602d2017c1e10027000c0098021807a010a009c013076e000a009c003003200bc0018021003a057c00b81c100060b2c0df801301020d8414780ef012e0e4a017c02f0032000a017c02101360d5a010c0030032007e0028354803b005c171400380da01ac001807500ee07041c7836b07720a5c04782d7013e01e2001c01d00da01ac001801f001200f401a8045070d007e1dc8037002a0a44166827904fa0d9400f805c800701ac036800f0042002416b803d007200d404f836b05d6002c05182a904b600b4001805a8043014c1dc803b006e00540df81c1059a0d94172836f013e028c12d806f007e04d40b080ef0222021c05e82a3019a00bc010401d80da007404d8389007a00c4004401d80da007401e800900a200c2036c1e100d701ac15f401d803a0e1a035c1c100da01ec0838053074a0e0c14a835902be01c404c823504920934035407b80ca01d60e081bf002501b6032809b06f501960028378807f04d401f816080c7023c093806880bb06fc1b7404580ba01c4031806504d208ac1138019046e06940df804480cb018c00c82ce80c701c416a836b04d20894118809903820e3a02ec29300320a5a001c06f000602c40cb405b82b605ec0f3401f80e2007c04f80f7011204cc03280a3023206240a4805a80b302c40ac404581c60dd2021c017001100c600a8368805700540044013821e0202008c36d059a08bc172400f8056003c0048011002600640f0803d0579004e008800f001200c401e82b680230044009800f001200c401e836a80630784015c2d9075e0ae200ec005071200740df838c801f003c00b80150569007e07981cf00860912004c2f9003e0022013c0dd02aa02d200dc1d504d90026022833500da018c00d804502a2))) (q (ReplayFast.packedGroup 3 0x784002c0010769000e1df800180060014005836d0042002c002800100060dca005c0010006001400c8007071500160058001000a003c0194005801a00140008003001e01041b5803b0021003e006800b0002005c004803d075500360058019000e000417580390055002e0058005008e0004001800d06d600dc008400d801600141178001002e0982005c005045e000400c801505ad0016002803d020d001e01e802a800b0154000c1e1000e002c00e8003000e001400983cd02be006c000807301c2003c0e68127003201a400f828f001a02341508399005a033c012401b80e6057c165806303820b4a009c017000d) (q (ReplayFast.packedGroup 2 0x1e003800480130024002c34f00220d3c002800c8023003c1ad4005800a0042009c00f06b1002601e8009002e004c003834c80270f2c1a9401186a600041a3400f8016001c000802306ed00360ef818c8017002c003803d05e2005c1a0400b814e006407d40038002000c1a381e1000600041a240038006) (ReplayFast.packedGroup 1 0x181e10001000e06c80010282003c00183c8800300240008005007a010c00940018016001c00681df00120004033400d8012001401e80010052))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9610 : (runProg 5 (evenMask 217) (s9610,get4 s9610 0) p9610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h66 h67 h73 h82 h83 h85 h89 h101 h114 h115 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have good : Claims4 f s9610 := ⟨⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3158,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1095,(R Z6468 u85 85),Z1095,Z1095⟩,⟨Z1851,(R Z7424 u85 85),Z1851,Z1851⟩,⟨Z2327,(R (R Z7707 u89 89) u101 101),Z2327,Z2327⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3417,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z6971 u85 85) u89 89),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z1969,Z7448,Z1969,Z1969⟩,(R u112 Z2433 112)⟩,⟨⟨Z459,Z3639,Z459,Z459⟩,⟨(R u96 Z1605 96),(R Z7190 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2083,(R (R (R Z7504 u82 82) u85 85) u101 101),Z2083,Z2083⟩,(R u117 (R u113 Z2718 113) 117)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3830,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z7302,Z1765,Z1765⟩,⟨(R Z2212 u59 59),(R (R Z7639 u85 85) u89 89),(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u123 Z3250 123),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1114,(R Z6604 u101 101),Z1114,Z1114⟩,⟨Z1856,(R Z7428 u85 85),Z1856,Z1856⟩,⟨(R u48 Z2359 48),(R Z7769 u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3493,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1440 96),(R Z7009 u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2021,Z7456,Z2021,Z2021⟩,(R u112 Z2473 112)⟩,⟨⟨Z567,Z3649,Z567,Z567⟩,⟨(R u96 Z1645 96),Z7201,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2151,(R (R Z7545 u82 82) u101 101),Z2151,Z2151⟩,(R (R Z2757 u50 50) u53 53)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z3866,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7345 u89 89) u101 101),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u123 Z2227 123),(R (R Z7652 u85 85) u101 101),(R u123 Z2227 123),(R u123 Z2227 123)⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),(R u112 (R u96 Z3300 96) 112),(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R (R Z1196 u83 83) u85 85),(R (R Z6821 u85 85) u101 101),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1863,(R Z7435 u89 89),Z1863,Z1863⟩,⟨(R u112 Z2385 112),(R Z7802 u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z403,Z3500,Z403,Z403⟩,⟨(R u96 Z1451 96),(R (R Z7087 u82 82) u101 101),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2058 112),(R Z7463 u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u112 Z2487 112)⟩,⟨⟨Z614,Z3760,Z614,Z614⟩,⟨(R u96 Z1654 96),(R (R Z7240 u89 89) u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u122 Z2170 122),(R (R (R Z7580 u83 83) u89 89) u101 101),(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R u117 Z2815 117)⟩,⟨⟨Z992,(R Z6318 u101 101),Z992,Z992⟩,⟨Z1821,(R (R Z7399 u82 82) u85 85),Z1821,Z1821⟩,⟨(R u123 Z2235 123),(R (R Z7666 u85 85) u101 101),(R u123 Z2235 123),(R u123 Z2235 123)⟩,(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3328,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u96 Z1242 96),(R Z6932 u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1936,(R Z7440 u89 89),Z1936,Z1936⟩,(R u48 Z2406 48)⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z3531,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,⟨(R u32 Z1530 32),(R (R Z7120 u89 89) u101 101),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2070 112),Z7474,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z2676 u114 114) u115 115)⟩,⟨⟨Z773,Z3813,Z773,Z773⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7277,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u122 Z2182 122),(R (R (R Z7635 u85 85) u89 89) u101 101),(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z2887⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R Z6461 u85 85) u101 101),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1845,(R (R Z7411 u83 83) u85 85),Z1845,Z1845⟩,⟨(R u112 Z2279 112),(R (R Z7689 u89 89) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u123 (R u122 Z3081 122) 123)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u122 Z3189 122),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1101,(R (R Z6502 u89 89) u101 101),Z1101,Z1101⟩,⟨Z1852,(R Z7425 u85 85),Z1852,Z1852⟩,⟨Z2333,(R (R Z7708 u89 89) u101 101),Z2333,Z2333⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3488,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1374,(R (R Z6974 u85 85) u101 101),Z1374,Z1374⟩,⟨(R Z1971 u101 101),Z7449,(R Z1971 u101 101),(R Z1971 u101 101)⟩,(R u112 Z2436 112)⟩,⟨⟨Z475,Z3641,Z475,Z475⟩,⟨(R u96 Z1606 96),Z7193,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7505 u82 82) u85 85),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z2734⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3854,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7332 u85 85) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2217,(R (R Z7642 u85 85) u89 89),Z2217,Z2217⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3261,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1119,(R Z6781 u85 85),Z1119,Z1119⟩,⟨Z1857,(R Z7429 u85 85),Z1857,Z1857⟩,⟨(R u112 Z2376 112),(R Z7797 u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3495,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1444 96),(R Z7070 u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2022,Z7457,Z2022,Z2022⟩,(R u112 Z2474 112)⟩,⟨⟨Z611,Z3651,Z611,Z611⟩,⟨(R u96 Z1647 96),(R (R Z7227 u85 85) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u122 Z2165 122),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u122 Z2165 122),(R u122 Z2165 122)⟩,(R u117 Z2768 117)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z3868,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7370 u101 101),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u123 Z2229 123),(R (R Z7660 u85 85) u101 101),(R u123 Z2229 123),(R u123 Z2229 123)⟩,(R u123 Z3031 123)⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),(R u112 (R u96 Z3306 96) 112),(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1210 32),(R Z6822 u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1869,(R (R Z7436 u89 89) u101 101),Z1869,Z1869⟩,(R u112 Z2386 112)⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z3501,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,⟨(R u96 Z1452 96),(R (R Z7107 u85 85) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2061 112),(R Z7467 u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z2651 u50 50) u51 51)⟩,⟨⟨Z618,Z3793,Z618,Z618⟩,⟨Z1712,(R Z7244 u89 89),Z1712,Z1712⟩,⟨(R u122 Z2172 122),(R (R Z7605 u83 83) u101 101),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z2840⟩,⟨⟨Z993,(R (R Z6370 u82 82) u101 101),Z993,Z993⟩,⟨Z1822,(R Z7402 u82 82),Z1822,Z1822⟩,⟨(R u48 Z2254 48),(R Z7667 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3052⟩⟩,⟨⟨⟨(R u5 Z257 5),Z3335,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨(R u96 Z1245 96),(R Z6934 u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1943,Z7444,Z1943,Z1943⟩,(R u112 Z2429 112)⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z3613,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨(R u96 Z1546 96),(R Z7121 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2073 112),Z7478,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z2678 u114 114) u115 115)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3821,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7295 u85 85),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2184,(R (R Z7636 u85 85) u89 89),Z2184,Z2184⟩,Z2890⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R (R Z6462 u85 85) u101 101),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1846,(R Z7414 u83 83),Z1846,Z1846⟩,⟨(R u112 Z2281 112),(R (R Z7697 u89 89) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u117 Z3133 117)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u122 Z3190 122),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1102,(R (R Z6504 u89 89) u101 101),Z1102,Z1102⟩,⟨Z1853,(R (R Z7426 u85 85) u101 101),Z1853,Z1853⟩,⟨(R Z2342 u101 101),(R (R Z7711 u89 89) u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3489,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6975 u85 85),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R Z1974 u101 101),(R Z7453 u101 101),(R Z1974 u101 101),(R Z1974 u101 101)⟩,(R u48 Z2471 48)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3642,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1643 96),(R Z7194 u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2136,(R (R (R Z7514 u82 82) u89 89) u101 101),Z2136,Z2136⟩,Z2750⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z3861,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7335 u85 85) u101 101),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u123 Z2218 123),(R (R Z7644 u85 85) u101 101),(R u123 Z2218 123),(R u123 Z2218 123)⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R u48 (R u32 Z3283 32) 48),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1148,(R Z6785 u101 101),Z1148,Z1148⟩,⟨Z1859,(R Z7430 u85 85),Z1859,Z1859⟩,⟨(R u112 Z2377 112),(R Z7798 u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z380,Z3496,Z380,Z380⟩,⟨(R u96 Z1446 96),(R Z7071 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2024 u101 101),(R Z7461 u101 101),(R Z2024 u101 101),(R Z2024 u101 101)⟩,(R u112 Z2477 112)⟩,⟨⟨Z612,Z3719,Z612,Z612⟩,⟨(R u96 Z1649 96),(R (R Z7230 u85 85) u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2167,(R (R (R Z7570 u83 83) u85 85) u101 101),Z2167,Z2167⟩,Z2787⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4948,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7378,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u123 Z2231 123),(R (R Z7661 u85 85) u101 101),(R u123 Z2231 123),(R u123 Z2231 123)⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),(R u112 (R u96 Z3309 96) 112),(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u32 Z1216 32),(R (R Z6831 u89 89) u101 101),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1924,(R Z7437 u89 89),Z1924,Z1924⟩,(R u112 Z2388 112)⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z3505,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,⟨(R u96 Z1456 96),(R (R Z7110 u85 85) u101 101),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2064 112),Z7469,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z2652 u50 50) u51 51)⟩,⟨⟨Z706,Z3794,Z706,Z706⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7265 u101 101),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u122 Z2176 122),(R (R Z7633 u85 85) u89 89),(R u122 Z2176 122),(R u122 Z2176 122)⟩,Z2841⟩,⟨⟨Z999,(R (R Z6450 u85 85) u89 89),Z999,Z999⟩,⟨Z1828,(R (R Z7403 u82 82) u101 101),Z1828,Z1828⟩,⟨(R u112 Z2269 112),(R Z7668 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3351,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1307,(R Z6938 u101 101),Z1307,Z1307⟩,⟨Z1967,(R Z7445 u101 101),Z1967,Z1967⟩,(R u112 Z2431 112)⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z3632,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨(R u96 Z1556 96),(R Z7145 u101 101),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2074 112),Z7479,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u117 (R u113 Z2708 113) 117)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3823,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z7298,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2189,(R (R Z7637 u85 85) u89 89),Z2189,Z2189⟩,(R u57 (R u49 Z2910 49) 57)⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R (R Z6463 u85 85) u101 101),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1847,(R (R Z7415 u83 83) u101 101),Z1847,Z1847⟩,⟨(R u112 Z2286 112),(R (R Z7705 u89 89) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u117 Z3139 117)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3208,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1105,(R Z6602 u101 101),Z1105,Z1105⟩,⟨Z1854,(R Z7427 u85 85),Z1854,Z1854⟩,⟨(R Z2345 u101 101),(R Z7741 u101 101),(R Z2345 u101 101),(R Z2345 u101 101)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3491,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1420 32),(R (R Z6984 u89 89) u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z1989,Z7455,Z1989,Z1989⟩,(R u112 Z2472 112)⟩,⟨⟨Z512,Z3644,Z512,Z512⟩,⟨(R u96 Z1644 96),Z7197,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2145,(R (R Z7539 u82 82) u101 101),Z2145,Z2145⟩,(R (R Z2755 u50 50) u53 53)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z3862,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7336 u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u123 Z2223 123),(R Z7645 u85 85),(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),(R u48 (R u32 Z3284 32) 48),(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1161,(R (R Z6818 u85 85) u89 89),Z1161,Z1161⟩,⟨Z1860,(R Z7433 u85 85),Z1860,Z1860⟩,⟨(R u112 Z2378 112),(R Z7799 u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z385,Z3498,Z385,Z385⟩,⟨(R u96 Z1450 96),Z7081,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2044 48),(R Z7462 u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u112 Z2481 112)⟩,⟨⟨Z613,Z3756,Z613,Z613⟩,⟨(R u96 Z1652 96),(R Z7231 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u122 Z2168 122),(R (R Z7571 u83 83) u85 85),(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R (R Z2810 u51 51) u53 53)⟩,⟨⟨Z989,(R Z6302 u85 85),Z989,Z989⟩,⟨Z1818,Z7382,Z1818,Z1818⟩,⟨(R u123 Z2232 123),(R (R Z7662 u85 85) u101 101),(R u123 Z2232 123),(R u123 Z2232 123)⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),(R u112 (R u96 Z3310 96) 112),(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1236 96),(R Z6856 u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1930,(R Z7438 u89 89),Z1930,Z1930⟩,(R u112 Z2389 112)⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z3506,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,⟨(R u96 Z1458 96),(R Z7111 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2067 112),Z7473,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z2675 u114 114) u115 115)⟩,⟨⟨Z720,Z3799,Z720,Z720⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7273,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u122 Z2179 122),(R (R Z7634 u85 85) u89 89),(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z2864⟩,⟨⟨Z1005,(R (R Z6452 u85 85) u89 89),Z1005,Z1005⟩,⟨Z1834,(R Z7406 u82 82),Z1834,Z1834⟩,⟨(R u112 Z2275 112),(R Z7672 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3359,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1315,Z6941,Z1315,Z1315⟩,⟨Z1968,Z7447,Z1968,Z1968⟩,(R u112 Z2432 112)⟩,⟨⟨(R (R u73 Z455 73) u89 89),Z3635,(R (R u73 Z455 73) u89 89),(R (R u73 Z455 73) u89 89)⟩,⟨(R u96 Z1558 96),(R Z7180 u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2076 112),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u117 (R u113 Z2712 113) 117)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3829,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z7299 u101 101),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2204,(R (R Z7638 u85 85) u89 89),Z2204,Z2204⟩,(R u57 (R u49 Z2911 49) 57)⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z6466 u85 85),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1848,(R (R Z7423 u85 85) u89 89),Z1848,Z1848⟩,⟨(R u112 Z2287 112),(R (R Z7706 u89 89) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3154 u121 121)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9610 ok9610)
