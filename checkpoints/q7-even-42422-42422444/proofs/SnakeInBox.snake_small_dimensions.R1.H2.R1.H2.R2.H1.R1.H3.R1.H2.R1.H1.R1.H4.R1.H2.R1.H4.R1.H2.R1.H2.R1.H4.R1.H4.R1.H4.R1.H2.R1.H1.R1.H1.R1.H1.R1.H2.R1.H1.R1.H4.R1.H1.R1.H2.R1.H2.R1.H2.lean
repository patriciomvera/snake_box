import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s40975 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3490077) (lf 6125057705276382412822) (lf 286731)) (node (lf 1035927981531652230) (lf 7379382255796850196496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179226167328839) (lf 9150566939844758159404) (lf 179226167328839) (lf 179226167328839)) (node (lf 133056343867586) (lf 945847192018108454) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 9887797121270329483274) (lf 3195219) (lf 945866983562952742) (lf 9887797121270329483274)) (node (lf 12819226791) (lf 9297969744653746339864) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 8855365006862502707272) (lf 14966972615) (lf 14966972615)) (node (lf 13577380161132188794928) (lf 111059801374728) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1243039678521868309) (lf 3473789) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 11437512784544503480342) (lf 7600896313666168111132) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038939215151126) (lf 141296371138568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372058511608756486326) (lf 9002749775282748817420) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2080563215) (lf 954857684640038947) (lf 2080563215) (lf 2080563215)) (node (lf 12684992669) (lf 8043735266125826129950) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 945844441963970574) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099733975230) (lf 8707754993589701623822) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355786375) (lf 3506473) (lf 7748524306153106620438) (lf 13355786375)) (node (lf 97318121808009) (lf 7379409277394614468624) (lf 97318121808009) (lf 97318121808009)) (node (lf 4899528713) (lf 8855392017465150701620) (lf 4899528713) (lf 4899528713)) (node (lf 197919609782312) (lf 1157560357452955718) (lf 197919609782312) (lf 197919609782312))) (node (node (lf 25839664226315) (lf 3490145) (lf 1062960576022282310) (lf 25839664226315)) (node (lf 7583703081) (lf 8855419023669752184856) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 9372062992111659581512) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 9076545756577952743432) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6715326495144419672198) (lf 774698303698001936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655849) (lf 8043735265026314502172) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 1157560353292206088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827377979499) (lf 945866981818122252) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 8191210140627843072142) (lf 1135006070465789987) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 7822230227550390878248) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 141298384551956) (lf 6376087583) (lf 6376087583)) (node (lf 3293443) (lf 9076897040647423164430) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92918464454791) (lf 3424567) (lf 909818395200110628) (lf 92918464454791)) (node (lf 11068316686594672459788) (lf 7527172381168909221904) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436448781) (lf 9371900852629469298742) (lf 5436448781) (lf 5436448781)) (node (lf 13429734148749316948012) (lf 1157559258746617938) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 783713206245908614) (lf 3244397) (lf 1099008065007419500) (lf 783713206245908614)) (node (lf 16308986037) (lf 8043492070646436053020) (lf 16308986037) (lf 16308986037)) (node (lf 8929188018558074372242) (lf 9150566961834990714964) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134705544077493) (lf 6051171644292049518604) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119309428007063) (lf 1134990677302861848) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416524441) (lf 6862963501421172195358) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 891789700690919436) (lf 16711885013) (lf 16711885013)) (node (lf 139105067032763) (lf 111060204027918) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1315079681447600162) (lf 1117002666804314147) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1056817) (lf 7822320299542938452008) (lf 1056817) (lf 1056817)) (node (lf 17114587295) (lf 747686058896179222) (lf 17114587295) (lf 17114587295)) (node (lf 3211535) (lf 1062939679260966932) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7379454317793297612932) (lf 3293509) (lf 1126010968523882532) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 7379400274593406222360) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 8043708259921224646714) (lf 1695823) (lf 1695823)) (node (lf 17114734823) (lf 909804099669688328) (lf 17114734823) (lf 17114734823))) (node (node (lf 79724190736521) (lf 3309943) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363716799950966136852) (lf 9297933718055750565916) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1098999269854716114) (lf 9298276025712291807322) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672243) (lf 1098955282677137420) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1270046982769180682) (lf 918821190502735902) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 4094124077) (lf 7527109338470707314718) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 1157562552583929868) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 7305649321597894688782) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1026919682631049348) (lf 1117010363385823267) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 2105505) (lf 8855419032465845207080) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 747687708901818404) (lf 2105565) (lf 2105565)) (node (lf 3293463) (lf 1126008766681628692) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 8707601875600417259542) (lf 1597573)) (node (lf 22542605918217) (lf 5829873768000938803216) (lf 22542605918217) (lf 22542605918217)) (node (lf 127007486173319) (lf 7379508373079091216430) (lf 127007486173319) (lf 127007486173319)) (node (lf 134156258156708) (lf 1107976778603741222) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 112710479126669) (lf 3342675) (lf 1126010968658100262) (lf 112710479126669)) (node (lf 1564847) (lf 8043618169236979400728) (lf 1564847) (lf 1564847)) (node (lf 1712209) (lf 9150539933640156676168) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 909809597227909128) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 8855274910680699322396) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 747686057956655112) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393785) (lf 909818393589497868) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6375596047) (lf 1135001672419213347) (lf 6375596047) (lf 6375596047)) (node (lf 4228341815) (lf 9298140884738121613342) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 1062927586042937358) (lf 14832853149) (lf 14832853149)) (node (lf 1056889) (lf 945866981952339982) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11208417415) (lf 3506477) (lf 9224263832052555104278) (lf 11208417415)) (node (lf 792726454291169416) (lf 7822176171160722800656) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119310502125705) (lf 9150566944242804670516) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 141301338685522) (lf 1941613) (lf 1941613))) (node (node (lf 25840603750411) (lf 3195235) (lf 8707809067571555745862) (lf 25840603750411)) (node (lf 11879702673) (lf 9372080980121890029592) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 9298140910026889052236) (lf 14027399313) (lf 14027399313)) (node (lf 1675407238955171892) (lf 8707754990291166740488) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7896026205551489900678) (lf 927820693310300176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825639449) (lf 9298140883638609985564) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 1157503178955145228) (lf 5973401673) (lf 5973401673)) (node (lf 68727732002875) (lf 1126010966913269772) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 270361) (lf 981884780365135907) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 7822239234749645635624) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 17248632852) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 747680004065902612) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92918464454789) (lf 3350935) (lf 9076545771971115532324) (lf 92918464454789)) (node (lf 90673421238059478307602444) (lf 8043681215233716191248) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285802504204) (lf 9298122883533751631926) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104396091597) (lf 1157560360003092588) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 927837191354310790) (lf 3482023) (lf 1126034060818202740) (lf 927837191354310790)) (node (lf 16308953235) (lf 9371657643955939688476) (lf 16308953235) (lf 16308953235)) (node (lf 7852433491) (lf 9372062998708729348180) (lf 7852433491) (lf 7852433491)) (node (lf 9150688575524852891828) (lf 7748272099076415275020) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 972878685320454294) (lf 900805692213190684) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1531963) (lf 7379481342685233922078) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 945832893064945676) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663513274) (lf 1107963581577723918) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 125905692598437) (lf 1117004865827602467) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564849) (lf 9298059825442386935848) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 111061480161302) (lf 761945) (lf 761945)) (node (lf 3375377) (lf 891803990382395412) (lf 3375377) (lf 3375377)))) (node (node (node (lf 106507) (lf 3227975) (lf 9224317882944665042980) (lf 106507)) (node (lf 1433647) (lf 6862900447727854010392) (lf 1433647) (lf 1433647)) (node (lf 12322848423588720590862) (lf 9371909862027747311674) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17114734767) (lf 9076428662987640897544) (lf 17114734767) (lf 17114734767))) (node (node (lf 6493974569610265067656) (lf 3506553) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16443187381) (lf 8043564128240474112028) (lf 16443187381) (lf 16443187381)) (node (lf 1761367) (lf 9372063014101892137072) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 6124994649384040972300) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1286173) (lf 981871586225446942) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 8043618172535514284062) (lf 4094074909) (lf 4094074909)) (node (lf 1126020867820241098) (lf 1157507577135939598) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445872513900345131196) (lf 9002749776382260445198) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1324083581899038754) (lf 1117012562409111587) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1728707) (lf 9298239969427482083368) (lf 1728707) (lf 1728707)) (node (lf 1777825) (lf 1157533966891794468) (lf 1777825) (lf 1777825)) (node (lf 3424537) (lf 135253487173652) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 106662426886276) (lf 3162407) (lf 7305658333195195957270) (lf 106662426886276)) (node (lf 26940786647049) (lf 6862891436130552741904) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466154191170060422) (lf 9150485876150976970798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 111063963279430) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907479523460) (lf 3424599) (lf 9224317884044176670758) (lf 774704907479523460)) (node (lf 3288719405) (lf 8855337958876459368472) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 9298122893429356281928) (lf 7583965261) (lf 7583965261)) (node (lf 2023667) (lf 909817293809418248) (lf 2023667) (lf 2023667))) (node (node (lf 1252047977422454807) (lf 3539327) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819292311) (lf 7527172387765978988572) (lf 12819292311) (lf 12819292311)) (node (lf 122609976631447) (lf 111061480046600) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775554745) (lf 9076545758776975998988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 52231030431767) (lf 963865983540641827) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228309039) (lf 9372080983420424912926) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1157560353694859278) (lf 16980353229) (lf 16980353229)) (node (lf 2105593) (lf 1126010967047487502) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1122313) (lf 3440943) (lf 1107996569074843670) (lf 1122313)) (node (lf 12550791341) (lf 7822194185559232315408) (lf 12550791341) (lf 12550791341)) (node (lf 118760746303624) (lf 8043618185729653817398) (lf 118760746303624) (lf 118760746303624)) (node (lf 68726792478765) (lf 141303620386932) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961593097067841052682) (lf 3342691) (lf 9003074066341757288518) (lf 9961593097067841052682)) (node (lf 16174686381) (lf 6641539521041959993372) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157846528083) (lf 9150666037728258162766) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028069) (lf 1098989368880562184) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759301641) (lf 1080943082922598416) (lf 31337759301641) (lf 31337759301641)) (node (lf 8120639513) (lf 9298275991627431346204) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 1157507577001721868) (lf 5973385241) (lf 5973385241)) (node (lf 69827243499579) (lf 9224317869750525509644) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319065) (lf 954865381221548067) (lf 1319065) (lf 1319065)) (node (lf 516157) (lf 9371765736944066543656) (lf 516157) (lf 516157)) (node (lf 14967070927) (lf 141303082745876) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 1062931982679457812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261111941) (lf 3473729) (lf 8707755005684329529380) (lf 110512261111941)) (node (lf 12684992677) (lf 7896161305839299887120) (lf 12684992677) (lf 12684992677)) (node (lf 121509793849485) (lf 9372062982216054931510) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127590573) (lf 1157562559563251828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175854089) (lf 3228021) (lf 9224471030620763357266) (lf 26939175854089)) (node (lf 133053122248850) (lf 8043537106642709839900) (lf 133053122248850) (lf 133053122248850)) (node (lf 7852499029) (lf 9298140915524447191126) (lf 7852499029) (lf 7852499029)) (node (lf 69827109511255) (lf 9224011624975863758860) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3959676957) (lf 981870486713819164) (lf 3959676957) (lf 3959676957)) (node (lf 1548475) (lf 7379508364282998194206) (lf 1548475) (lf 1548475)) (node (lf 8255168603) (lf 1157554856002420748) (lf 8255168603) (lf 8255168603)) (node (lf 2072701) (lf 7305586271203111387150) (lf 2072701) (lf 2072701))) (node (node (lf 99517413499013) (lf 954876376337989667) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548465) (lf 8855364989270316662824) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 1062938032812687382) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490065) (lf 1098969576328445972) (lf 3490065) (lf 3490065)))) (node (node (node (lf 42332338626571) (lf 3375437) (lf 9224471005331995918372) (lf 42332338626571)) (node (lf 1360121175547961358) (lf 6862945483724127797272) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14027448519) (lf 9371927876426256826426) (lf 14027448519) (lf 14027448519)) (node (lf 15503843503) (lf 6124958618387998687240) (lf 15503843503) (lf 15503843503))) (node (node (lf 1237139) (lf 3219847) (lf 1237139) (lf 1237139)) (node (lf 134702591025317) (lf 8043591149838238384156) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 88520082333708) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310323383) (lf 8707538819708075819020) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 4093878285) (lf 918826688060915747) (lf 4093878285) (lf 4093878285)) (node (lf 8389107741) (lf 9371783745845017919518) (lf 8389107741) (lf 8389107741)) (node (lf 6241869901) (lf 747675612126429198) (lf 6241869901) (lf 6241869901)) (node (lf 2089087) (lf 909818393723715598) (lf 2089087) (lf 2089087))) (node (node (lf 96218610196615) (lf 1135039055815114787) (lf 96218610196615) (lf 96218610196615)) (node (lf 21743894600) (lf 9372080988917983051816) (lf 21743894600) (lf 21743894600)) (node (lf 876579) (lf 1157540563961659428) (lf 876579) (lf 876579)) (node (lf 3162395) (lf 1108000964973576212) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 90169349832837) (lf 3309863) (lf 9002758787979561713686) (lf 90169349832837)) (node (lf 101716168335525) (lf 8043483056850111528976) (lf 101716168335525) (lf 101716168335525)) (node (lf 5973286983) (lf 8043618184630142189620) (lf 5973286983) (lf 5973286983)) (node (lf 8121098281) (lf 1157554859894734918) (lf 8121098281) (lf 8121098281))) (node (node (lf 918828892453707908) (lf 3375457) (lf 9076897053841562697766) (lf 918828892453707908)) (node (lf 3288703017) (lf 9371864807339775852568) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 9371927884122838220872) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 909818393321062408) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 684626310546522128) (lf 118209782161559) (lf 118209782161559)) (node (lf 16577388695) (lf 7822338307344378200092) (lf 16577388695) (lf 16577388695)) (node (lf 135804116066455) (lf 1157554855733985288) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812229816) (lf 8707754992490189996044) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 855771900802154638) (lf 954862082686615587) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8523341871) (lf 8855220874082240544808) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 141297310679060) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 9224317870850037137422) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 9076743922658138800150) (lf 40134926082057)) (node (lf 1523884) (lf 7379517363785671557136) (lf 1523884) (lf 1523884)) (node (lf 113263389532354) (lf 9371846809433940754486) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129722466349) (lf 137452510519418) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938927759) (lf 3309929) (lf 1062964974337228882) (lf 96217938927759)) (node (lf 12550856885) (lf 7526983236581629083676) (lf 12550856885) (lf 12550856885)) (node (lf 120410953392339) (lf 8855401042256591503444) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205941) (lf 9002956938666584981512) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84628054252200188107210760) (lf 711652306357305368) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622839) (lf 7379454321087469649950) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 747686058225090572) (lf 14564384969) (lf 14564384969)) (node (lf 13946306040904549089338) (lf 675618010907705358) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1351717) (lf 918844280247222307) (lf 1351717) (lf 1351717)) (node (lf 499769) (lf 9150422822457658785832) (lf 499769) (lf 499769)) (node (lf 17114587351) (lf 137449758998548) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 747687700647411732) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110512261243017) (lf 3178821) (lf 945866983428735012) (lf 110512261243017)) (node (lf 15906349229) (lf 9372080975723843518480) (lf 15906349229) (lf 15906349229)) (node (lf 1062963875027697804) (lf 9150485882748046737466) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1135039063399366828) (lf 5534653800828964536328) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 82208726765350394861289480) (lf 3162487) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 64325524299813) (lf 6862963500321660567580) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704738771155) (lf 9372062999808240975958) (lf 134704738771155) (lf 134704738771155)) (node (lf 1684415537923154006) (lf 891789696731086860) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 3959676939) (lf 1134992876326117404) (lf 3959676939) (lf 3959676939)) (node (lf 16845889723) (lf 7896026205547059920926) (lf 16845889723) (lf 16845889723)) (node (lf 122610245066955) (lf 1107962482066202636) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732019261) (lf 9002686725987477143566) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 810742502202318980) (lf 1117009263874179107) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1515681) (lf 8043744278822639026216) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 1157560354231730198) (lf 2105567) (lf 2105567)) (node (lf 3293461) (lf 945864778902454292) (lf 3293461) (lf 3293461)))) (node (node (node (lf 42334217707533) (lf 3359055) (lf 8707755006783841157158) (lf 42334217707533)) (node (lf 11879702671) (lf 9297915701458217795608) (lf 11879702671) (lf 11879702671)) (node (lf 113813078204559) (lf 9298276008120105762874) (lf 113813078204559) (lf 113813078204559)) (node (lf 131956832059566) (lf 9002650693891923230728) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 46731190542357) (lf 3375485) (lf 46731190542357) (lf 46731190542357)) (node (lf 65425170161703) (lf 8043600157037493141532) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641372183) (lf 725156514947497992) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372063017957968363702) (lf 7305649320498383061004) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 120958896832669) (lf 1116985074618007587) (lf 120958896832669) (lf 120958896832669)) (node (lf 16980091067) (lf 7822338308443889827870) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 111060204134414) (lf 8389369941) (lf 8389369941)) (node (lf 14093889002893577273406) (lf 9076545759876487626766) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 819750800968704134) (lf 1144052856904466556) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 47834058006599) (lf 7527172396562072010796) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 891803996489564198) (lf 1876163) (lf 1876163)) (node (lf 3293467) (lf 1126029657402867732) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 17314365450) (lf 3359007) (lf 7305649325995941199894) (lf 17314365450)) (node (lf 1384489) (lf 7822104113566684741648) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 9298239971626505338924) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443613413) (lf 1157540564095877158) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121271134789642) (lf 3227987) (lf 1062960573874798630) (lf 9887797121271134789642)) (node (lf 11745419407) (lf 7379517368183718068248) (lf 11745419407) (lf 11745419407)) (node (lf 122609439662223) (lf 9150512912042392404040) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011597390000) (lf 945830694041583624) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1243039680132481045) (lf 3506557) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416639143) (lf 7822257242551085383708) (lf 12416639143) (lf 12416639143)) (node (lf 119311441748167) (lf 725162012505718792) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 9076536751577721241612) (lf 2039929) (lf 2039929))) (node (node (lf 4228112407) (lf 981879282806915107) (lf 4228112407) (lf 4228112407)) (node (lf 16980091053) (lf 8043744273325080887326) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 1157540562485264398) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 9002902898769591320590) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134610055) (lf 3375405) (lf 8707754997987748134934) (lf 10134610055)) (node (lf 101716168319113) (lf 7895918111459421437968) (lf 101716168319113) (lf 101716168319113)) (node (lf 663625) (lf 9150539922645040398388) (lf 663625) (lf 663625)) (node (lf 197920146653224) (lf 1126008769299300422) (lf 197920146653224) (lf 197920146653224))) (node (node (lf 25840603766799) (lf 3514795) (lf 1098989373041311814) (lf 25840603766799)) (node (lf 7583703057) (lf 9150566928849641881624) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 9372081006510169096264) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768852) (lf 9224119709167897591816) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7895918115861830975622) (lf 783705503086960656) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 8043744272225569259548) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061472918) (lf 1125988426656464904) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827377979483) (lf 1062960572129968140) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1318945) (lf 954863182198259747) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 8043591156435308150824) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 108862456250388) (lf 6376054863) (lf 6376054863)) (node (lf 3318163) (lf 9224470993237368012814) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110510650499207) (lf 3473719) (lf 7748380198661611896868) (lf 110510650499207)) (node (lf 11068532865974057410596) (lf 7600959357463881646096) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 7315628109) (lf 8043744286519220420662) (lf 7315628109) (lf 7315628109)) (node (lf 139104396091621) (lf 1108000967859552338) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927828394321764486) (lf 3285391) (lf 1108015264262176876) (lf 927828394321764486)) (node (lf 16308936851) (lf 8855148809891132719132) (lf 16308936851) (lf 16308936851)) (node (lf 8929206032956583854226) (lf 9298239993616737894484) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 6124958620587021942796) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 119309428007049) (lf 711654505380560924) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711622825) (lf 8043555122140730982430) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 1157533965281181708) (lf 14564368537) (lf 14564368537)) (node (lf 140204578857147) (lf 945833992576466958) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1315079681447624741) (lf 954875276826345507) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 96718788214909369626001440) (lf 7896107275837910876200) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 1157516373765963798) (lf 778333) (lf 778333)) (node (lf 3244303) (lf 1098968476816801812) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7379454317793767399558) (lf 3342661) (lf 8707809048879858073636) (lf 7379454317793767399558)) (node (lf 130304812884133) (lf 8043483061248158040088) (lf 130304812884133) (lf 130304812884133)) (node (lf 1504253957957607494) (lf 8043735281518988918842) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 16175128783) (lf 7748263089678137262088) (lf 16175128783) (lf 16175128783))) (node (node (lf 97316511015049) (lf 3342711) (lf 97316511015049) (lf 97316511015049)) (node (lf 11363716797751741415444) (lf 9371720694350722990108) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134154915848402) (lf 9372063002007264231514) (lf 134154915848402) (lf 134154915848402)) (node (lf 136905775538359) (lf 1107962482066096140) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1270064574955225098) (lf 927828389891694622) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 4094124061) (lf 7600896314765679738910) (lf 4094124061) (lf 4094124061)) (node (lf 999920078253867210) (lf 88520215658510) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 114852675792886373586534460) (lf 909817294212071438) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1368103) (lf 1135024762163740707) (lf 1368103) (lf 1368103)) (node (lf 9445588753034933305504) (lf 9150566937645734903848) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 747687706754334756) (lf 1810593) (lf 1810593)) (node (lf 3326231) (lf 115462277578772) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 9002749780780306956310) (lf 1204359)) (node (lf 2751782949) (lf 6198808649475800924176) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093634) (lf 8043618181331607306286) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2023655) (lf 1157560355305472038) (lf 2023655) (lf 2023655))) (node (node (lf 112711552868493) (lf 3391829) (lf 8707809049979369701414) (lf 112711552868493)) (node (lf 1433743) (lf 7822320290746845429784) (lf 1433743) (lf 1433743)) (node (lf 5436465229) (lf 8043744296414825070664) (lf 5436465229) (lf 5436465229)) (node (lf 2007283) (lf 9076473698983914684424) (lf 2007283) (lf 2007283))) (node (node (lf 47830836387863) (lf 3408255) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 9150422815860589019164) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 1157516372826439688) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147481) (lf 7748380185467472363532) (lf 8121147481) (lf 8121147481))) (node (node (lf 6375858207) (lf 918829986595848227) (lf 6375858207) (lf 6375858207)) (node (lf 4228341807) (lf 9371927861033094037534) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 1098966829294845966) (lf 14832804045) (lf 14832804045)) (node (lf 1056881) (lf 1062960572264185870) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13355901063) (lf 3522861) (lf 945866982489210902) (lf 13355901063)) (node (lf 828755251310133384) (lf 8043537100045640073232) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118761216090310) (lf 9298239976024551850036) (lf 118761216090310) (lf 118761216090310)) (node (lf 68727060930667) (lf 129755929387116) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 43433863536651) (lf 3228003) (lf 9002956972751445442630) (lf 43433863536651)) (node (lf 16174686383) (lf 6198817663272125448220) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 9372026965513663807564) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576213) (lf 9076689871766028861448) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026205551422750854) (lf 954842291477176336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120639541) (lf 9371927859933582409756) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 88520081440780) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 8707809035685718540300) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270353) (lf 1116992771199516707) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 7896026211044618059816) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 115459526115348) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 891795194289242132) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110510650499205) (lf 3375425) (lf 9224119724561060380708) (lf 110510650499205)) (node (lf 11879686309) (lf 9150485859658302554128) (lf 11879686309) (lf 11879686309)) (node (lf 130306155323595) (lf 9298140897932261146678) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091565) (lf 1126029660020228204) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1187857) (lf 3506545) (lf 1126035160329830518) (lf 1187857)) (node (lf 16308986003) (lf 6641584557038233780252) (lf 16308986003) (lf 16308986003)) (node (lf 5704933397) (lf 9372081013107238862932) (lf 5704933397) (lf 5704933397)) (node (lf 9298262528114529304756) (lf 8707502790911056789516) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7969822190145161576584) (lf 918820090991108124) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8254890043) (lf 7895990176750040891422) (lf 8254890043) (lf 8254890043)) (node (lf 1794139) (lf 945844441829752844) (lf 1794139) (lf 1794139)) (node (lf 1144052860663316666) (lf 1125977980355641358) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 99517145063557) (lf 1135019264605519907) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564833) (lf 9371846801737359360040) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 141300801388566) (lf 761937) (lf 761937)) (node (lf 3408145) (lf 111061814788116) (lf 3408145) (lf 3408145)))) (node (node (node (lf 122891) (lf 3260743) (lf 9003074047650059616292) (lf 122891)) (node (lf 11142112670088899641358) (lf 7379409281792660979736) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858300615) (lf 8855419042361449857082) (lf 114912858300615) (lf 114912858300615)) (node (lf 16174932143) (lf 639585915219591176) (lf 16174932143) (lf 16174932143))) (node (node (lf 7674638256168252850316) (lf 3539321) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058213) (lf 6862999529118679597084) (lf 12685058213) (lf 12685058213)) (node (lf 65426915254343) (lf 9372081028500401651824) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775440055) (lf 7305586270103599759372) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1946329101) (lf 981891931754414110) (lf 1946329101) (lf 1946329101)) (node (lf 8389107765) (lf 8855274911780210950174) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967331868874) (lf 738678859104550926) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445872513900345000124) (lf 9076536752677232869390) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1324087979945549858) (lf 1135026961187029027) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 5704884297) (lf 9372026945722454507560) (lf 5704884297) (lf 5704884297)) (node (lf 2105553) (lf 111061681578020) (lf 2105553) (lf 2105553)) (node (lf 3473689) (lf 137452510461972) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 9463472261) (lf 3211559) (lf 909818394260586518) (lf 9463472261)) (node (lf 2751766537) (lf 7379400270195359711248) (lf 2751766537) (lf 2751766537)) (node (lf 8486466157489704943750) (lf 9150666020136072118318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 141300801781830) (lf 16577781927) (lf 16577781927))) (node (node (lf 918820095555379332) (lf 3473751) (lf 9003074048749571244070) (lf 918820095555379332)) (node (lf 3288719401) (lf 9150485864056349065240) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 9371909869724328706120) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 7748371176069194350600) (lf 16846315731) (lf 16846315731))) (node (node (lf 1252047979033067543) (lf 107212852977692) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16577454263) (lf 7822320292945868685340) (lf 16577454263) (lf 16577454263)) (node (lf 135804116164807) (lf 141300801273864) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641107641) (lf 9224119711366920847372) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 86441664369572614550765582) (lf 981880382318559267) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228309023) (lf 8043555127638289121320) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 1125988427059118094) (lf 14832738461) (lf 14832738461)) (node (lf 2105585) (lf 8707809036785230168078) (lf 2105585) (lf 2105585)))) (node (node (node (lf 22541666230281) (lf 3457327) (lf 1126010967584358422) (lf 22541666230281)) (node (lf 12483674284) (lf 7379481334988652527632) (lf 12483674284) (lf 12483674284)) (node (lf 972891882211819656) (lf 9297996782744185028662) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 59930564993069) (lf 141303754604662) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9961593105864873598986) (lf 3178857) (lf 9076861042636729712710) (lf 9961593105864873598986)) (node (lf 11879653521) (lf 6715326497336932417564) (lf 11879653521) (lf 11879653521)) (node (lf 185823237144659) (lf 9372026966613175435342) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028053) (lf 1107996568135319560) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 31337759285257) (lf 1116971880478433296) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639157) (lf 9372062967922403770396) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 738678858970333196) (lf 5973286937) (lf 5973286937)) (node (lf 67627146502203) (lf 9003074034455920082956) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1319057) (lf 963872580610506787) (lf 1319057) (lf 1319057)) (node (lf 516153) (lf 7379535391378320605224) (lf 516153) (lf 516153)) (node (lf 17114587355) (lf 134151224066068) (lf 17114587355) (lf 17114587355)) (node (lf 3178761) (lf 1098960780235292692) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001391241) (lf 3506497) (lf 9002902910864219226148) (lf 92919001391241)) (node (lf 11611185293) (lf 8043744265628499492880) (lf 11611185293) (lf 11611185293)) (node (lf 130305886871693) (lf 9372080996614564446262) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 1157562559697469558) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 26939175837705) (lf 3277173) (lf 26939175837705) (lf 26939175837705)) (node (lf 133053390684306) (lf 9150341751067296202780) (lf 133053390684306) (lf 133053390684306)) (node (lf 6241820693) (lf 9371927891819419615318) (lf 6241820693) (lf 6241820693)) (node (lf 69827109511223) (lf 675616911396077580) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6107160605) (lf 981891931620196380) (lf 6107160605) (lf 6107160605)) (node (lf 16845873339) (lf 7822230222052832739358) (lf 16845873339) (lf 16845873339)) (node (lf 8255135827) (lf 1098955282677243916) (lf 8255135827) (lf 8255135827)) (node (lf 68727732084845) (lf 909809597630562318) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 125906229502117) (lf 981897974504865827) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548449) (lf 9150512894450206359592) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 1157554856673509398) (lf 1827037) (lf 1827037)) (node (lf 3522833) (lf 1107976775717404692) (lf 3522833) (lf 3522833)))) (node (node (node (lf 42333143932939) (lf 3391821) (lf 9224480012531250675748) (lf 42333143932939)) (node (lf 11142112670088899641358) (lf 7379454317788934766616) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858267791) (lf 9150666026733141884986) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114456239) (lf 7305550239107557474312) (lf 17114456239) (lf 17114456239))) (node (node (lf 14161207443) (lf 3244411) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520925860) (lf 9297969746852769595420) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 47834326425623) (lf 88520216551438) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310192311) (lf 9002686724887965515788) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6241361933) (lf 954855485616750627) (lf 6241361933) (lf 6241361933)) (node (lf 12685107381) (lf 7600959365160463040542) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 1157516373229092878) (lf 8389369947) (lf 8389369947)) (node (lf 14093889002893577470046) (lf 7748380186566983991310) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 127005338443943) (lf 1144046259834699888) (lf 127005338443943) (lf 127005338443943)) (node (lf 21743960136) (lf 7896026213243641315372) (lf 21743960136) (lf 21743960136)) (node (lf 23757406242) (lf 1157559255659610148) (lf 23757406242) (lf 23757406242)) (node (lf 3195163) (lf 1126015363751493652) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 9597689991) (lf 3326247) (lf 9076545764274534137878) (lf 9597689991)) (node (lf 92919941079177) (lf 9371648630159615164432) (lf 92919941079177) (lf 92919941079177)) (node (lf 598087) (lf 7822320306140008218676) (lf 598087) (lf 598087)) (node (lf 7583899689) (lf 1098987171535028294) (lf 7583899689) (lf 7583899689))) (node (node (lf 7527046286980976582788) (lf 3408225) (lf 9224471006431507546150) (lf 7527046286980976582788)) (node (lf 3288702993) (lf 7896161310237346398232) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 9298239987019668127816) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 7748380183268449107976) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118208171532435) (lf 702640709056036880) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 8043699236229295472668) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1098966828892192776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315055288) (lf 9002902897670079692812) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 999887088878010510) (lf 963869282075574307) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8523341855) (lf 9150368779262130241576) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 90170758299668) (lf 6376087639) (lf 6376087639)) (node (lf 3219847) (lf 9003074035555431710734) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188972293469110281) (lf 3424565) (lf 9076861016248450646038) (lf 1188972293469110281)) (node (lf 1523886) (lf 9371765723749927010320) (lf 1523886) (lf 1523886)) (node (lf 119860459299010) (lf 9371864823832450269238) (lf 119860459299010) (lf 119860459299010)) (node (lf 68726792233005) (lf 141304023040122) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124972175) (lf 3342697) (lf 1098993771356258386) (lf 113810124972175)) (node (lf 12282405011) (lf 7600770212876601507868) (lf 12282405011) (lf 12282405011)) (node (lf 120410819158163) (lf 9150548947436481200212) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641074869) (lf 9224317867551502254088) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84628054252200188107194376) (lf 954846689523687448) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622761) (lf 7822176178857304195102) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 747674512614801420) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140467) (lf 738668406630416398) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10773132750418941878306) (lf 954873077803057187) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 499761) (lf 9297996775047603634216) (lf 499761) (lf 499761)) (node (lf 14967038111) (lf 141304022384660) (lf 14967038111) (lf 14967038111)) (node (lf 3178765) (lf 891802890870751252) (lf 3178765) (lf 3178765)))) (node (node (node (lf 6198790635083801870468) (lf 3195205) (lf 1062960573740580900) (lf 6198790635083801870468)) (node (lf 15906218125) (lf 5829873772398985314328) (lf 15906218125) (lf 15906218125)) (node (lf 8707854109071898132620) (lf 9298059835337991585850) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994217999302828) (lf 6051162634893771505672) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 82209907429036952849072140) (lf 3211639) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987297813) (lf 7379472334386467536924) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206611) (lf 9150666044325327929434) (lf 134705007206611) (lf 134705007206611)) (node (lf 1684415537923153974) (lf 111060069810188) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 6107160587) (lf 783713199668355102) (lf 6107160587) (lf 6107160587)) (node (lf 16845889723) (lf 8043600158137004769310) (lf 16845889723) (lf 16845889723)) (node (lf 138003676356819) (lf 1107974028415385612) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792889672658419804) (lf 9076473702282449567758) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1026919682631073957) (lf 1135023662652096547) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105529) (lf 8855401018067335692328) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 1125988427595989014) (lf 1826977) (lf 1826977)) (node (lf 3326229) (lf 1062958370958917652) (lf 3326229) (lf 3326229)))) (node (node (node (lf 42334217805837) (lf 3457359) (lf 9002902911963730853926) (lf 42334217805837)) (node (lf 1450159) (lf 7379481339386699038744) (lf 1450159) (lf 1450159)) (node (lf 14966972619) (lf 9372062984415078187066) (lf 14966972619) (lf 14966972619)) (node (lf 139654084542638) (lf 738665108095533064) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 46732801155093) (lf 3391869) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 9371765730346996776988) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907479) (lf 725157614459142152) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372063017957968232630) (lf 909817294077853708) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 990895282853224588) (lf 810742494416699427) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685058221) (lf 8043699237328807100446) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 111061480095758) (lf 6241820701) (lf 6241820701)) (node (lf 14093889002893308837950) (lf 9224119712466432475150) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1035927981531660455) (lf 5756068777307456864272) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1468220762757857351) (lf 8043699245025388494892) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1990887) (lf 1157533967026012198) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 1108019656671526932) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1106053) (lf 3490079) (lf 909817294748942358) (lf 1106053)) (node (lf 26940786663461) (lf 7895891089861657165840) (lf 26940786663461) (lf 26940786663461)) (node (lf 113812943986823) (lf 9372026947921477763116) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906676901) (lf 1157554857747251238) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 3277139) (lf 1098989370893828134) (lf 95117487743109)) (node (lf 1433767) (lf 9371765728147973521432) (lf 1433767) (lf 1433767)) (node (lf 13893165199) (lf 7896161336625625464904) (lf 13893165199) (lf 13893165199)) (node (lf 16577896691) (lf 1098953083653881864) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243039680132513813) (lf 3539325) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416639127) (lf 7896044218846057807900) (lf 12416639127) (lf 12416639127)) (node (lf 135804250415315) (lf 1157507576733286408) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147509) (lf 9224110704167666089996) (lf 8121147509) (lf 8121147509))) (node (node (lf 6375596055) (lf 1080958476085461027) (lf 6375596055) (lf 6375596055)) (node (lf 16980091037) (lf 8855419026968287068190) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 1062927584633036814) (lf 14832853197) (lf 14832853197)) (node (lf 1056895) (lf 9076689875064563744782) (lf 1056895) (lf 1056895)))) (node (node (node (lf 11208351879) (lf 3391789) (lf 9002902903167637831702) (lf 11208351879)) (node (lf 6789194545579406164104) (lf 8043492064049366286352) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 598025) (lf 9298113875234985246772) (lf 598025) (lf 598025)) (node (lf 8255283307) (lf 1157562556476244038) (lf 8255283307) (lf 8255283307))) (node (node (lf 43432789811215) (lf 3539297) (lf 1107996572296069190) (lf 43432789811215)) (node (lf 11879702701) (lf 9298239960631389061144) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 9371900864724097204300) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768820) (lf 909835985507368968) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7896026205551489900690) (lf 900799095143424016) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8120639543) (lf 8855419025868775440412) (lf 8120639543) (lf 8120639543)) (node (lf 9076798001593970114710) (lf 1157562552315494408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827377979451) (lf 1098989369148997644) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270367) (lf 954870335600754742) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 9297969753449839362088) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 141300532297748) (lf 8523604055) (lf 8523604055)) (node (lf 3326211) (lf 9224480000436622770190) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261111943) (lf 3522871) (lf 8707610890496253411364) (lf 110512261111943)) (node (lf 11068532865974057410572) (lf 7822320286348798918672) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 6241755149) (lf 8855401025763917086774) (lf 6241755149) (lf 6241755149)) (node (lf 132507057823949) (lf 1157560358258262098) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 927837190414786694) (lf 3375473) (lf 1126029662771691628) (lf 927837190414786694)) (node (lf 12550856851) (lf 9150296715071022415900) (lf 12550856851) (lf 12550856851)) (node (lf 8929206034056095482002) (lf 9372026969911710318676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513076) (lf 7305550241306580729868) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 828750302635278472) (lf 878288799225069596) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 9371720695450234617886) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 111061480079372) (lf 16711885001) (lf 16711885001)) (node (lf 140204578660539) (lf 1062927584632930318) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 99517413531813) (lf 981896874993221667) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564861) (lf 8043681228427855724584) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 891801246972297238) (lf 778329) (lf 778329)) (node (lf 3293455) (lf 1107975676205760532) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7379454317793767399556) (lf 3162439) (lf 9002956954059747770404) (lf 7379454317793767399556)) (node (lf 130303739076749) (lf 9150287705672744402968) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322848423588720590862) (lf 8043744288718243676218) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175128751) (lf 8707493781512778776584) (lf 16175128751) (lf 16175128751))) (node (node (lf 97316510998665) (lf 3424633) (lf 97316510998665) (lf 97316510998665)) (node (lf 93091568025198314593222676) (lf 6862972507520915324956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134155184283858) (lf 9372081016405773746266) (lf 134155184283858) (lf 134155184283858)) (node (lf 140204444672231) (lf 1125976880844013580) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1270064576834273290) (lf 954849988058570782) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 8389107771) (lf 7822257243650597011486) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967399051474) (lf 141296773791758) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 139105067245805) (lf 7748371179367729233934) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 30239724216359) (lf 1144031961552699427) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 9298140890235679752232) (lf 1630403) (lf 1630403)) (node (lf 1777873) (lf 1157516374705487908) (lf 1777873) (lf 1777873)) (node (lf 3375385) (lf 129755928952852) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 9076536757075279380502) (lf 1597575)) (node (lf 3288670247) (lf 6420169578360718196752) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 7600959373956556062766) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892551) (lf 1125991177113255974) (lf 1892551) (lf 1892551))) (node (node (lf 112711552835717) (lf 3539285) (lf 9002956955159259398182) (lf 112711552835717)) (node (lf 11745419407) (lf 7896107267041817853976) (lf 11745419407) (lf 11745419407)) (node (lf 5436465225) (lf 8855401035659521736776) (lf 5436465225) (lf 5436465225)) (node (lf 16846348531) (lf 6125057697579801018376) (lf 16846348531) (lf 16846348531))) (node (node (lf 47832447000599) (lf 3473791) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 9297996768450533867548) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976631495) (lf 891801246032773128) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147449) (lf 8707610877302113878028) (lf 8121147449) (lf 8121147449))) (node (node (lf 34636696838159) (lf 927837185984806947) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341791) (lf 9372026940224896368670) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 1157559254183215118) (lf 16980353237) (lf 16980353237)) (node (lf 2105599) (lf 1098989369283215374) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 1062960572801056790) (lf 13356032135)) (node (lf 828759099802173576) (lf 9150341744470226436112) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 972891882211819656) (lf 9372026952319524274228) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129722712141) (lf 141303083516012) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 43433863667727) (lf 3260771) (lf 9076743949046417866822) (lf 43433863667727)) (node (lf 11879686313) (lf 6346391615862070296604) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 9372062994310682837068) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 945866981549686792) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1253401) (lf 963849490866135056) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 9298239962830412316700) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 141296639574028) (lf 5973401625) (lf 5973401625)) (node (lf 69827243630683) (lf 9002956940865608237068) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1319071) (lf 1144014369366392867) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 8855256902879259574312) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 141301337702420) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 111060740915220) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92919001325701) (lf 3408193) (lf 909835987386417188) (lf 92919001325701)) (node (lf 11879686285) (lf 7822338300747308433424) (lf 11879686285) (lf 11879686285)) (node (lf 114912724082829) (lf 9150666024534118629430) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057627309) (lf 1157562559026380908) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9346855575561) (lf 3539313) (lf 9003074072938827055186) (lf 9346855575561)) (node (lf 102266796671122) (lf 6862945485923151052828) (lf 102266796671122) (lf 102266796671122)) (node (lf 64327135158293) (lf 8855419057754612645974) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040562678857908) (lf 9002650696090946486284) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 972878685320454280) (lf 954848888546943004) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8254906427) (lf 8043564129339985739806) (lf 8254906427) (lf 8254906427)) (node (lf 8255152219) (lf 945832896219463692) (lf 8255152219) (lf 8255152219)) (node (lf 1135045111048782010) (lf 6051207674188580175886) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 125906229469349) (lf 1144026463994478627) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105535) (lf 9150503887250951602216) (lf 2105535) (lf 2105535)) (node (lf 1056857) (lf 945844442500841494) (lf 1056857) (lf 1056857)) (node (lf 3440913) (lf 945847186716147732) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1155085) (lf 3293511) (lf 9076861023945032040484) (lf 1155085)) (node (lf 1360121175547961382) (lf 8043492068447412797464) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14027448523) (lf 9150566947541339553850) (lf 14027448523) (lf 14027448523)) (node (lf 17114652879) (lf 5534662808028219293704) (lf 17114652879) (lf 17114652879))) (node (node (lf 7674638256168252850312) (lf 3162491) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16443220149) (lf 7379508363183486566428) (lf 16443220149) (lf 16443220149)) (node (lf 48934106488855) (lf 9372081032898448162936) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775308983) (lf 909809597496344588) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 4093878293) (lf 1116979577059827742) (lf 4093878293) (lf 4093878293)) (node (lf 4094009373) (lf 9150422816960100646942) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1157515273717448718) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 9224110705267177717774) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1324087980348203042) (lf 1144034160575987747) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 178126521466952) (lf 9298275998224501112872) (lf 178126521466952) (lf 178126521466952)) (node (lf 1712289) (lf 141300801503268) (lf 1712289) (lf 1712289)) (node (lf 3490073) (lf 1062964968028782612) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 11074084997) (lf 3227943) (lf 7748380190965030502422) (lf 11074084997)) (node (lf 89462576903014139050622984) (lf 7600761199080276983824) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1646665) (lf 9372026949020989390894) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 945864784204152902) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401540) (lf 3539287) (lf 9076861025044543668262) (lf 918828891648401540)) (node (lf 3288719377) (lf 7822338305145354944536) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 8855419050058031251528) (lf 5436416017) (lf 5436416017)) (node (lf 2056435) (lf 8707601867903835865096) (lf 2056435) (lf 2056435))) (node (node (lf 10256777044239291973655) (lf 107212987195422) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12282290327) (lf 8043681221830785957916) (lf 12282290327) (lf 12282290327)) (node (lf 118211661586583) (lf 945844441561317384) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284696) (lf 909835985775804428) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 105014031999119) (lf 1135002771930857507) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341879) (lf 9297933724652820332584) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 1157562552718147598) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 9002956941965119864846) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852274697) (lf 3506479) (lf 8707809041183276679190) (lf 40133852274697)) (node (lf 12483674284) (lf 7379508356586416799760) (lf 12483674284) (lf 12483674284)) (node (lf 118761216090248) (lf 8855337975369133785142) (lf 118761216090248) (lf 118761216090248)) (node (lf 68727060930637) (lf 137452510461985) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96216999387271) (lf 3211625) (lf 9224471024023693590598) (lf 96216999387271)) (node (lf 16174686377) (lf 6862900449926877265948) (lf 16174686377) (lf 16174686377)) (node (lf 185823505580115) (lf 9372081009808703979598) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028021) (lf 1126010966644834312) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 48929945329673) (lf 1134986279256350736) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639145) (lf 9372080982320913285148) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 1157515273583230988) (lf 8120901657) (lf 8120901657)) (node (lf 13946306041455445885018) (lf 9076861010750892507148) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 303139) (lf 981886979388424227) (lf 303139) (lf 303139)) (node (lf 516145) (lf 8043618178033072422952) (lf 516145) (lf 516145)) (node (lf 14967070879) (lf 141303619682324) (lf 14967070879) (lf 14967070879)) (node (lf 3211529) (lf 1107967979624251412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187435657) (lf 3522881) (lf 9076689887159191650340) (lf 110511187435657)) (node (lf 15906218149) (lf 9298140877041540218896) (lf 15906218149) (lf 15906218149)) (node (lf 1062970472298815690) (lf 8043681238323460374586) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104127393965) (lf 5239505895649074839560) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361882121) (lf 3309941) (lf 44531361882121) (lf 44531361882121)) (node (lf 133053390700690) (lf 9297915703657241051164) (lf 133053390700690) (lf 133053390700690)) (node (lf 7852433429) (lf 9150666042126304673878) (lf 7852433429) (lf 7852433429)) (node (lf 66528440148023) (lf 738667307118788620) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6107144203) (lf 1080949679992365084) (lf 6107144203) (lf 6107144203)) (node (lf 16845873339) (lf 8043591150937750011934) (lf 16845873339) (lf 16845873339)) (node (lf 121510733439179) (lf 1098966829160628236) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084829) (lf 7748308128972945932302) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 125905692565637) (lf 963886874261880867) (lf 125905692565637) (lf 125905692565637)) (node (lf 2105533) (lf 7896161319033439420456) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 1098966829831716886) (lf 1827033) (lf 1827033)) (node (lf 3178773) (lf 1125991174495322132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 24740957921293) (lf 3457357) (lf 909835987520634918) (lf 24740957921293)) (node (lf 1360121175480778766) (lf 7822176175558769311768) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 14027448463) (lf 9298239979323086733370) (lf 14027448463) (lf 14027448463)) (node (lf 139654084739278) (lf 909805199181332488) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 1728659) (lf 3277179) (lf 1728659) (lf 1728659)) (node (lf 1499191) (lf 6863008536317934354460) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 10805583892) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805189939383) (lf 9076473701182937939980) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663781805736230924) (lf 954870334661230632) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107373) (lf 8043681222930297585694) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 891801246435426318) (lf 6241869853) (lf 6241869853)) (node (lf 14093889002893577470014) (lf 8707610878401625505806) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 127004935774343) (lf 1135043453861691427) (lf 127004935774343) (lf 127004935774343)) (node (lf 21743960140) (lf 9371765739143089799212) (lf 21743960140) (lf 21743960140)) (node (lf 1892581) (lf 1157560355171254308) (lf 1892581) (lf 1892581)) (node (lf 3244315) (lf 1099008059235991572) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 10134560903) (lf 3375401) (lf 9224119716864478986262) (lf 10134560903)) (node (lf 97318121824393) (lf 6198817656675055681552) (lf 97318121824393) (lf 97318121824393)) (node (lf 4899528713) (lf 7822338320538517733428) (lf 4899528713) (lf 4899528713)) (node (lf 8120770601) (lf 1157559257941311558) (lf 8120770601) (lf 8120770601))) (node (node (lf 1171471) (lf 3440993) (lf 9224480013630762303526) (lf 1171471)) (node (lf 7583703085) (lf 8043735262827291246616) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 9372026963314640552008) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 8707610875103090622472) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782210711) (lf 711647908310794256) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 9371864809538799108124) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 1157559253780561928) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410180837560) (lf 9076689873965052117004) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 999903581619609750) (lf 981883680853491747) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819325111) (lf 9371729708147047514152) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 141298250317844) (lf 6376087631) (lf 6376087631)) (node (lf 3227907) (lf 9076861011850404134926) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188989886728896521) (lf 3506485) (lf 9076897045045469675542) (lf 1188989886728896521)) (node (lf 1417261) (lf 7379535378184181071888) (lf 1417261) (lf 1417261)) (node (lf 119860593516738) (lf 7896161326730020814902) (lf 119860593516738) (lf 119860593516738)) (node (lf 13429788193594314408012) (lf 1157554860700041298) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 113811198713999) (lf 3457387) (lf 1108000970611015762) (lf 113811198713999)) (node (lf 16308953269) (lf 7822131141761518780444) (lf 16308953269) (lf 16308953269)) (node (lf 133605092909203) (lf 9298122900026426048596) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461525) (lf 639588114242846732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715094462601) (lf 963853888912646168) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622745) (lf 8043537107742221467678) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 891789696731193356) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140411) (lf 747675606019375118) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1315075283132653602) (lf 981894675969933347) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 466993) (lf 9371783751342576058408) (lf 466993) (lf 466993)) (node (lf 17114587343) (lf 738678859641421846) (lf 17114587343) (lf 17114587343)) (node (lf 3244301) (lf 111061680554004) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7379382255801213173892) (lf 3227973) (lf 1098989370759610404) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 6198808653873847435288) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097464460) (lf 9371846811632964010042) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135039063399170220) (lf 6124949611188743929864) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11363464596172608667668) (lf 7822194192156302082076) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1098999269854716114) (lf 9298239996915272777818) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684412239320891446) (lf 945832893064839180) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 6107389983) (lf 819741997224189982) (lf 6107389983) (lf 6107389983)) (node (lf 2056379) (lf 9371765731446508404766) (lf 2056379) (lf 2056379)) (node (lf 138003676356811) (lf 1107962482805096460) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672658419772) (lf 9224047654872394416142) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1026915284316102788) (lf 1144030862041055267) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1450145) (lf 9150548923247225389096) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 1157562553255018518) (lf 1810649) (lf 1810649)) (node (lf 3211543) (lf 1098987168514752532) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9887652997286160605194) (lf 3490127) (lf 9076689888258703278118) (lf 9887652997286160605194)) (node (lf 97318524477583) (lf 7379508360984463310872) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 9372080998813587701818) (lf 122609439694991) (lf 122609439694991)) (node (lf 139653413453998) (lf 747672307484491784) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437260579666835849238) (lf 7379535384781250838556) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65426780905495) (lf 1157503178686709768) (lf 65426780905495) (lf 65426780905495)) (node (lf 9150697582724241866934) (lf 7748371178268217606156) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 990895282853224588) (lf 900814488306286627) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685058205) (lf 8043708244528061857822) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 111060204920846) (lf 8389369933) (lf 8389369933)) (node (lf 17114816759) (lf 909835985910022158) (lf 17114816759) (lf 17114816759))) (node (node (lf 1035923583082487942) (lf 5829855753602429288464) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 179225630408775) (lf 9371864818334892130348) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892547) (lf 111061815795750) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 1126034055449444372) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 1204357) (lf 3178789) (lf 7748371183765775745046) (lf 1204357)) (node (lf 31338833174565) (lf 8043465042451602014224) (lf 31338833174565) (lf 31338833174565)) (node (lf 118211393151111) (lf 9372080991117006307372) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547813) (lf 1157559255793827878) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293082253) (lf 3293523) (lf 1107996570148585510) (lf 95118293082253)) (node (lf 12819226767) (lf 7379535382582227583000) (lf 12819226767) (lf 12819226767)) (node (lf 8191291231262545068174) (lf 8855392028460266979400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 7305586267904576503816) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 16577405111) (lf 8043618171436002656284) (lf 16577405111) (lf 16577405111)) (node (lf 119311441748119) (lf 738678858701897736) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393817) (lf 7305658327697637818380) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 4228112399) (lf 1116987273641295907) (lf 4228112399) (lf 4228112399)) (node (lf 1564735) (lf 9150566932148176764958) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 1062938032275816462) (lf 16980353243) (lf 16980353243)) (node (lf 1056893) (lf 9224263827654508593166) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13355835527) (lf 3457325) (lf 9076689879462610255894) (lf 13355835527)) (node (lf 828759099802173604) (lf 7379454313390888255504) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912455614601) (lf 8855419039062914973748) (lf 114912455614601) (lf 114912455614601)) (node (lf 199019792793707) (lf 115462278226002) (lf 199019792793707) (lf 199019792793707))) (node (node (lf 43433863553039) (lf 3162467) (lf 1126010970805583942) (lf 43433863553039)) (node (lf 11879702697) (lf 9372026936926361485336) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 8855419052257054507084) (lf 16174948553) (lf 16174948553)) (node (lf 1675405039931916340) (lf 7748524298456525225992) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7896026202252887867526) (lf 918813493921341456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639465) (lf 9150566931048665137180) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 725157614727577612) (lf 5973401685) (lf 5973401685)) (node (lf 68727732002907) (lf 1107996568403755020) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 270365) (lf 963870381587218467) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 7379517376979811090472) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 13557309460) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 738672804676943892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 84122371432581) (lf 3359035) (lf 9002758795676143108132) (lf 84122371432581)) (node (lf 11068532865973856010252) (lf 7896107262643771342864) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7315496973) (lf 9150548930943806783542) (lf 7315496973) (lf 7315496973)) (node (lf 132507057823917) (lf 1157562557281550418) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927837191354318991) (lf 3457393) (lf 1108019662308687988) (lf 927837191354318991)) (node (lf 16308986039) (lf 9297870667660967264284) (lf 16308986039) (lf 16308986039)) (node (lf 1744981) (lf 9298276022413756923988) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 909805199449767948) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 972865490711134344) (lf 878304192388087836) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 9150418326558640242840) (lf 6862972508620426952734) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564270233) (lf 141300801306636) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663513306) (lf 1098956382188765198) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 95119098552453) (lf 1080976068271767587) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564857) (lf 9150485872852442087464) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 1157533965952270358) (lf 778321) (lf 778321)) (node (lf 3326223) (lf 1125990074983677972) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1006739467) (lf 3211591) (lf 9076743930354720194596) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 6198817661073102192664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1504253957957607438) (lf 9298122885732774887482) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 17114734799) (lf 9002641686692668473352) (lf 17114734799) (lf 17114734799))) (node (node (lf 114908697043081) (lf 3449251) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622757) (lf 7379481341585722294300) (lf 12416622757) (lf 12416622757)) (node (lf 134155184308437) (lf 9298276037806919712880) (lf 134155184308437) (lf 134155184308437)) (node (lf 140204444672215) (lf 6051207673089068548108) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1270064576834289674) (lf 963857187447529502) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 4094074925) (lf 7896044219945569435678) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967399051466) (lf 725162012908371982) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445872513900345131228) (lf 8707601871202370748430) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10846928735012546469922) (lf 1080983764853276707) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1663171) (lf 9371927866530652176424) (lf 1663171) (lf 1663171)) (node (lf 2105561) (lf 891802896977936420) (lf 2105561) (lf 2105561)) (node (lf 3408153) (lf 134153975529492) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597587) (lf 3326245) (lf 9224110709665224228886) (lf 1597587)) (node (lf 2751782921) (lf 6641530507245635469328) (lf 2751782921) (lf 2751782921)) (node (lf 8486430125394151096454) (lf 8855337970971087274030) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892519) (lf 1157562554328760358) (lf 1892519) (lf 1892519))) (node (node (lf 112711552966797) (lf 3359063) (lf 9076743931454231822374) (lf 112711552966797)) (node (lf 1450033) (lf 8043681219631762702360) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 9150548940839411433544) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 7305649318299359805448) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 3506559) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292327) (lf 9371783744745506291740) (lf 12819292327) (lf 12819292327)) (node (lf 135804653068499) (lf 1157533965012746248) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445950812216) (lf 9002758782482003574796) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882882575) (lf 954870335063883822) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341883) (lf 9298275992726942973982) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 1107974028549603342) (lf 14832803997) (lf 14832803997)) (node (lf 2105597) (lf 1107996568537972750) (lf 2105597) (lf 2105597)))) (node (node (node (lf 7305658333200028598407) (lf 3408175) (lf 1098989369820086294) (lf 7305658333200028598407)) (node (lf 828759099802157192) (lf 7379472327789397770256) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 114362699792520) (lf 9372080995515052818484) (lf 114362699792520) (lf 114362699792520)) (node (lf 68726792478797) (lf 134153975898228) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961448981879765196810) (lf 3309923) (lf 9224317901636362715206) (lf 9961448981879765196810)) (node (lf 11879686289) (lf 6420178592157042720796) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 9372081008709192351820) (lf 50033618231379) (lf 50033618231379)) (node (lf 134706483601589) (lf 1062960571861532680) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 13745439023113) (lf 981863889644052496) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639529) (lf 9372026939125384740892) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 725162012774154252) (lf 8120901717) (lf 8120901717)) (node (lf 69827243630651) (lf 9076743917160580661260) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1319069) (lf 1144021519950659638) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 9150404808059149271080) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 129753177489428) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 945838390622994452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370117) (lf 3440961) (lf 7748524313849688014884) (lf 110511187370117)) (node (lf 15906250925) (lf 9371864802941729341456) (lf 15906250925) (lf 15906250925)) (node (lf 130306960629963) (lf 9372026953419035902006) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127590605) (lf 1157560360539963508) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26939175854093) (lf 3178869) (lf 9076897078030818508882) (lf 26939175854093)) (node (lf 133053390700724) (lf 7379454319987958022172) (lf 133053390700724) (lf 133053390700724)) (node (lf 7852466261) (lf 9150566962934502342742) (lf 7852466261) (lf 7852466261)) (node (lf 2023543) (lf 9076437672385918910476) (lf 2023543) (lf 2023543))) (node (node (lf 2080612363) (lf 963856087935901724) (lf 2080612363) (lf 2080612363)) (node (lf 1414197357364871227) (lf 6862999530218191224862) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 6376087635) (lf 1157540562351046668) (lf 6376087635) (lf 6376087635)) (node (lf 1144052310303523002) (lf 6124994650483552600078) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 125905424130181) (lf 1144026468625399884) (lf 125905424130181) (lf 125905424130181)) (node (lf 1548473) (lf 9371864816135868874792) (lf 1548473) (lf 1548473)) (node (lf 1056849) (lf 1157540563022135318) (lf 1056849) (lf 1056849)) (node (lf 3457297) (lf 1062940778772611092) (lf 3457297) (lf 3457297)))) (node (node (node (lf 15944059559947) (lf 3342663) (lf 9076897052742051069988) (lf 15944059559947)) (node (lf 1360113478899384334) (lf 6641584554839210524696) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 114912858300559) (lf 9298140900131284402234) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114652847) (lf 6051171642093026263048) (lf 17114652847) (lf 17114652847))) (node (node (lf 7674638256168252833928) (lf 3187075) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16443154597) (lf 7822230220953321111580) (lf 16443154597) (lf 16443154597)) (node (lf 65426915254295) (lf 88519813898248) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310421687) (lf 7748308127873434304524) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6241361941) (lf 1144001175226703902) (lf 6241361941) (lf 6241361941)) (node (lf 8389107757) (lf 9297996769550045495326) (lf 8389107757) (lf 8389107757)) (node (lf 6241869909) (lf 747686058359308302) (lf 6241869909) (lf 6241869909)) (node (lf 9445872510601273245884) (lf 7305658328797149446158) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 100617059377319) (lf 1117024657037197347) (lf 100617059377319) (lf 100617059377319)) (node (lf 178126521466952) (lf 9372062974519473537064) (lf 178126521466952) (lf 178126521466952)) (node (lf 9445732885817342951584) (lf 945846092506480676) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522841) (lf 1098993765584617492) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 11074117765) (lf 3260711) (lf 8707610882799672016918) (lf 11074117765)) (node (lf 97318121824421) (lf 7822122127965194256400) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436416071) (lf 9372062977818008420398) (lf 5436416071) (lf 5436416071)) (node (lf 8121098313) (lf 1157540566243360838) (lf 8121098313) (lf 8121098313))) (node (node (lf 918828892453732493) (lf 3318163) (lf 9224434977634488516646) (lf 918828892453732493)) (node (lf 7583703087) (lf 8043699234030272217112) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 9298140907827865796680) (lf 7583965201) (lf 7583965201)) (node (lf 1990867) (lf 7305658325498614562824) (lf 1990867) (lf 1990867))) (node (node (lf 1252047979033116695) (lf 119859854393379) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16577388711) (lf 9371846795140289593372) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164759) (lf 1062938031873163272) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410315284664) (lf 7748524300655548481548) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218043535) (lf 918833285130780707) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 7379481348182792060968) (lf 4228243487) (lf 4228243487)) (node (lf 9298154428528259072156) (lf 88520752545812) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3187075) (lf 9076743918260092289038) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926016521) (lf 3522863) (lf 9002956946363166375958) (lf 40134926016521)) (node (lf 1425580) (lf 7822230214356251344912) (lf 1425580) (lf 1425580)) (node (lf 120410416455883) (lf 9150485880549023481910) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930605) (lf 137452510781562) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113809185431687) (lf 3260777) (lf 9224480031222948347974) (lf 113809185431687)) (node (lf 16174686353) (lf 7379409283991684235292) (lf 16174686353) (lf 16174686353)) (node (lf 185823505596499) (lf 8043744303011894837332) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641205973) (lf 8707809033486695284744) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 84628054252200188107210772) (lf 702645107102547992) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639129) (lf 6862945487022662680606) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 747674506507853836) (lf 14564384981) (lf 14564384981)) (node (lf 13946297033705294348346) (lf 9076897039547911536652) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 319523) (lf 981891933633462330) (lf 319523) (lf 319523)) (node (lf 1056831) (lf 8855274917277769089064) (lf 1056831) (lf 1056831)) (node (lf 14967038159) (lf 141303753916436) (lf 14967038159) (lf 14967038159)) (node (lf 3293449) (lf 1125982378402168852) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110512261177481) (lf 3547567) (lf 9224263839749136498724) (lf 110512261177481)) (node (lf 12684992653) (lf 9372026932528314974224) (lf 12684992653) (lf 12684992653)) (node (lf 990906280989769868) (lf 8855337977568157040698) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135039063399366860) (lf 630578715964833800) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 44533509398537) (lf 3342709) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 9371702679952213475356) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 9372026971011221946454) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975031351) (lf 747674506507747340) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6107389981) (lf 1116978477548199964) (lf 6107389981) (lf 6107389981)) (node (lf 1564859) (lf 6863008537417445982238) (lf 1564859) (lf 1564859)) (node (lf 138003542139091) (lf 1157559254048997388) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084797) (lf 8707538820807587446798) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 125906229436549) (lf 981901273039798307) (lf 125906229436549) (lf 125906229436549)) (node (lf 1515697) (lf 9150539916047970631720) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 1107974029086474262) (lf 1827025) (lf 1827025)) (node (lf 3277077) (lf 111063962533908) (lf 3277077) (lf 3277077)))) (node (node (node (lf 42333143965709) (lf 3490125) (lf 7748524314949199642662) (lf 42333143965709)) (node (lf 11879702695) (lf 8043537104443686584344) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 9372026955618059157562) (lf 13893198023) (lf 13893198023)) (node (lf 139654084739246) (lf 8707502788712033533960) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 29139004497941) (lf 3309947) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307581975) (lf 7379517370382741323804) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907527) (lf 137449759055994) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372063017957968363734) (lf 6125057699778824273932) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 103364831715468) (lf 981877083783626787) (lf 103364831715468) (lf 103364831715468)) (node (lf 12685107357) (lf 9150485867354883948574) (lf 12685107357) (lf 12685107357)) (node (lf 6241820749) (lf 1157533965415399438) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634616894) (lf 9002758783581515202574) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 127005875364007) (lf 1144050653250650147) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 8043618180232095678508) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1157562554194542628) (lf 1990885) (lf 1990885)) (node (lf 3277083) (lf 1108015258624950292) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 11208302727) (lf 3424553) (lf 909835986446893078) (lf 11208302727)) (node (lf 101716168335497) (lf 6862900443329807499280) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436416071) (lf 9371864822732938641460) (lf 5436416071) (lf 5436416071)) (node (lf 197920146980936) (lf 1107994370789785670) (lf 197920146980936) (lf 197920146980936))) (node (node (lf 17043571204107) (lf 3473761) (lf 945866985710436422) (lf 17043571204107)) (node (lf 3288670225) (lf 9150539907251877609496) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 9298276015816687157320) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 9002758780282980319240) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118209782145159) (lf 756683904920084496) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655861) (lf 8043708243428550230044) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571222) (lf 1107974028146950152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 9224263826554996965388) (lf 2056315) (lf 2056315))) (node (node (lf 999903581619609742) (lf 1116991671687872547) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819325103) (lf 7379508369780556333096) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 91270269943828) (lf 8523604059) (lf 8523604059)) (node (lf 3260675) (lf 9224434964440348983310) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1188989886728962057) (lf 3359031) (lf 7305658340891777351716) (lf 1188989886728962057)) (node (lf 59926403915789) (lf 8043618164838932889616) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 8043735279319965663286) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314407980) (lf 1098993768604794962) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 113811198828687) (lf 3178861) (lf 1126015369120530514) (lf 113811198828687)) (node (lf 12550840467) (lf 7895918118056491204636) (lf 12550840467) (lf 12550840467)) (node (lf 8043744303020015894674) (lf 8855419056655101018196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461493) (lf 5534662810227242549260) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119307280507017) (lf 981868287690563608) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622837) (lf 9150341752166807830558) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 891801246301208588) (lf 14564368585) (lf 14564368585)) (node (lf 139105067229371) (lf 891790796242714638) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1315079681179164706) (lf 1080973869248479267) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1056825) (lf 7600959370658021179432) (lf 1056825) (lf 1056825)) (node (lf 14966972575) (lf 1157515274254319638) (lf 14966972575) (lf 14966972575)) (node (lf 3326221) (lf 945846087204503572) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7379454313395251101828) (lf 3260741) (lf 1107996570014367780) (lf 7379454313395251101828)) (node (lf 130304007577765) (lf 6862891440528599253016) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472298815628) (lf 8043699252721969889338) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1135037413527748780) (lf 7305541231908302716936) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 82209907429036952849055752) (lf 3277175) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11363716799950966136868) (lf 8043555121041219354652) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 120960776315090) (lf 9372026973210245202010) (lf 120960776315090) (lf 120960776315090)) (node (lf 1684415537855774774) (lf 1062926485121302540) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 6107389963) (lf 878304192522305566) (lf 6107389963) (lf 6107389963)) (node (lf 4094124085) (lf 7379535385880762466334) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855819) (lf 1125988426924900364) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 6125057700878335901710) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1026919682362613892) (lf 981902372551442467) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 2105521) (lf 9371909852132142661672) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 747687700647411745) (lf 1810641) (lf 1810641)) (node (lf 3277079) (lf 1107994367903711252) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9887797112474236461066) (lf 3162451) (lf 9224263840848648126502) (lf 9887797112474236461066)) (node (lf 11879702695) (lf 7822230218754297856024) (lf 11879702695) (lf 11879702695)) (node (lf 13893197967) (lf 9371864833728054919240) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 891787497707831304) (lf 1974385) (lf 1974385))) (node (node (lf 1243022086335823893) (lf 3441021) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 11437512784544570728486) (lf 7527109337371195686940) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 103366625961301253300994070) (lf 88519813005320) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372063017957162926262) (lf 8707601870102859120652) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1302559) (lf 918828887084204067) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 7896161313535881281566) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 141300801323022) (lf 6241755165) (lf 6241755165)) (node (lf 17114783967) (lf 7748524301755060109326) (lf 17114783967) (lf 17114783967))) (node (node (lf 1035927981128999046) (lf 6862873421732043227152) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179226167279687) (lf 8855419034664868462636) (lf 179226167279687) (lf 179226167279687)) (node (lf 1990851) (lf 141300801519654) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 1126035154961088532) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p40975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f431b807501363542366c41b1a1d1b1e36685f70d8d313e2fd82d09877005c0084c39808200425fac3df07b6089c1168bb1802a43aa5aec5eb0bc2117a57dc5e707c20f6c0a491d5150b03c400841918f1a1e4c627819118721e4430b8c50947700c421a49af84a602520c8c191006217ac2f384348f5f0a1410041918bd6179c21a878d0f26313c3c88c510c322ec43c78c530f0647ac02c8057150a28ec0d48497032230ec31a89af00da037c3e887af11961a024d7c78d0f26313c3c78c530c6a26bc6a8807715f506463c68793189e1e4462886191762015c51d8059150a47b48f589af0bd617840c8845e95f7474c57d41918f1a1e4c62784970f22314429a81a90f1e314c03680df0f961f343e787a90f561eb441287e910a2227c09c819115f6023c5fa863706de09120c8c1070f1e1e3462987830bb20f841e6858106e217441e18191033a2d728f9c3ff23e30fcc8f7d0fb10c947b619783311762016454251eb85420a8c5d88057147547a61b58762a3cf23f447d51e387da218c89481c0a3c32034407c89710c11e9e40787a707e9310634b8600935f1e343c88c510f26313c4d7878f0bd6179c30c8617176230e462091e10c061a2432c91e308554786620878d0f26313c3c88c510c2e30e430c8bb1135e0f6c1ea869701ea0b448f0860505e547863c9878f07be0f6c32c81c5045e01148f051e5838a0bca620d1e50f1a1e44628878f18a6179c2f084dd18821a6c720d1e71c811fbe3d887eea3cf132c6da51e58f1a1e4c627879118a2185c61c8619176226bc3c785eb0bce180c32c842b0d16478e3c8878f07be0f6c30086c50c2a071411351e180a200428efc7051b6d47761f891db8be621648ecc8ef114d475e3028658a3ab179c1f083db029200740a651d38bc20f841ea817ca3a317dc87b51cf84162faa880c607110b1a2c880479f80062214461879ea39b182c33a51cb8f261e3c3c686750bf61d228e4c60d0825471e2f585e7002610d28e2c8110f6723bc3d951c3a22607b28a2c81b228a0ffa8e0c515082546fe0158412a37b0b6c0e051bb8f261e3c32b51b9855a07141124ae1a3720d941b08ae0a3732b641b78b0c88270f9420951b7894210b28dac78d0ced46ce1e685d9033d46c62e8916f120e22628d7c37d235b06bc0bc51a7874a07bc8d346838f26129c34151ab8bb2176c1f151a98f261a0a6cecd9d1b360f8a606c437090d2dce42683c296932dcc05380a516912dce5b980a3181946768ce83c28dff0f9420280108df71bec2fd86fea34f0c6c8d2c69105a5468e3d888a491cb1eac47251a191fa209216ec38905b9467e0d78593011e05ea445c8fd111522863d788a10ba121de4518876a33b212c483c909120d465e3f987dd91e21f7216ec35f063e0f0c8cb82dca33723f441c5199845a00b42195197907223f442651958a8a1c6a8c9c1671a6b220c3fac8dd0fe90d661ac830f0d2a0b52699cd351a660f8a8c8c17505ca1ff441dc8e71075463e1bd82ad07c505160d88144833306b40cc518d9b3e36841f1518b8b221dba8c4c1ad0362299a8c3c60f0c01461634a8600a30706c42a3814aa30306b41d08198a25f44bc4094869816645ec434517f8c1a18028bec60b0c012056059881522f723743e1517984d245c28bbc3e7087945d63be860b0e01211e4848846a2e703d47df517186ba08ea205c3e508151dee3c285a90ef545be3c2877aa2db1e1c2c083c302ea21348b5c8fd0ff545a6441916791ba23ca438c87910e145961298090a2c7181c30051618d221802447c909111d21e64848878917f23bc45f515fa22607a28aec8a90be5456e07a8edca2b3182c37e5157902e1f7e46187dea2ab17842ec80f50ac9454e2f585e1003a0044009845ea2a3154c89b4ce58bd60f841ef808b01d531f63c7878d18fa1ca4397873319c92ede3c9879117722ecc30b8bb698fb1e3c3c6915118e21c9c63e51518e5a1c8463751278f1e1e34893514f912e21b28a6d1071021452e3ce87f4a2771e4c3c8913a8f4f1e9c43151498f4e206a8a3c81b080245163d3886e8f371e6c4338400a28706040b380b30fe61f0647887c0a283080c107820b1a4237d400a81dca27f06dc873513d8f3e000a626c7930f22186c30e8c4ca277186c30e8cd4a27303cc008513789e244d62009133896e44c6433912f91e22202896c06922570fd43cbc8590f2e1e563ca8002a2531e9c40751278d2a44961ae8748a24743ec43f512180d243b288ac7930f1e4452877c00321de070288fc06902d6059408287f10fab23bc3ea511d80d205ac0b2511b803a004288cc897110d22b62f984b5115a445e4618884a22b095432c51138be6204c47888a8a223082c0f5510f81f636d2886c5e70bc2139a885c16b0209442645685f2a20f23bc40347bb91de1eea3cec8dd0f39441602180eca207038400d80c4a2031e443c782ef0d8943fe1058deca1fb1e7400150fb91de216287cc7910f1a144c37b50f781ea0b52872d0e510251e8e2f988af0f431e8c3d08002a1eb03c4879c023002143c600190ef900e23bc3ca50ed82d6020a875c01b002143a620090e790ce43963cd87998f32000a871c8a921c323c443350df915617ca86ec6f70632147286dc8f1102543663c9878d050a19da86bc1b703d9435627484b0a1a70f7c1ed81ef044d) (ReplayFast.packedGroup 6 0x41c20f80b5008227cc2f385d91b7e2c7428f47cd8f1a1e4c20f804113e6211455380b51b7e004407880f505761f346568190a21f477c6da4dbf8f221e3430983170d221be2682c1a9221d32b63c687910f2633a42f385d91bb2147c6564cb3878604e442787e991ce1fa220fc017083d0b0e3c7878d0f2633ac3c88ce90bce17841ed83d505853056020878d0f2627cc63f8011002e2114553878f19d61e4467485e70bc20f6c1ea8c15058531fe2ec83e1079a03c40ce4c15a202107e1ef83db002608bc20f4beb965e160407b91e923da04da3d5c84f078502d602087930f1a27cc3d58a850f1a1e4c4228aa7016a01044f987ab00221e3c675879119d217841f083d50f9a30b434e8beb1b6a03dc9024beb908a02d43c68793154e01044f987ab00221f343c8878f0bce178436380f509bd1f363c9878d0bb20f841e682bb032206740848b8c8f570f7c1ed80170026089420fd1c719550b0e27382f3198a31fc61640b5816a1e4c3c6860d0cea11dc6e54247858607820fac7930f1a183433b41f1890a19ea05ac78d0f221e4c6748845154e0cc429a81a923fe00c409c87e90f5622743f387a9104a17641e683e1016a06845c68d691b8e370c1ef83db03e2089c8e78dbe83e31e343c8879319d221145538535035201b43c78ceb0f0606e41298c0506de0904123829b041a02dc52b8beb0136015c0448c9d165e107c2c081890ba102d6145878d0f26305405a809d0f1a1e443c98ce9108a2a9c1988535035201b401880e10272295c3f482950f561f3406c40b5816a094c11b40b59a0a370c3c9878d07be0f6c1128dbf04122faa020c78d0f2607c405a878d0f221e4c67485eb07c20f7c076804300822f2a0f8c78d0f26295c65981f1008a327424a801f00620f7c1ed822703721e343c98845154e06a4036878f19d6094c602836f0536090406f882511fa1f2a0f8ccb30f260f7c1ed822d03e207d48da52098bce17ac21651fd8f1a19d2659c78d0f26295c0058005108a2a9c0d4806d17d600cc14f92091956482c3d587cd01be0364247809d19661bfc8fe520b80661e343c8879319d20cc429a81a90bd6179c3f48139020e10cc00580050f261e342ec83e1079a1bfc0138cb319fa06840528b8ca4132114002802100ca481e2f585e7085548160bc8b2ea40706a409d80df24031fa447387cca3ff17ac2f383df07b608b42198caaa3fb1e343c985eb07be0f840768a570bce12542168c9c908b47548fe80f123fd1ec63d88844a3ff47fc3c9878d13e6004241fc909107d47fe2f383e107b6004c0a651fd87c20f6c2f381488fdb228c3f651e986e205d2871c69d23d12f2e3c9878d1796185c8714bcb8f261e345e58c9ca3d7200c44c519b8ba246463f488e711391eb63d687ce90072424401510f827647b40ba48db91e2236a71ec6070d891b3621286cc994b386471e84f11c9102de3c9878f0f1a329405b8ceaa1c718745f54df38c0e077a5e5c6191795374e3c7878d0f2233b43c98ceb0bd6179c6d8c435195f185c6514cad8daa335a05bc639180d02d605a80b70cf532963c9878d194932ae3c987910f1a33a45f5861d1939329631a863b180931fe34e910e983f0fd48f081be97fb137c58ec0f5002126be3c691d3163a37cc3c98cab0f1e32bc1ea83df135e099c5fe8637179f35440b58db0949f1ec43e949cf8d16180204dc7910f1a32b43c98cab183e26bc04d83df0f1a1e44656879319560f6c11789cf1be60f541ef89af04ce004c2f083e100ae05e4049409b935e37cc3c68791195a1e3c657879319560f7c1ed8bfd0c2e186463f8bcf045e015c0288a4f01362c7404a91d2935f1e343c88cad0f2632ac4d78c1f8c322f3a54cd0e30be526be3c68791195a1e4c65589af139f185c63f42df8f5220e416f49af8f1a273c02b89af149d273e8cd80171be61e344e78791195a1e3c6578793195617ac2f385e107c20f7c1ed91910d321a7434d8c1f194a07145fe86371a3205342708db1153203d409780950022374c01180eca323466c00b806d03721e443c68cad0f1e32bc2f383e107b647e458e80990b020dc40e28c1f0656464407b91eaa323069c8c851f987c217841ea8178935f032c8cd8017135d466e0dc87910f1a32b43c78caf0f2632ac2f585e70bc20f841ef83db07aa185c30c8c7f179e47ec52791fd035647e40e28c1f06d605f458e919b086608b430a90d8a3370cac0188059153214d407b813b05ca466c3f351998bd6179c1ef83db008a46628fcc78d0f2232b43c98cab0c2e31fc30c8bcf23f6293c6f9878f195e17841f083d517fa18dc6a8807523f147f63c68791195a1e4c655861718fe18645e791fb149e37cc3c78caf0bc20f841ea869d183e07140e58bfd013647e28fdc5eb07c20f7c02b80eea3f305f458e51f7914e17ca6f9d1f523ee0b5c3c787930cba08f43c689cd0f2232b46578cab0bd6179c2f08df30d3632948fc91bb0bea17dc26e87050c2e31fc21590f923c637d28fcc78f0f26095432e4df3a3ee1e3c3c9865d0f1a27343c88cad195637cc0e98656a3ef1e3c3c9865d0f1a27343c88cad195e32ac60f91f50d3a09546f9c78f0f26197411e8df30c2e18641f891e1037947d63c9878f0c06195a8f6c7fb11fa1f9a463c7ad118d47ae0a68a9898a71a641794c5187b60f54179409b82d2)) (q (ReplayFast.packedGroup 6 0x2e44202c40516692e466968d01019a35925c6c8010f1e1e343c88ced1b7e443a5aec0f90af63412202c0f908092cce400878f0f1a179c2f084d508092cae400878f0f1a1e4467685e70bc20f6c1ea82f309ce30bc34f8cca82971e3c3c6879119da01040a58cae880b139c665414b829610145959208961f343c0668d42829717ac2f38b2b029600ac219414b8f1e1e3465a8b2b161e29641f085e70bb20f6c1e6814b03422aa45c880a519fa00cc8cc8bf0965701043c6878f0f2233b402282c2962f232c3e8c8a30fa12c3e1f085eb07be4412571c2a3092e036a0c7c1a1031e2e42564cafb155120963c6878f155227e41f085e70bc20f540bc8b3501f22094665480187c217841ea81791ba61e3c3c6879119da2b24020802110012b263c6878f0f2233b402085eb0bce36c43c6878f166a1e4467689f9008217ac2f385e100622b2419885350c2e18646518bf10856014402b804d14b201b41518497240603e45fe8cca95af004c0084ac98f1e1e343c88ced00822aa4553805905852a9e3c6878f0f2233b4657804093e708f404c484d8f1e1e343c88ced0082471c65748398f1e1e343c88ced008220062f585e7085632ba3e6c17916690b0e30c8bf0816f16048f480b70ec505ee28a8122816f240c04dc8a31001013634c83e50f221e3c2f083e107be0f6c1ea817b1592440434580430bea185436286c3044e0b5c15c84c70322026c11e82c30462099c21f8629016e01043c8878f0f1a1e0c5f78ad717e22e740d3858106e20a5c026876323ce213205bc0410f221e3430c861b1666305c4f9816b03ca368204dc5eb0bc2211404d80b70f99026e2f083d507c205ec02087910f1a2f3c41c40438bc20f541f0817b00821e4c3c8878f0f1a2a9c571865d013602dc5e78d511666010c50d86190c2e2b5c8fd8b1695c717ac2f08aa7108a117a553caa70c012b263458ae287d70fac5958b0f02ba2b22597c47722ed0fae1f58b7102a631c2571c3e5047245fc553c3df07aa295e303860304cd27ce1ef83db07aa0f3469981b523c526be1f28479087923ee3c7878d0e9521163c9878f0c06196241ccb330c322b5a3fdc0410f221e3463d861917790fae0ab815117150b0e1ef83d523ea099a027c60d0ce9010e03b807915c501063c9878d0bc20f841ea8041008605f4597404d864a0e441e140438086041c3c9878d0bb20f841e6819d171a01340a98cde809b1e343c989f3009a0b0c0278010809b1e343c983cd0bb2010c08383e1033a2e340a8804d18ed0b0e3c68793079a1764021810707c206745c6815118ee060c3c787910bce0f6c1f587fb02922a9c08482c303220ae436347fb8f1a1e4c1e685d9020e0f840ce8b8d0bce17841ed8149154e042c66b84b90f530d742b243eb8086041c3c9878d0bce17841f083db002a0524553810b19ae0fac662841f8972137a1f5c78d0f221e4c67483e107b6010c08385e702922a9c19885eb07be01040778a570f1e33ac1b881a70f06211420f87a91a5a340442680d30785013608387930f1a179c1f083db058a06440a4804c809f1e343c983cd0bb2010c08383e1033a2e3402181810082013c694816b1ac9013e00d8027004a47fa026c109154d010e3c7878d0f2633ac1b885810f2233a43c183db07aa01343d488fb0086013c31490e30ec6314c616404f809e01045ae404f808601043c9878d07be0f5404d804f04ce301405b807b1aa1013e021804d0f5223ec3c7878d0f2633ac2c0879119d21e0c1ed83d50c5247d487182f31859010e3c9878d0f1e33ac3c88ce906e201343d488fb0b021e0c02186290ec61a6c66286992219010e02085eb0bc2117c1f5804f002a01343d485e70bc2026c3fd88390086137c079816b1b3120e602687a9009e1fec00a878d0f2601044f985e70bc234c400e8825a272137a021c7930f1a27cc03b8a57008600423fdc09b002a23ec3c7878d0f2633ac1b885810f2233a43c18cc50d361d8c41287fb0b02069c22391e8904b1e4c3c689f301f226ba1f5c04d0f5223ec3c7878d0f2633ac1b8858100821e4467487830bd6178464e8825198a1a6c3b1862908be0fac04d4825809e00543c6879313e620e46558825185a03dc4d7cafb154d209602781b9009a1ea4412878d0f26071410d8c05135e44043c9878d13e6179c2f084e101ea2fd24d7c78f0f1a1e4c6758371008217ac1f083df01d6295c03a829b048120e602785eb07be0f84020878d0f261e3c6758581034e01343d487fb23d21e446748371107206e45f58c2d135e295c075878d0f26013c00d801513e600440788d98935f1e4c3c680cb00ea26bc6024beb8d3a0cac17249af802a071402f91d500c9013e3c9878d009a1ea4422804f198921163c687930bd60f7c1f0804101de295c47d87fb0f1e33ac1b88581034e1e4467487830bc21a6c3b18629083e47a403b87cd88be26ba20fc7930f1a179c1f083db01f20534553404f8bce178488084e6809b1e343c981a700821e4467485eb0bce0f841ef87e7009a2a9c29a8331027200c40778a57006a10d464e404d8f1a1e4c3c88ce90bce0f841ed814d009a1e343c989f315f50136027804d179501063c7878d0f2633ac3c88ce900da211455381a90a6a0cc43e68c2d008247e45f540b58352160407b91e880831e4c3c68845154e30545c6810b19ae) (q (ReplayFast.packedGroup 6 0x154c7144be78f221e340208ce30c322f9a5dec5e10bb2159a0c8cbbd173a1e3c0c88bbd0e4a312a634c7930f1e010466e872518d50b0e1618bd98f1a17ec3c7912485870b0c3058bd898cf08c432c4c57909218945f84bfb8c4a17ca5fad14721ad2fbe3c7878d1926322c3918c9097d31e3c3c68bef173a31a43918c6697b30f6c1e68bd901e20c6c63f8bfb0bf617d43c987910f1e1e34145867b0476118423f82bf0d8a2dfc7098e3b22a238a25ecc28b17f617642f3851b0f261e3433d920708c211fc70985d90bc2159471d8bd917d638ca5ecc5fd17ea1e445f48e0317b6154c667861917b130168a88e0297f717f42fd80f517f63014262485990b223bc3f84c17a1b6216a606cdbb223a3582602c7930f1a17842ec828b0cf611fc2b34bfb81ea13a43c9878d051630b433d846108fe384c2fe85e10bb2159c5fa8e3b1bfe2fa60db840110ce23c44548bcb17d21cb42f94be9979606dc2f9878f0e422fa45f242c38c1635dc63b82c31b22360c2788d73036e36543c987910f1a17842ec85650aa6334c6668ccf0da630325f7c78f0f1a2fec63242c398ee35cc0db8d770bf617d43c8878f07c20f6c1e68bef2366305c17a831b0572301420d86c503d60b0c40d88491176188a60bc5fb01ea06dc1f085e7182a29641684bef81ea36446b985fb0f220f6c1e682d505a6315c18d8c17185a301420d8bef18f71b445e34c779b2235dc6b985e70bb213a428d852301ea06dc2fd8791185a301420d84d305ea0b4460b8bcb0da62f1a62bc0f5036e17ec11d82d504d20bd462b81ec98e711848bb4be18f261e4464a8cdb0c3a2f825ccc7930f222e620e1c20b038531c610581bc986b186462c4c33982630d47104c139866304a62bc819112e21b4629c41b07fd31363c9879119aa1b4c6224c47899a1c1465d4b7f8bce178427083e107b605242ec851b1c4239146db8dd91c9e13342798b7f187a042454d4bdda2762f7261bcc33186b385c27a8dc6986713c427e8dce97b71e4c5ed4c2f97961e4c3c88bcf0e4a2edc639861d18ad2f3e3c987910f1e2f3a609ce4509e637625edcbdb227632325e5c7910f1a01045e58bef0c363282607ce1d220237a25efc6190c3630425cccc131732187460747298f221e340208cd90c322f7a02cc7290e5e01625d6c7930f222eb46268c350c3230da5d7cdf5002a34825d6c7930f222eb45d78617174d30b63069206982f183c2fe83df07b6089c11681cb029530566bb8d910f261e442f385d91ad2148c17d84fd188e3114606c6190c2e134a603d11303d530162fe820b041e35b467e8bd1802a052a023c5fd00220f842f383db0242011c0a64bab975618646234bbf97a22f4c30b8bbe97df1e443c68bcb17dd2ff630b8bdc97f733443928cd297e322c42f94beb8bfa17ec27484f1098a38a25f4c5fd21fe083c5d88d12979f339c5f4861d19352ef63c7819118621c8c6194b9d8e621cac02c4b8d836e457a59ac0a5014e2d32521cca9194e18dc5fd47c39692290a3cec1810166000c3ce87c2966717842f384e707b60f5417987911b5238cc6f68e3105b613543828c2280cb019400280629657069c07c832d02751af601a829b00ea480a355c6ab0d7a180258ec2af01d510c625582b701d910be21785e508612bee1c2876c959312646064aa9894216142f74aa7852e1a02542c78f067e1ad438c417d835e05f252cc12b024a007419e814c93f31a4407a84c4909b0dc43b0483980460302412c5d123d6064a400c1ab00ee15fc0ba47d3834e0db403a81748f9f000c8a581608f9b0cc429a85d1232204da3c1c53d0291052e00e8a8480b30f541ed85e10bce0f843c6878f13f220046e9814b1552139c3e68059199605f459a80fd185e0bcc00a8afa8297052c02cc0591ba6006c400878f0f1a27e43c18db500220054595414b90021e3c3c683e10bce17841ea84e70f9a05f40a547cd909a01643c7878d13f20f842f083d50fa6006c00887cf0f991f4e3c7878d1002179c2f084e71996213402c89f907c217ac1ed814d155247e459a87cf01f200446808027085a369420e8ca28f9f20043c7878d13f2179c2f084e719961e0c07c8ac88f071e3c3c688010bce17842738ccb1b6a132407a8dac89a745140f54405850608ea0a5cccb01f22cd202ccaa7029620043c7878d0f2233b402085e70bc20f7c1ed83d505e630bc30c8bf1045e089c02c8b8d09ce2aa407d8cca858736343828d90831f181488a414b8f1e1e343c88ced00820f842f583df029629640768caf0f1e1e343c88ced0082015c161414b907220043c7878d0f2233b402083e10bce17841ea8405002a052c0be8b3509ce2ccc6658db51aae03f430c8075185e2fc40e28c06829700c40208497054606ac3c7878d0f2233b403680df0fa61f3c42b88c9114a1fac65780311072052c400878f0f1a1e4467680410f060f842f385e10bb20f342738ccb0a5e2c745998d8d0c32134c5f885d100b22aa44128331031e04e2599c78f0f1a1e4467688010bce17842738ccb16662c725c8c6970c2243e258ecdb5221e13243088b9d1b5910160a588010f1e1e344fc85e70bc22e4400b84051b6a139c66584c9163a36b25cec68f21f110163c7878d07c20f6c2f3814d155220042f091f908092e463c6878f07c20f6c2f3814d155220042f083d502fa) (ReplayFast.packedGroup 6 0x233c0f486a721fe2214718448d8586027402386710322449c6168bcb12f216a4305860d100e041c1f091b301ea06dc13484ad0bfa17ec3c885e10bb2295426284c10dae1b442b384c7175a07b421c881b1092235c525823919ca27bc1fc848d0a52118c27f887b1192224a525c19101ea0b0c04e85fd0bf617d43c987910f1e0f842f583df04620ae432c86c522a603b44f783f91c4a387470c87530d4527be5bb80a5149525e63c98bbf12f2187430c8c8092f31e4c3c88cb10c36320a403cbcb0bce17641ed83cd0a460c6c59f8a54808f18344bc8047100e182c7054807900e0bd40c880f5058606dc0238237013a17f43c9878d07b60f34305867b1c420c6c23089ef240e13a408c811f080200444368a2d112e019440c8d21041e07aa403c0470bf6064407a82d105ae449c0db8237047a1e4c3c6860b0cf63884729846113de13a4200920710ca219c5d688ef11e2079440388a9161f06ec2f98df50c4a063c72449ef9c4211840c891271ca603d416181b7013a17f42fd85f50bb2131456491bb083639241fe86251531011e0238979985a2c3a023c60d0f261e3433d8461047608dc0c882c3013a17f42fd85f50f221e3c2ec8bd901ea011c6fd8e0f12f20bd415c8c2d0d8a381c38289ef09d2131456491bb1c0a1d4c20d8c9e93df100436e886b11bf230c46f497988c208f44bc84e9185a2f724bcc5fb032203d416882d717b2383c6fd87930f221004432886711de23c440388a9185a2f2c5d686d317d2381431285f313de25e430d89c097d3063c6f281c1836a070247ac8c311e9011e1f082c3013a08ec8d9819101ea08dc2fe85fb0bea1e443c785e70bc2011c27484c117d20ae436284e697d3481c5e58b3f8dae2eb2023c2c3036e064407a809d0bb21b3c2fe85fb0bea1e443c785e717d2148c616804705ea046415c811f0d8a004451680630d9a30443828e1d1a3a083c2694a2d87c217ac1ef808501d5011e5e5819101ea0b0c04e879107c217ac1ef8bad03ca1b4c59f80a3145a03b400e804697d330b452a4be187c246ca0c8c60d03212f7e2a98b828323183c0c84bdb814e02b45114b0f8f222c3a5dfc7930f222efa5e9c791186a2eda5d5ce2517d2394a5cdc1e90c4a444a5ccc5fd07be0f6c113822d002a446a5cbc79117b506463058190961f2e645ef8b9b0c2e2e5a0c8c19117b2394c70581b71c42179c2ec851b0f221e3c5d58c13185a2c3c5e58beb04d22f4c17a90d7103621244588be1185e17cc02c8721176e186463c4be197b2394c72285f50f2217842ec82310aca45042a98bdb97b62f825f5cbd91ca63914161809d0bfa1e4c3c8878d07c217ac2f085d9046e19ec2438565236610ec2a98ce517c22f6c30c861b18212f6e5f1861717892eae0c885e70bb2146c5d58bdb185a2c3c52a4bdb97b217f42f085d917b619c4719856508792f6e6ec82c3013a17641f083cd034206045a54bab97b2394c72285e70bb2146c161809d0bfa1e4c3c683e10bd6178413482370cf6121c2b291b30876154c6728b830146294a587c5fd07be0f6c1138bd1045929563c88bdb19211ca62f385e109c21e441ef83db07aa0f347018e07188e46320c8cbd90bea1ca4442818f0bce176428d82c3013a17f42fd878f07c217ac2f083df17fa19c40c880f1185a2f4c5f9823905a6094c0e880eb02961594366917717562fac6528e251c3a2c3c625875314a92fce2fa83df07b608c415c81e103b600541164bd381e20b0c04e85fb07c2179c16891b314b106465fe867117b21ca42f385d90a360f6c1e6831b186e063c2fd8bd304720b3c0e2819097a71e4c3c785e10bb208c42b2917717a62fcc6228c49188618dc6258e4c97a717642f085650f1a307c5e98c4b19a52ff6394818f058602742fe87930f1a17ac2f085d9046e45c433d8253090e159422f843a97df0bec8a88dce978737ec17d8dc68e53179c2ec851b0bf617d43c8878f0bc20f7c1ed8bfd0ce2089c5e1823906ba15948bb8729058a0ae461686c517de2fac6fd8e251bd23874625820b0e0a2f8a5f7cbdb175717642f0856517de38ea394c3e1058602748d985d907be0f6c11385e70a361ca4078812523aa04aa394cc370f221ca46268bab17a717642f085650f22307c3698c4b199d2f0e1ef83db17fa089c33885e70bb2146c3c8878f0462472c6168bc318f62f4c6fd8e251bd22f2c10586d1176e32363928bec97a70f7c1ed82270f220fe42788e471c0637c4617820b0c2e2f4a63dc3df07b6089c5ed4bc387be0f6c1138791178632342788dfb18f637a2646c3df07b6089c3c88e031be231ee5e5820b18f52f0e3c98791178632325f4c4f11c8d06462fd82d522aa03c48bb8be9032238ea5f4cc1f18962fa436b8be6983f383c17d8ddc97fb08dc11d9171191e0ae42fd878f0bea1e4436283db07c20b0c04e91b30bb217842b285e70a3617f43c9878d0bd60f7c113867b185a121c21d843f19ca325420d8dfb1c2e369470e8de9036e133410582db183d2f6e3c88bdb22762ff264ac79118222f2c38286d117de3942608cb771822028c5254c8f8bce176428d920707be0f6c1138bdd975a323c3c88bcb0da61b5c5ee4c8f8f222f2c36986d7191d0b0e30782c2992702141334c9197b62f0e64786191785322e0e085f323b2201a63bc1b5183d0b0e30682c29897)))) (q (q (ReplayFast.packedGroup 6 0x202240ac1b709a5204e1a4823d0471201e0b3886711e21fca3e3c283004a03223cfc06b0f3d1f1612d82388e53023400846cd85060094100452987ce180227fc1c9046d07b630d8bb6839f0bd4168419185e60b4a0bcd0e707f9010e3c680470f2619d433b828b04d2118486c879103221a5c02186f90dee0bd418c84e902f235cc6fd8dc3080201ac0c08868839b21243e34179836e2fd46bb8dc700d6060440a81ec80b3225c3e24043839e011c2f5878d0f2619d42ec86770516121c1f3826908c243640218e0b1c4206dc20d83fd10da225c40c81e90416083c5d7814b1a41010e02385eb0f1a1e4c33a85d90cee0a2c24383e703221a5c30080f5224e09a423090d90bce14a40218dfb1c1e10ac20d83fd10ce23c44548179047a08c416982d7039a074c6178bd31bca01641f0c1b5191505e63c9878f0cba381431285f312fa26e431c89be808717ac3c680470f2619d42ec86770516121c1f381910d2e18042f385e1008613fc023878d0f2619dc14585eb0cea176424383e721b209a40c886970c0214a421d854b01ea449c16983e102f238921f0c1b7008e1e343c9867704d2064434b80f505a20bd40f68819112e21b433a81d788c2106c1fe4043808e1e343c98677051606dc2f586750bb2121c1f390d904d2064434b8601039e14a421d854b01ea449c23085e7098213a421586cd05ae07340218e2502f208e411e81d31bd2082c6458059176d05e60db82690f261e3c1a482310cba386431285f3115222ac47888dd102623cc0f4873704161d4c6074043836e09a43c9878f07c217841ea8bf508020bd4433886d05aa23c444b834904621fcc45488190cba07a40eb860902f2010c04b80630131010e1a481b7008e1e443c78c0d00861b4c2f9841b0e42327a0ebc1b707c217ac2f083df07aa075c0a5817901da024460685f3041e189468c46cd808e1e343c98677036e19d4893826908c21e3c16982d104620bd432e81ed17ea206c7128c571c3114a607a86970bd6176424383e708c210fc56484c5098613a426385291bf60fb6200841b10ca43ec1f64529898e06dc29482d105ea07b440c889710c20fd2294c5e70bc213fe36084e6839f011c2f5878d0f2619d42ec86770516121c1f381910d2e180407a826908c243641ed83cd0636073c168443d89fa10020e7c1cf240e0734403843c839b0f7c1ed81cd044d073e1ed83cd063635cc0db8c148323011c3c8878d0bce17640c8869121ba1be20c8c04721b21e343c9867508c219dc13483e1051646cc89386cd0a5217ac2ec848707ce17842b283df07b606440e78e451c16394c2a984ff0062052c9038015175e089c1058b9689ff382c2f585e707be0f6c11684331a42083c5cb41cf84d214a42f385d90a3622140e787291bf5073e17a85d90bc21594134804707be0f6c0db81ed1032206c44b884910da221c45884ff175625e4300889321a608b40e7814a92f30b1c63e85f291271e443c792070be62f2c390872d0da23382442c5eb0bce0f7c1ed812b003a08b42198bdc8a53179c2ec851b0bc2159461985291c8a394c6ec879d83022f7a366cd771b0636548a88d908a5330cc1ed83cd0636179c2ec851d0d9a14a4394cc051c1d1b366e38bc303022d62294cbf517de307a0c8c0f11866011c86c83db079a0c6c3c687930cea118433b82690516179c2ec851d07c246cc1ef81910406089c8808b7f0e5206dc89381e91032225c436888709ff100470b8e25091b154c25b419181e230cc2f385d90a3a481c52a4047832203d402385fd0bf617d42f385e10bb20f7c1ed860f0c1618345cc82270a46221427384c0887b382c6ec81b7058701ac3ce406387c217ac1ef80ed002603aa023c60f0586027402380630c16382c30686710bfa1e443c783e117b230b47078bcb100e25e46ff8439236612345d684ff047230bc67285290c36185c21e4529985e2f2c3c8878f0d9913fe5ec8e0f185a064407a860b1c1618346fd85fd0bf617d43c987910f1e08c415c86590d8a38148a98e070ea6342c3828421193d12361f082c3013a17f40c880470ce2018c3068c2d12f237fc8d984390c16382c40380f50bf617d43c9878f05ea0b54118865922a614a2031c191224e0b0c04e80470c16018c72981b70ce209a42fe85fb0f221e3c1f080f5185a2f2c4bc8e33087246cc246823d0462339416a82d3185e0bd416b81ed1036204c42488f11162202427f86cd93de2f4c30c8725179113fe30d8b0e891b449c72981b70bea1e4c3c7865922822e6c724443d991a2ee2031c19101ea0b0c0db809d008e183430582690bfa17ec6168807091a13a421e823905aa0b4c17a811f023207b40088819102628b444b88f100c621b440485fd0022074411e81b70c1a1b341ff8c711bd110f624684e90586027402386710322449c61689790c16183440383e1236603d40db82690bfa17ec2fa87930f221e3c118865909fe10e421e915309721b0c29482f503da206440d8897109221b445888e311263874453c7050db9224e1ff84211a322fec69245298f2217ac161809d07c20f7c0768bcb0c1a2eb436986cd13dd13fe89381b709fe0bd40f6881b109222c471d8bfb1c5913fe0c880f50bfa17ec2f091270bb2159c26184c717960b445d682d70da6449c0db85f51c7638b431285f31152229c47888ef1026) (q (ReplayFast.packedGroup 6 0x1c7c5de818f07be0f6c3e291d318fe31645dd8c5b910e089a5ddc7930f221e3c62d8b9d0e4631d463c86191775316e3c78c6918b618645f287251769316e3c8878f19c21c946364c598f1a0faa4e0cc5b1b9e07d43c987910f1e1e3471987051382327c65087250e4231642f98231101e319c32e4c5b9b9e38c402183e50c061c7c6e781f5008e1e3c3c685e10bb2211430082310d12158462e8b9d18b531763c7878d18aa32643928c9698b731743918c5a9b9f370c0214d4f9a9e1a02602cc0522ed1b6638286d89b8f179c2f0800709ce13026e1c0470f261e3423b86749b7f080c6ddc23d0379319e21f83f091f707d43c9878f0f1a1d1c47d85f718cd36de47a87389b6b01ac3d04c9d993a0fca6d8c4c9096136b601084109b53096c11b4da581ea13126d0c019002136668ed83f29b2b18143004d91804200426c6d1e710a5360e64e86229aef06dc86f4d739c82132426a8dac8103019c0404d6d837a35a64048d65a1b607aa6b0c25b08ad355e87281ea9aa30ff43dc886e9a9f231c4864d4b843634c26a1c453087134c600f81fc9a53106c6944d2da3de0ff2694c3fd1a4b30d44324d218836477268ec3390e3534662c185669a2708ec21c80bf1a15343e01682009a170eac0cf4d018a7e14dc2054b9984d22e62030c12d00c133f629e814c99db479c5b94ceb89ea12ca674c2fb03d5339e2748ce5898e1302671c2f521ad337e2df819e99b306740644cd786f60a941f14cd58c1a103a669c74f0e92161c6414cd19a9e352c1f14ccf8e0a188a666c4c90d51332e25191a8998b178c2f681af036611540494cbb89923f425eec69505d62f7240bc8df102d32d617a81ea983f13d460f4cb189e20ffa657c49d081d32b68ce877899570bbc1684ca9963a3f22178c2f11be5329e2a584b4994b13a42594ca38966327620a84e90821326e01680271ebd325616d8ed69923131c261455b8d26130c26085030ab5323e87881bc991b1d3c3a383790edd322e009806099070dfc3b74c7d86721c6263dc0f505a531c61f88c57a3c206f2626c41b07e113ae20c84eb07fd312627483fe975b0bec86b86df04d22eb2623c20f03d51b0636086088ab7155c2ad85ee988b441c6094c378d26131261ad0fb07e130ce3cb83f0985b13342594c1f85f6045a3dfc7bf10c530561988854982708240de4c1185f6435a607c8050785303643d889a95332a641ff4c058a9612da5fec20917192fee553877897e7080c0ff4bef8e0a1a9a5f5c8fd0be52fa61ff8bdfa26212ca5eec35305a52f6617882191be52f4e25280ec97871cec3004bbf8b2a0e140be4bb9842e07f25dbc41d07fd2ebe27884f520052eb63b8867c9757132c7e14b9b842606f25ccc2f504012e5e10181bc96ff13a4230841296bb44644064b59851a07f259fc3830edd2cae33f8678963b132c4784081819a43f43de8080961f0b5c11e81e095f7236c36e4ae3918e1a02564c4c909652a9e450890e91fb446425948f1896623be89183f491cf1a1c8b148dd80420172469c69501e20b52467c681118e226a464c6df096e1dc42a5874e8d7b125435e47cd83521f3205bc1a7016d230e19a91a69183069c8b648bd8a622d7245ac5311655228e3c58aa6909b1e1c42648978f12438a43ec1a723d1215e19d918e82eb069c0ba47778f0a1dda3bcc7850ef11dce3c287728eeb1e143ba40d983560362387c7890e1d1d763c3875c837b06d40de41bf836a06fa0ddc1b50375037e0d580de81b706ac06d413b835204ea09bc1a9026d04e60d481388ebf1e1c3af47638f0e1d8a3adc7870eb51d863c387608d031e2c340483790ae20da415c85710552126451887c900b228c40240039092000a3f1c8490fc51f6e42487da8f7f21243df47b990921ee23fcc8970ff11f8644b87e08fb3225c3ec47b7912e1eda313c8c90c4d21ee464887a90eb232443a4833919220ca413c8c9104d224647388909083239c420487391fa21ca459c8c311a51fde46187f68faf230c3eb48af91ba23023dec8dd0f79229647888b48f6b23c43da489f91de233a44ec8ef1165189e45e86268be722bc2f945d1914a174244dc89f0ba1226644e85d090a7226c2e84851913217421e1c85307851e9642883c280071e940014a558f26011c8fe40dd835603720f5c1b703d5079e0db81e683d306dc0f44193834a064a525c5b1159128b63c8919493f31e3c57d49ef83662c724dfc3e913f11e0e0d88782937306ac571497d836a46f24bcc02b2381242629f91b691e70cec8dc48b1802e4592455c78f231503be0d980ee81d306cc07440ed836603b2075c1b301d505de0d7817688730f9c21c41a1835a06820cec1ad033913061f484c0897f0fa425f441187ca1042206c3e50819103e1f2840e89870fa426144c587d213120a6c1b10299051e0d88146829306c40a4443b87ce10ea3b7c78f0edd1c763c8871c8e371e4438d47198f221c6238bc7910e2d1c563c88714833706b40cd419f835a067a3c0c78d0f011db63c7876c8ed71e3c3b547698f1e1da23b3c78f0ecd10c60d9843083eb07d402148a98b1246ba449c381233d221e30790d8909f0f0c427881f91ce207a442c7510e9921561e185d123462152425c84b078521b61e1885710a921a63068485004e104a433c0e1012921860db9110905b2424416481ba1c2) (ReplayFast.packedGroup 6 0x32861c091ac993f03bc64cc2a9046d325e19c871c98fb1bb463e4c5d8c6e3172643c53b0e3531fe29b84b90a3d31e61bd837518f6147a63ac0f30a2e1a3c2604c7386861c72634d1a10489319e195869d0e1d317614e868098b716e41d486f30f012b6e11d823706ea0abc1334a2f95b601dc03d8a2e95b72b6c03c8a1298b30adc07747fb841e188c3fd81ea8a8f14e42a3812698af1a2c17682ce98a315240a44ba1974219943004ba18c8e46a2565d1ed026d29be2a4871c8d5b29bc5d080f9159504a63568600824b049400581289897157c21d4c418d1a45f2617c2851b5130ae11b839f047130a62c2858b0985309e04c8093055e03b2612c45108712dfe3e087dd01662dfc08b40418082335a2adc0410ab52aa60208aa890af010442b45ef808217ba1f1c04107c5301e127823698071e5c1f94c018a9631ca5ffc43f0087118421c40418082010a5d1c349047518f631f863d047a2e8a579c5eb17112a066128a8101f22bca5f3c15316192e3603387a09687203c46a4b41802e0262596c6a9096a2ab688c88d494f32d7425a4a4387e6221e8f081be8083370c020479388c20ff23c7c21b03fd1e3611e82368e5316b41cd8854879b0f341fa45e1920e1de22eccb1b16f6054462f44878596180222dcaad1686055c5a043d581c201721e6c1b523b507c60db8c0680c7083c0f44051836e13f417d84d2808f43c46094041910e011c1458040808f010c02087930f1a07c2020c04307ca37fc02880471882018c24380f1008600ac2f091270bb2158471d83e5008238b43c783cd033e312c1ea91f90bd61d4c22d8e308bd731bc0a88b28890f449c71d80411c5a18941a48c4b08b638c43a9873722ce35da22dc04307ca014402389ce87ab010471687930f1e17ac2f08b85171218d431b8b7b16861ca422d40638bc2449c2ec85611c76010c1f28d7f008238b402880470f1e0f340d08dcb189606045c48753139e38c2028c8871b9e37fc3c680470f261e3c2fb80630e9238ec0208e2d0c4a19dc13485e10bb20f542b08b8d040601421eacdcf1bfe1e340238793036e19dc3c785f700c61d2471d80411c5a189413491d105ea470a031d1271b9e1e4c3c680470cee018c1458d7e80c7373c2f585e10082115471687930f1a011c33b809d090e111c6a383d50f261e3402386770462018c5f344878bd61e3402387930cea373c2ec809d090e178402084550cee08c45ff8dcf1c760104716878d008e1e4c33a85f90bee17842ec85671486312c53c8b2d09892ffe6e788871bfe06dc3c9878d008e19dc11885eb0cea176404e84870bc2010422a8e3b1c5a09a423085f7000e159c52182c31896372c5f2c51509890f562f083d504622f925f3d1f90131290e3c9878f14852f968d6809697c70c5409048678026219a5f0c4c907e52f3e40783f297970fd421f8098977b12d443f911721f6442431983f49777186c0de4ba598ae0fca5d1c43f173b08e421d83490a961cda5cac269046d2e4e0c0806b02ce465c08b4b91a20e07025c7c01f00212dc6035914296672d9c5ab810d14d12cc63918b70965b101c0084ad589d20fea552c4c707e52a86016841091f7094c00b81dc8f230e6c3bc45e78d9e1dda1edc68d0a3d07d600a88fa83db0f94300418f8d261802026c4e9096d01063c9878f03ea373c0268415224e38ec020865904620f6c5e58aa1185e1c940f640419b9e449c71d804d0f221e3c3c685e70bc2180c718818f1c5213742648aa50082185c6638723199101063c9878f00821c8c6614aa59b9e180c718818f1c5213242f085e709ba449c2ec8561009a1e4c3c88cc10c2e32fa0c7c0431b9e063c3018b9116652a8e10581e8954310543c8878f179e186c30b8bec91f7086c0ee484585b606fa1efd117096901366e781f5008e1e4c3c8878f0f1a17ac2f0804d031e2a8c47d88450f8a115c32b85f70df2434c0288e3a87b7063c1ef83db18b5211602680431722063c0fa80470f261e443c7878d0bce178411888450cb217dc37c84dd21a60b145508d730f261e446448bc10c32321a551c043172217842ec8562938311845fa404da24e01344e08e51108a08f40fa8269031e221c6fb8e0f14ab082c0de914d03d127060268e5303ea09a4382818f110e37dc707820b0c4607a43fdd14911751bfe301860083230bd402ac2d705a101465dd87fa809b270438f8dcf0f261e3c2f585e70bc21764021818f00aa2a843e286ff086a115c02886570bee01348fa8bbb0ac2371c2018a54809b0f6c1ea804d03211bfe37f8a548ff71fec5ce8be69543010c1f28dcf03ea1e4c3c785eb0bce1784118865d086a115c02bc02115ad01560c789c10e3e373c0fa87930f1e17ac2f385e1000e2ef462c82310cba2114628843508ae47e404880e100ae2f8402a8be714f303d4625405580da00c43c8878f0122015c02a8aa10e4629e45988153171d29e63c78aa3154a2b5453c8ba50aea0db45f14aa58f261e3c30c832f18562a9459683670a6a03dc2ba8d0495471e4c3c78b950c32300a550c79315462e8c5508bff0c322e4a5d1c7930f1e337430c8be495430dbc5508ad1174629dc2c08be386562f8a550c619065e2c945508c270b022f8e29a80f71a092a8e3c987910f1e336c6708be3170e2c9c6008aa318520a841cd836d065203dc4604c599b9e))) (q (ReplayFast.packedGroup 6 0x288c0848a048a4b0cc429a813924020372290c5250baa1482903c0a3072e064a902c335054e07bc11651ff8b8206828fed15d11b61b7a8fdc01d0255383e07a86971c1e0b548c083a1033e14448fd4e0f8d2e03d41d38e0f033e47ee2da84c4a3f3154c25a51f585da0f8a8f6c53f0a6e10428f5c7010df2142438e42478bee091a63cc5890ac9098628f869718f1097612e826107c547a62599123a2460fca8f1c80f117132be23c84388d071a0c65791a8a3bf18540168dc3082614e421a51dd854a0f8a8edc47f0871476629d8714a3ab1ecc01e51d389e612ca8e8c4d507e6040c8e7c7db10c5472e2ca91ac931b005c22982650129258e19980409253094c11c4925886a1042491c3af0b82067a48fc5870ed924660668919124a00e448f491d9246258c4ad891c9247263449180ad12512636051895b1319471e11c823b04a2092c8e1c28107c5444e1299112893b12743358237049609548d451c184aa181432d51bd86720f8a889d113046d46ee15480bd01d546e6342917ca36f13246f651b58e4a1cc44f551b3868607624fac7530e0a27d28d7c25304aa117a8d3c5b30e8a1e028d1c3ad074608ea49cc3a51271467e3a5919d8e9e1a1c3b751998b7a0ea43c051978cea465633e9191855646a28c7c439231745dc20784131c6716bc719517f866a076a8b6c2550c0a197a8a2c5bb1a15256e05380a512b5444e144823911f7005c12988fb222645140f051659b1a1d7a8b1c005228f08e411b81dd03c244e41b99146a2bf19ac11b514586e645128aacc2b07c5454e3068678a29708e411b9147873e451615383e2a287164c0be514190b60fca89dc58f02f944e60f0833b03b9449e00a822303b9449600a822303bd445621283f0a227094c00b88fb06760782888c5370a4524c62dd819e9243248449a86371261370e0168dc2a21f033401e50ff802a086c87f510d804a183c1468200a20b1d4c880c98912b201d449a50ff83ba0dec0ef50f98a32049a878c02d082527c61288238938f0a14728445d86e608e222cc45d0bbe11624c2c985138e25fc31b89ca930b261431c8635131126164c2863b13e1439629d871ca1c70ddc04850dd8f72218a4fbc8410f55278620e83f0935726ac4f086d713ed343e30a8d0ea1b304bc01f50d388360fca710c283004a183c71084049ca7157c61b4e5184760dd411b4e4f84ee0ac411b4e4d850a08da724c3810471391e15b8e4581d636a48d4484f836a06dc019832d109e0852720c60f0cf938ee2aa85ee916f237c45b4e338a722aa2718c28503f91b8e19c8d1d0e3a1b8c37f435586aa08e2716c477082538a612d87c5012e38961bb91ac9c2f18540168e169c4307f470ec237073a386619a8df69c2f07f419a823b073a37ee6fd823a9c1f0e9c08e85bb03410c26142860f1c1e35fc1d081a1046e00a410081fd061237da707c5bf0b8219f2703c28104653816140823a9bf737dc11b4823905a208a6fbc2ad06ea0f8a6f8c60f03f9255626a83f2929f255403a898492931f6c4444939873a08ea49bc24b046d246e0128de8922717a42ed81b3035a06bc0d881b5036e244c003800b01ea03c448d8d9f1bc237044588d3902d624dc4a1812f02160604684894f1ade017428e84030185246e2f481ad035e178c0d881b51bea246c4a48df11b3635ac0c08943127203e426f8964929336f448a8d02923737d40d981af036a246c6de8d971ace22c47028d2e923737d40d681b1036a37c46cd8dfb1ad524560d981b1003e37da489c1b3035e06dc48a88b11c0e383c4a48e131236385c6848e0b002a244c0084e17836606c45f18df71a05384e69c8be31a5d246e0d981af036e033448d8e0b17c605ac6cb4e0b82d6367a4a4c915035e06cc4588e071c1e17a40d685ed036206dc7098d9f1a7237046b78e0b02d6048c0618031126e246c01a8949080610b2709cdf517c6359a707c1af036622c40d681b1036e37c46cf8d3902d624dc4a1812f0302382a6f8c1af036622c40d88df51be237de00a8df69c1706bc0db8d9f1ade34240b58015122643aa703c1b3035a06bc0d881b71c0e367c69c816b126e246c4a18e0b1b8204bc0c08d09003635ba705c00d000a008c0a58d6f019a3422703c1b3035e0094014801f1be2359c6cb8d2f1a0638160b580cd123537c60d781b11be2349c67d8d631c0705ac09789369be306b40d78181128637c467c8dff82d633fa6f8c1ad0362060449c8df1025e34aa48ac1ad036206d40db8de11b3624540128029003e35ac6de8d071bf706040978938922b37ec0da81b71bc206b40088df517c624546b581811b7937ee0da8d9b036e37841ec81ad035e0f4c1ee83cb036200146fa8d6b17c636f40c08943127205ac0978d330026341a5f1c1ad03622f8a6fbc21b00b537d60d981ad1bd137c60d981ad0302033448e4ded9bba0fd26f4c2830181249e03a89269bcb10fc1fa4ddda24612d26ecc4f32269311610481e9188a20426e9c1ad0362438486d840103d604340878a669b9f1a5c2604dcb8cb2196c1bf85910ed5371e8a788b89b8718542074d7f850a08ea6bbc5bb033535ce3f1886e9a8f14dc670c5b70bdd3376305877d0ded336e34a82d299af0e842da819c99270abc6494cc9a1b643841ff86d503d5331e17782ce99871a541684cc181c2004c4338cbf8126) (q (ReplayFast.packedGroup 6 0x2ecc196821106d204dc51cc7e90f55289e1d883b3159605d20c6c1b3035a28840d78a130263054c52440a9800a0f6403983d307960f7400b8d9d002633fc0e580a90412463410881b3035a28840d88a010262001c53d8cf5035e284c0d1841f148a15ec5138bb306d205d404d83c3031a2a32513c1af035a06cc0e58a21029e284a054c1b3035a28840d88a01021228e41e983d907ba0f2c6ce8a27150608940f780c1146602a46b14a7b836606b451081b11402048c523810b1b2d072e002800700e6005c00981cb14f62a1c67f803307b206b40d783dd03622adc567822514fa07bc0908af70212365a53ec1af035a2adc0d980c114fa2b9a543c0730026072c67f8a7b00660f4c1ec801707ba0f2c6ce8005035a2a1c59c8225150606cc0d6806b151b37a46b14a8787a60f641ee83cb1b3a053c541c913036606bc3ca8c33220e10fc5a881bc94f701cc0e581b1035e29840d68a6b029e0544543800514f6244c0d98231012e10fc6194a7b836206b453581b3018229ec53ec0a31ac529ce0d985e308a638a217bc3710ebd072e0d881ad039629ac0d78a6100e6053c0d881ad14d606bc53082f702a22a1a17bc005000e005c00981b1035a29ac0d78a61151e06c40d78a6112260bdc53980fd180529ce1ec83dd036229f415c8a831b7a340c11781b1042629ca541c1b1150606b45358913021e2a343ca87b3220e2bb41018bb31a0e2f04604c20f1bc12f0651e81fe9767244c3ca9107036606bc61981c1087e2d4611e809695db00fc0df8d06947b17a42ed86130c2a148a17bc1b1035e29840d681230242107c54580fd057229f20e5c005000e01cc00b8013039606b40d88a3d00662ecc07c83f310b6436c17b8d0302420bd45768bc116a2435c68442f780e6001400380170026072c51e803305ee34245768b51836606b40358b5085ef2ecc002800700e6005c00981cb01ee03e41f98863225207041b6885b21b628f414f8033065a2bb45e0806b19de068c06c87d107860bdc86b4bc1836606b413480a1018233ea5d9c005000e01cc00b8013147a00cc0e58bb3041634225d9c1af035a2adc0d98aed013e2d466f48cfa95db244c0d981af00061e546198863220e10fc1f9809701f608f40e04a3d83960f640d783dd244608bc5674a358d160b420e5c3d9036606b40d783dd0362341c09780331b7a04840e58ab7159e08940f780c1140a2b9a0e5c1b1035a341c0978dbd024200cc1ec81b307ba03dc0e58b9f16a208940f780c1181228160518d6a839706c40d6812107b20f745f182b9044a2ecc0a88b3880e70f640d981ad035e0f4c1ee83cb1c2601cc5108ab722822ce469580f724462d440e58d3280e7384c48983d9036606bc1e983dd079634ac039815114262bb48a08cf902b2005490b879480e734ac70981b3035e01cc5098a3d140a03dc51c82b9146901ce6958e1307b20f4c1ee83cb183645040398d391782486457682f519f2079c00a8811242f486c69940739c26450469583d903660f4c1ee83cb036201cc67c891500ca34cc911921703de4862039c1e31a5601cc709521ba1f6441c1f980fb037d45060d981b1040600cc0328cf89c2706c40d78a61178228140d88a83036628040d68a6b183629ec0fb921b03c6001c00285db17c6384c18b8d5b243a31fc8a0521d83622a3420884fd1a7d45060d981b1178228145418a01035a29ac60d8a7b03de01945458d2b09aa03f490f8018940b2f0400380050bd2176c0d981ad03620bd40908d2f2282080c03281ff19f2184c30a8d5b0a4634fc27e8a0500662a328a0c005000e06c40d682f5024234bc90e8bc12442086c0e58cf91a5604bc01f8a7d0f6a03f48a05221800a001c0d881ad05ea04846978bc112260f640d983d307ba0f2c6998d2b24462804535921b021e2a3420f8a8b01fa06fc40687a1013e4884693522381f203dc5215221800a37d290ec1ad03622ce40848a7297832f046954c1b800a06cc0d6921c978306cc0d88c1b00ca33e469c8bc1041e29ca90fcd5505de29f220fc5e90bc6107a90dc1b1035a29ac547c153151d2f0660d81b30362019467c8d390032486c00380050bd206b42f180f901ee04bc697812309d2487c0198bc1102a137c28a8d3ea43f17a40d985e3148a28d417784e6a437001c00285e9035a178c0d882f5024234bc17d812f1ab61a4416882ef09ce355426a8a8a983734e4003800507b206b41ee81b11a56306c17a81211a5e0bec6ad869105a2072c1134c1b840600140d981ad0362306c5008a6b2436487613480a30182349a90dc3d907a60f741e5921b19f2005469981e710322044407910707e603f40df521b807e47140f34c1b8406001c00285e907b206b41e985e307ba0f2c0d880f901ee290c6998015039633e460d812f09be34bc09184e90a2a205469f4aed80620f640d981af07ba06c45098a6100662b3c90b826924320bd40f782251a72072c0f38d2b15da206407d8bcea43306c40d78a61035a2adc003800502422bdc0848d2ea42f06bc0d68ab70366284c00280c115ce028c6934073800e00140978e1280e306cc0d7807100e6284a90ac42508363432909c4530cba1d0421d52118d2a0d4c3a4520f866e07fa8ddc49f2375483619d833303fd482e26a9209884a1c141f991e30c45480600b826503c1288e0c08f3a940b) (ReplayFast.packedGroup 6 0x2db40a98b0a97cf06b40d78be6a4cb06cc0d78a6902a60e5c5088ae5092e19a45844a69836606b450f8497091e2dac3338b6294bf06b40d781b114be054c53443b7876a0ecc1db85510a9a06b40d181af0bda0f7429a88a111d2232c8d4870f0ea61a045b581531611498e38f85db0796496c3c086cf0bc60f4c3b681b3035a068c2f683dd036246a4933926516d228fc6378a8918da31ac3c38371066214d4151849724c6293c3f7886d030e060c934c9b902d604da932c1b3035a068c1a5834d14da05445c38b89144a49945c252678366068c0d781b1160e2ca45938a1914c62c941a5834d24cb1e1c19885350546125c436926391d6233438787530d0149865938151170d49760a88581171129b60d681af036229b40a88a62a4b7178c1e9871f0eda06cc0d681af0bda0f741f5925524a628fc92d82a324bd496e0d78b070bc60f4c38f876d18de16041b881ad16d216b41cd8785034617b41ee925b10da24448b786cf24ba497e8d48c6aa4bb068c0d88a89036628fc2f483d9092e215429a871b18d9496e0d68b690b5a0e6c0d88a89036628fc3c285e907b2068c1918331065230c46368c1924b231ac24b871b24661b3c3768c6322de31942938aa6a4b317b41ee91a8a4af03743d687a4981f04241918c0f032549560d681af0e621c945795253835a06bc3918be797ce2dba928c3330635493e2788c2ca49b48ac43783fca49703f41fa524990b6217c870911707fa300425a5247854a099a922c5892359490e005840f0826105427491e89447288c7d34bab89922eaa650c5891941490607885bf033a0f141e383a707420bcc167523f86a208e2492c49b124948f62d7851ca4771fd40b14a9988362a620a6c33d0a860532297c52f0d361c3a91cc58902f948de08e92358b760672645c0eb191603b2919c33f0d761c72918c2af01dd48be0358002a45b47247198cd4a45706dc001449b8822126c2095229836a25f416d85f30c6318c435452278d0a1bfa912c68d0e9d47c68f883faa32712342a99192a44310ec90fc49922ed487634387650e9948664528808a42f17043c0516989922fba8a6c2ef0d161b2a70cc28704f20f8a6f9c60522c5351e1ce81e11c3237ca61bc4990d2630a43498c371a8e130a8a0c4cb096938a63eb880a9c27004c8754de9896a45a439b4dd3887219c411d4db18d0e1d9430187490cde1802677c2e9059d2926003809280df01bc2f185db149212b42b143df87be21aa3cdc79b110101be677806e81530704038d14d21ad01be03883f7015210dc2f481b3035e17b45738093002610b4037841d00d633ea677c47f015128a60d981af002e024a038c0a9145233bc6ce847700e136760d981ad123533be51480a9086e06cc0d78093000a37d4054806b180711dc6ba4a29815211dc05484371492300c6fc84ad0bd20f640d981af0bda178c1ee81b100da024c00b8013044a379c6d184df1a1a10b410484cb00e628a401a8a74980701a469f40a9951a02a25dec77d23992e8e1778df2826309a45d140a9887210fc52484ad0a9602a45de806718060fc442f9117096a04c46954c0387b206cc1ee81b1082a106c2128d3f19f2370c0108bc180ca017400a8226977b10e421f84ad177a300c1fa4bbd895a217c88b8c03096902a621c843f149206cc0d781b10a96350c458806b1b0e35ac5de8c1b178231c4101821319f602a402d4bc1882a10945e08cfa983717b42f4806d002610d467d842500e52ef62568001177a300e0c68d6297fb183c1428678978306cc0d8801301520172037c06f00e52ece26491231b612d46274812295ef0484092802b0a352bb601180c295cf01a40358d26959713c42798dd680e334fc0338d7480df06cc0d78071148201bc5884a499492107e20f806b00d22a346934a8f8bd206cc2f681b108560192546c1b3035a0a2c23f80c694f706cc0d6802708f2030a524c41f07ce06cc0d788b11492004c53d80f515070044054c0210bd206cc2f681b1085602a40324a7b94f62a0a524ca7b14922a0a53ec75309aa0b6c3544a4994fa29ec20f8a73036606bc45885db0796157c0358d6b1b0e33ec6c9862508ee183421c843f1492144c3c0867d04d20a145fe8d6e949318340d981af2392102c002802d082a02446b7823d14912a1e21a840e950701ac6c04a7d94f629f42f481b3035e17b421688b100da01ac6b58cfb083a01cc0498091087e08f41098c7094fb01ac6ba4a7b883e0a2c0e54a49841231c220fc41f00d635ea523c41d00e5107e0d981ad083e291614580c082f706b40d880f302f5289e1ec81b307ba06c4009822700b5107e00280250036009c011841f14030a2c11d441f836606b40d780691a8a0244458823d0462031c23083d907ba08946fe8d111c2237246f582110412374c40442119bfa34446098dea839706cc0d681af0182031c0028437012506362658d8082630f641e983dd0796132c66840a987b20f74117801f044d01ce0d981ad035e06c4002800700e6005c00981cb1426280451080a901f229140c6841f026106360d981ad144206c450081af1426048c523810b1b7a340c1099222815306cc0e581b1140206bc50980730026005c003800507b20f4c1ee83cb19fe33d46ce8a7b031a107c0548a450af614c451381b3035a28840d88a01035e284c0d1814f1506))))) (q (q (q (ReplayFast.packedGroup 6 0xf74172925e8f2331843358c0a869f16b43c842e5836207cc54482e518da14d4198834f035e2c1c0d98a3f035a2da41ec81a307ba0a8c24b87cd03160da41b6816d02e230645fb9203116b00c40198bb5112b071411747cd83622a240d98a3f035a2da40c38183072e0e4c2928c0b186217ae0188033240a2ed20c5c18b092e0a8c42a83c302de05cc3e887ed1372060409b418b8546062a2bdc2a30a6a0cc41b8857b0317062c0c4818507861f443f692688af70dc42c08497054614d419888550ba2061c0c18a4f137205ac3e642e5869e07cc0d88a89035e06cc51f81ad16d2035c2f4889505ca0cb41918329176a30c460c92590dd231ac1f584970b5a31cc0d88a89035e2c1c0d68b6903461a6435d86b518c617ac2bd853122c90d3e0f985ed07ba1e2c92f42e583e623ac44a82e503622a240d78b07036628fc0d68b6901ae17a41ec81a307862dcc3f691e711ce2ed401988b518c60d3c38e48e783e623ac44a82e5036628fc06b925911ce125c63548eb835a2da40d7839b07260fac3748c30912b06bc0f98b07035a2da41e985e306d20dc460c88950bd5239e0d88a89035e2c1c0d68b690bd2068c1e18b730fda479c639834f18c615ec29880f910aa061409b45338fda1f44299888e869f1a6435985eb0b021d7a172c1b3147e0a8c92c8c6a83e7035c0d981ad034606bc53681f302a20d8c512834f0b8a17342e485310a5a14d45c08b83170e0edc37383eb0eb2211c172886c908f17a40d6832d06522cf45aa86bb18e51d662f483d9035a244448287770d9e1c6434c86b3108d1b9e2f483d90dce1c6a1dbc1ad035e0e241c78b5b0dd20faa1a7c1ad03e605440d98a2506c629b406b81a3035e0d3c59e8033053e0cb41db83eb11ce2e143c584970a5e0e245ad86e90c322e1a297c32d053e00cc1e1852f0fa21d62473c1b3035a28940d186670cd22df40638b4d091e2cd41c58cf324ad0ede536832d036606b40a88a25053e00cc1b181a30f0a0e3c297886d078605ac48887d101be171c3bc434f835a07cc0a881b3144a29b406b81a3035e0f4c2f183b7069e0ecc191833106522d6c5c38b5524b22e1424b86e907d6224436786ed170616943bb890f1142497444ac6b50edd22462f483d90e351ba62f483d90dd21c6a1a7c1f302a206b44b580d7035e0d3c1c58389071e2d345ad83eb0aa219cc448854d8bb60f2c2a6878091231df48bb8e368aa30f4c2f1876d0aa21dba1a7c1f302a206cc0d68a25069e0b9615182e4908f1d7c5c4434f83e605440d183b706c6212c423834e900303e44008c32869f07cc1b180d7069d223e01a84950eeb04ec3acc16b01bd0ede0d6878b05cb49645c241f394da0f640d981ad034606bc1e985e307ba2b0450c838d076e2ca43b7869903e61ad43598af116420d7c19480fb0a6233d42978ad124b22c9415187ab0fd220ec09d82e5006206e4117452f80660a7c51c813a83e7178c1e981af076e2ca43b6876f0d0e06b4560838d12a629b42f683dd164e46a4592852f0eb20d841af8adf15e21afc30081f30c322b420f9c3d907ba071411381f304751d660d781b31432125c15183310f1206b456081a310960f0c41687d10c2e186458a8ad10eb21dd405180a515d219cc58f4775835a06bc56089530346303c1388af90aa22ba23acc1af036628640d68ac10bd217b42d585a703122c7c59180dd08061c3e01884328aa30f641ee866f03de239c113452f835e0edc59485e307a646743b643b7835a06bc560838d14da0d941db8b27066214d429787510a9b1a543a6452f8f0e06bc0d98a19035a2b0406b85db034617b41ee83cb0a5e1e041f585ad23522c941518cac8a5f1b3c06b8787035e06cc50c85e9035a068c2f685e307ba46a459282a310da244447587750e1e14bc1f586991642137434880f505aa1bcc4df43b786ca1e1c0d681af15820e340d98a1914da035c2f483d9034617b41ee83b707d646a438d871d164a1b3c34c82a30eea242c48891e710da1d7c194857915e2140635d8b20876f1d442f485db07b20f2c1db87810e321a1c3a643b78ea206b40d78ac114da035c0d886e10dd21b9c57c812502121d346ed40d78bb606b40d783d30bc60f2c0d8871f0eda496c3c0860b076e1b8437486e7024a035c2808a6d0aa205442f5895316462be4087854c8aa306b40d881250bc60f4c38f876d12d62e245ad8b83021a15366e88753059e375435c86008a0306b40d885e307a61c7c3b681b3034606bc2f683dd16d228fc6378b071512319461887870b020dc429685a706460e4c8d48c6b0546125c42a40d78e3e176c1e587810d9e178c1e9876d035a068c0d8854d0aa615444748a5f17ce1e1c06b815314d22ccc5b3852d1132224428040d78f0e06b40d881250366068c0d78ab514222bd4582810906460e4c29685011ba2225444787590fde212c42880d7027123a60d681af11d10ede92d85e307a61c7c3b681ad035e498c1db88e982ba055c3958ac6876f1c7c2ed83cb0f021b3c0d981af16160edc4748a6902a6284424b848f1612199c58048e994be14d419885e307a61c7c3b68be70f0e15442a681b3034606bc2f683dd114223a48d4870f0eae2154932815314220a8c5845265836606b450f82a316d50ede2f183d30e3e1db45f38a5f0bb60f2c3c086cf24ca0eda585c1ad035e) (ReplayFast.packedGroup 6 0x11414d82a315be192c4df488d8bb60f2c8dc8780911719249294873892601dc3adc85310e6112206ac1ad035e011490e8a3d09ae054c4af890f07d6167c3c281b3143e15d452f869903461acc35a8b65169e14c407c832901a9135e51e8a5f008a487434c8629036606b40d181af128e284455a890f0b420fac3c2875b0d661ad45818aeb0ade14c419480fb01ab36e42a98da709ae07cc446888b1a561fbc42980d502751d6e0d681af156a0e6c2d08be724a615cc555875a947b011490e86990c5206b40d7815702ba251448783eb0e62167c1c78a3d158e0d943ae8aab8bc223e251ec1ad036206bc52d86b30d6a2af45588a3981f636e24dfc1ad035e2c940a88b8492d746e4448490f8bb60f2c3c086e5244d233e4678c6c921706b40d78af291cf095411a48e5a2161f543ca48cf835a06bc93048c1835a06bc6188b5702a62bd2401c1ad036200140038122900310ac02e464f8c9e2f0a3e6c77d24491dce12a82f28ebf095411c472b8c16489a35fc68f0a26131230bc47f22ed154615186808a9b0a8c24b88ce85ef14d460a427387d203d487b8601098a0c5451e41f388a610ea0f3c5ed0bc60f9c22a415f885a01ca06bc0d70e561c945c540d796622da2022c5e907b206cc0d681a3035e0f4c2f181b101ae07cc0f3815d02ae296c504925915861e2c24b804502be0fac3e6838f0eda1de4563890b120e15cc1b291e710a21d7c29a86990e3a2b120afc1f303ce05740ab8273008a06bc0d981ad14124964561849705461e2c0d88a5b02be035c2f483d903460f4c2f183dd05ee1b3c3be876d1c962b1c2b983650c6e214c44c88a108b6479c472875f0d321c7456283310c32319c1e18aab15620e240e28ab3062e089a17bc2f7035e06b44a281b114b617a41ec83d30bc61c6c56283310c2e2adc231854d0ae615bc56385511579153617b8273035e06cc0d68a09092e0a8c3c589450362296c48981a307a6178c44c889b0fd21eb4463813b01be1a0487e87bd0a9a2b1c3b781290d562ac407d8abc8a9b317431a808288c717a42f68a3a85ef06bc0d981ad1412244c2f483d90c1a183c305866f0cda1c6c55780c715762b140538d8f1aea35bc30b861919921e62139c1af035a06c452d852d0a6a2afc3738ac482531afc094404583ce07cc0ae8157035a06bc2cf83eb0b3a2aec339866d128a166c55f86e7158a4964561815f01ae17a42f686170c322adc5558403086620040228c5b1c4608041fd913f1c19079e0d981ad0bda0f740f38a1f0a9a07cc52f8273161614d40d181ad035e079c55a857505ee118c1f5859f1142240c48780d707a6178c3e687790ee61db41d887050ebe2f9a231c2f703e6297c1398b0b0a6a06b40d781e7156a15d40d188c10ba2293c0d98a1f11ce2d8c2318669168e0a54053880301b5118e0d681e711ce2d8c17b81f314be09cc5858535035e2ad42ba81a3118217443f78a4f10a221e419881b3143e17a42f69265111e1dd45af803108660fdc23148e785ee07cc52f8273161614d40d681af03ce2ad42ba81a3118217443f78a4f066206cc50f85e90bda199c932888f16be28ec3bac7ef149e1dd2460c1f3035a079c2ce8b630ce608ea400c77d100120960d684030c2e2d7a400c5e90bb60f4c2f1851b0a461a4c079874d0aa2130a139c2f7035a079c0f981af10022094139859b0b3e2d9c37383ea85ef06b40f385ed07ba1e2c17b4825835a079c0d78ab503e6297c2f483d90a6214b45b28b670dce0fac92c926510061c6c38e92330dda1acc5a78b5717ce0dac07b8329072a2302401c1ad0366287c0d78ab50bda178c036807708be2d82400c1ad0366287c2f683dd0a9b125c17b427383e606b40d781e7156a15d40d185ed07ba228442985d1120645ac52787ef04e60bde8d48b6a84e707cc0d681af03ce2ad40aa85750366287c52f80d707a617b42f182a304e61a643b78be7109a18d431b8b6108b60bdc5a780b500da117a17bc1ad0366287c1ec83d305ee01b406f803305e6071459b42f78bda178c22f4273835a06cc50f81af156a244c1e985e305ee2dbc3b786b30d6a2d945a7832906d2223c40041e7836606bc0f98153142249645848497035a09cc1f5878503ce168452f80d70bd20f640d183d30bc61de448787cd0eda2f9c2b988a10a6a2c2c2a6871c8f9b0f4c2f1919e8a9b1a6448591e7121e068c0d785730ebe22841b5853115d61aec5814273835e07cc0a985ed07ba09cc8d48b0884e7079c0d781f302a6297c06b85e907b206b40d8854d04e62c2c37486e715ea04940848ddb0efa1c6a139c1b3035e054c5088ae50146125c151878b02b6168452f8913034614d43e688a110a220d44018273240e18640848d568f9b06bc2f485ed0f9a183430b842b15f915360f381f3036606bc0a98a11092e1e2c2d08a5f034619bc3398b01014a1f342a68b0b0dd21b9c57a8b05021214b4412454d8a6a15323e6c1af128e0f4c2f185730ade2c3458185518d561dba2a6c1b3035e284424b82a30f1617a40d185ed10a2174443c8a4f08d2037430b83f7006210cc57e41e7836606bc0f981531422251c0ad8a5f01ae244c0d683b50736061c0c1839707260fac5728af50cd21ba45848b0b092e149401987a1159a20642a881ef03ce38343be854c85cb0e6c1cb83eb0cd2302a0f9c1f30bda)) (q (ReplayFast.packedGroup 6 0x5b42bc8b21035a15f42ec85c3160e0d943c380d915820e340d88a63036628640d18c0f15f21ba446783310f4a0f0c3d6880501ba064c018803502162c545918403121105c60d7809b121605b42bc8b21035a15f42ec85c3160e0d943c380d915820e340d88a63036628640d180a5181e2be437488cf06621e943d6887b01ba00c401a8b1512120fdc232416f921606b40d7809b158206cc50c8b0712a601142ed83cb0e3e1c943aa80d707d62c7c3c080a50c16489c6c5828b018d05b60d7809b160e242c1b2878701b206b4560838d0362298c0d98a19034605b439283eb01ae2c7c05285ab181e0bdc57c86e9119d035e38f85db079606b40d7890b01362c1c39283eb0f021b3c3058953008a17a41ec80d7244e1c74933416d835e026c58383650f0e03640d68ac1071a06c453180450c5217a41ec81a30ec223e44818905120e21b4191833106522be44678af10dd20fac2d6877711421b3c29885010e3103660d7809b160e06b4560838d0362298c0d98a1912a6011431485e90346173c2e58493092e123c2ec89bf163e1934324890b15c2035c3b0890510da0c8c1988af9119e198c37140d7835a06bc39280b58cce0faa04dc0450c52244c0d981ad013629b40a88a2501ae05b405a83b3069a0e2c1db88cf0a6a05c4485925d109a23fc48089050fd21eb40b7813b0eea04e40b5848f058603620b7c09b02a206b40d98a2514da035c0b680b507162d341c4816f16b505c604d8a6d02a2035c0b680b5035a06bc1c783eb07162d341c48b5b036628941b180450c5219a44df849702e2116c32a8b7b00ee15fc0ba818b919621dc2244175836606b45128173892e15420b8c49700ea091441487d101be05be0188033240a2cf20b6c1b3035a026c0a88a25008a06bc3c58787137e2e24324864b16f6025c03b8cf081af06cc0d6809b02a2289414a82a3169a26fc33481b3035a026c0a88a25054626fc02281af0536116c3268b7b00ee192c485874b01ae1f146af40b5835a026c0a8836314da068c0d783d30bc602d42e285c90a5a14c429a8b831702233c373884707d621b43ac871f24aa1acc3b540b5835a026c0a88a6d008a18a40d780b506460cc41948b5b119e2d5437483eb016e242c92e9255109a23e4483816d0b4a2e0c376889082db1ddc3678890816f17a41e985e3150a1ad4912876a816b06cc0d6809b02a228941b18a6d0bd2068c2f687a510da2dcc1e18827118e24148b587ed0a662dd405a852f016e05b442a816f147604ea0b6c09b02a206b40d98a2506c6011431485c30d0226fc0b6890b0ec2035c3338669166a2df20b6c1b3035a026c0a88a2506c629b40228629035e192c22d80750492488c3e940b78346026c1b18b73016a1e9446387ad036606b40a88a25008a18a40d780db00ea01dc22d85d90c9a15444df40b5836606b404d8151144a0d8c0228629035e124c24b85d9137e193422d807518d1026e02281b3035a068c0d781b1136e2da45448a3f02da02dc0ba88cf0f1214d405a8603243a22341f5839b031631ac04d8c610cc6273a04dc1a3035a2da40d98a3f03622a240ba88cf0f1214d405b816d035e011405a8603136e487444683eb0736062c63585ad013618a424780a502e20a6c5fb864b1216160445089030ec505c63d288550f5a05cc06d40b583622a240ba88cf0a6a1e2405b816d036628fc0d68b69034602d463582a3092e062c0c38183072e0e4c2928c0b0bd6230205ac1ad16d206bc1728175119e1e2405b809b02da06cc51f80450c52068c0d7817110da02d44828bf700ea355404b8649121616043b1417183622a240ba88cf0a6a1e2404d816d036628fc0d68b69008a18a40d181af05360a545fb8c0b02e21934334890b18be0fac2c08763092616b46c641758bd20f6438e80450c0626dc4b540b7813605b40d98a3f03622a240d68b69008a18a40d181af077e0c8c19883291182233c60c86e907d616b40ba86b50d76242c63185810a6203e43b180b7120601d403b88a117ee176424b864d18d505d60d88a890662233c19188c10bd2325a04dc1b1151217a434c809b06460cc44608c97119d026e2f1869903622a242f4809b01f215ea04dc1b3147e05d45fb829b02da06c454481a30d7a17342e485350fa6233c04d88eb07851af60d98a3f02ea2fdc03a829b03622a242f485ed0d7a31543c885cb1476480a3c8c1b3147e06c4544817517ee01d414d869902da06b45b485e903461f4c68287fd013600cc3f48bb5026e31cc0c188cf0f120f0a3b9c5e90bc6139a2bdc4e718c505d634c81b3147e17a41ec83d302e2242c05a829f176a1c74467869d23ca306205ac171121606cc51f81ad16d201140ba8c6b0c9a317c2498077016a1eb406d80a3014a1e4205ac1b3147e01140b8890b02ea31ac3268c5f00ee06c454483d907a61ffc05a8773183105d63c381b3147e06c454481ad16d217a41ec81a30af61c74467417182da06cc51f81b115120114325865518d6317c03b857f02e21ffc0ba88b501ee306245ac04507b20f4c3b94171836628fc24b82a3008a18a4571416d808a0ee41dd836d02e20da40b6837117ee3064637864b18d622d40d98a3f092e06c454485e9240614c429a8c632466233a45acbf7183206cc51f81b115120f641ee88b4947b1d8c2498d8c921f06bc0d98a19160e) (q (ReplayFast.packedGroup 6 0xa6c1f5839b02b205b205ac0450136054c0b881b3035e28442d080b714be0cc429a8789035a068c0b78493091e2bfc580864917ce04e439180b48273054c0d781b31422068c52f85a102e205bc2498aff0c922f9c3268ae100660a7c314816d0ec2060c47f87e9027105c60d785730ae22f9c3248afe82df00cc14f80d381a6174452780dc82db06cc0d78a110c52068c2e5849315fe19343248ae117ce21b4482876081a306b40d98a1f008a06bc068926505360a5422d8b470c9a2d84249866902d9034604d81ad035e2ad42ba81b3143e02dc52f83310f12011431481a301a20fac0ac816d0926125c2478b6116d62d8c32686490cd6116c5f38b4706da1d841cc8cec82db026c0d681af07d605642cf8ab50aea02dc52f85350f12011431481a307a6178c4508903109a2f9c124876a82b30f4c2f1871f0ed6494a06cc035092a035e3ba85d081a3026c0d681af156a15d405b8a5f066214d43c4804501a206b40d78ab50366287c2f481a30bda03545b5866714d219a45b188510ba22d1c43c8a4f0fde1dd40538469111e00c41fb843316bd035631481a30a9903460d6809b14be02dc02286290b8e16742cd8b6316ce199c5b581ad035e2ad40d98a1f066214d42f485ed104a154446588cd0a661dd43878b5e816f026c2f483d9035a02dc0a9815716da1c7404d80b702a606b40ab8b6d12be15d40228629035e1a64301921d111a03541f58be70b3e494c1b8876311f2241c06883b50ef1034634c80b70136055c0a981ad16da03545f383710aea0114314876311f2241c0d78603243a257c44683eb24a6167c2f483d901a20ecc3bb86cf0e35034634c80b70136055c0a981ad16da03545f383710aea01143148763120a06bc301921d12be22341f58785034621b40688395118103460d6895f0bd20f6438d86eb0dc502de04d85e907b202dc26b871c816f06b40d78b0b02ba2b1204dc0450bd20f640d981af0136254c5838a19016e0a6c1518adf137e191c06888cf0e3a46e438d40d1808a026c05b81af160e06cc50c82a3137e0344487890b05362b7c3268b1b0afa124c323829f15a20a5457483bd078206b456081b114c6254c31483d903460f2c29a80d70272041c084810b030a2be459188a103de240c18d889715e20af437a860081af026c05b890f121606bc0d98a1905362b7c0228b07054626fc3268b1b0afa124c1dd83c1035a2b0431481a30fce1fa48f388990ec216ac06b8b1e81a706040c4919b027103460d781b314320a7c568829515d20a6c56f83d907ba00c406980d1045e08b4132828d1a4d02de0d681af01362b040d88a630366286458383d907ba05b406c8181014602945748b1f0ce605bc1dc836106be2b7c57880b7119e14d40ac8139006200cc44a8ad082b306bc04d80d9035a2b040d98a1901462ba40528b1f0ce62c1c1f5815903120e342f087e482df06b40d7809b02da036456081b31432028c57480a5163e19cc1f5878502b206240c08b07071a06c453185e907b2068c0b88175119e05bc42587ab120e1fa43bb81390d9e14c438c86b3164105d629a8331196505c60ac81af013606b456081b3143203640518ae9031205b4583838d0362298c4a9804507b2068c1ee803100662b440b888cf0f120cc4425890702ea1de41f5873b0cde36541174159835e026c0d68ac102da2c1c0ac8953008a244c1e985e304e503660b681af01362c1c0d68ac102b2254c022891307a6178c06c82738e3e1dac301888d07d61cbc3d140d9835e026c58381ad158205640d88a630366286448980d9006200cc56887a1101a09cc1b0835f15be06f457888f3038a10146b54273836206bc04d8a6302da06cc50c80d900662b4401a8b1502e2233c1988789160e06b45608031071a254c02285e907b2068c2f683dd1096241c0ba82490e7610cc116822f0c2a3652124c6950e9d05d60d7809b160e06b4560838d12a601141e985e30ed6180c44683eb0b5a1de20b8c1b1035e026c53180450bd231cc90e86b50d662bc451c8b2081b305b406c81af01362c1c0d68ac1071a06cc50c80450bd20f640d180dd0fa205c40ba88cf0e3205bc542921d15e233dc1af83c282eb06bc0d9809b1432036406e87d102da2c1c0d68ac1071a06c453180450bd2176c1ec81a307961e2419885250786041c084810b06c20d7c57c8b2315be2bc418d851f0ca20af41394171835e06cc04d8a1901b203743e489070fa22c1c0d68ac1071a06c453186cf02e2233c29281090216061457c8b230eee1bcc1f5417182da06bc04d8b07035a2b041c68953008a068c0b7817507860d841af8adf15e2194405b86e102e105d60d7809b160e254c02281ad0f161e1467b89bf07d61cec32181718dca18020b7c1b1035e026c531832306522be457886e9016d05b606c81af01362c1c0d68ac102b20e340d98a19121605b42e1857d02de05c41f5817505ca03743e48249120e179a172c1b1035e298c0d98a19122600d4619424982da05bc0d7809b160e242c1b28787035a2b041c681b114c6011431485e907b2068c3e587d123ce0f0c3ae83310d321c644674175813606bc0d68ac1036628640528b1f01462ba40b883eb02da05bc06c8b07008a18a4335834f1a9e26fa0b8c1af035a026c56081b3143205c458f8175014619cc5744175813606bc0b88b1f1216) (ReplayFast.packedGroup 6 0x16847b785c789e61716259888110fe438487d85c387ea2ffc20045ad8e9e161c59f45a188ee167e8bb84390a9610fc8db40b7852202da2cdc7850e5116060d48c0e8aff18448f5457b85562e822bcc1ab109d04a60948c82857b181415e45758c0e351a2b9c39f11f515be0da87a082db0a8c0b6456ba462327a2b4ce171a1d154613b89368a9b12ac72343d580260f5229ac02516b114ce303914c84571a5c6d2422984560f5c1144247800e091a298c2551be514be0798be48a5b388488645258b5e31fa280c0f117c50c260d6830889af1a348ba44658d1a3372231c68b198d116e1428e408867160443e40d781e2035a05ac60501690fae1d3923687871504919417b805605ea1e0c61521e10efe3029200875f0ebc90b43bd875e47fa1ddc61515410ee61a28a6e876f14ec63e43b5895631621d9c0f51b9d0ec61a28c50871f0e8c8d3438b8d2e43da1b8c69718f50d8e2ca89f8869b10fc21c432989920bde65884f117bd0b962a584e909890af612a81db03c2001c00a8237240a0b42146c42507e5085e0ff82010432085c8e1427386a20bac167424986820522122c49f01d5068e1fa843f08763d8a0c4c383030b16343b6418387ca1854300417586a238620b8c0f105a105be2bb844882db125c06d8b170aa105662b585d30ad104e626688ac81bf09fc10040d989fa0ffa06bc69106320b4206ac68b0d91034e2c3876a81a30de439f876a816f09c44118244816b005c13281dc8137127c07680eb0026004404c8021149501160d681af008a18a404d80b502ae057406a83eb01a602dc2e185c70b3a2aec0688ac706ca1d8448088c7035e06cc0d68a090cce154456140d1835a06bc06a83eb013602d40ae8157008a034c05b859d157619b44a280d10e761804328823881a30f4c2f180d081a706b40d7815702ba25141e985e30e3e23a4068c76b0c06223205bc1ad035e03541f580b7013602d40ab81b102ba296c29a81b314121e2402286290346035c1d8838b155e03640688ac70ec2240c45084970cd22b0a068c045016e1e2404d80b502ae05740d681b1035e296c29a80d7076203541f5838b155e0364069882b076a06cc50486290346034455c813901be116a09cc079048903660d681af128a0f4c2f185730ae215bc5638ab9157a19bc32786ab0ed5035e0d681af016e026c05a81570362057452d8535036628243c480450c52035c46680d908b60d8414d80d30b9615cc2b88ac7157219243408ac281a7241431481ad034606bc2e8876101a62b1a06cc1af036606b450481a301b2174424984971572193456140d9835a06bc09c40d7816e026c05a8157035a06c40d7815d14b60cc40d98a090f1201140d180d908b6035c09cc5730ae22b1c32a8ab881af06bc0d6809b016a05740d180b70f12055c0d98a090362296c19880d908b614d4022862901ae2b1c06fc64b0a9a2b0a06cc361053621b206bc0b7013602d40ab81ad036206bc0ae8a5b066214d40d98a090f12011431481a306ca1d84436890305460a6c4508ac308b6124c3268ab881ab02dc04d80b502ae06b40d881af02ba296c1988535036628243c480450c52068c398859f071e0354563857306ca1d844818905114221b4249849705362ae4561864d08b5035605a838f0136167c39880b702ae06b40d881af02ba296c19881b314121e2402281a301aa15c455c86490caa2b0c22d82a306c232b206ac045013602d40ab815d01a60e3c2cf8731016e06b40d881af14b614d43c481a317f5034e0d781b3035a282424984971572192456140b5816e1e2404d80450c5206cc0d681a3035e297c29a8331016a1a64301921d01a6054c2ba8a1f12be22341f5859f01aa00d424a80d901ae22841dd829b12061d8c22d864b17cd035604d81ad035e011405a8603243a034c0a9895f111a0fac2cf81b3143e15d405b8a5f0a6a1e2431481a310e6026c0698153035a2d7c0d78045016a180c90e895f111a0fac2cf81b3143e15d405b8a5f066214d43c485e90bda2d8406a80d70c9a116c1b680751a0a03dc2158b4f0c1a22f430086af16c9035e0d681b3143e068c5b59265092e035a06ac1ad08c62d7a069c09b14be244c0d981ad035e284455a815b01a600d406a85711865035604d81ad035e2ad448981b31422297c069815b0f4200d401980450b4202dc31488b90a6a1e240d1854d0c41034e0d681af008a02d4301921d128e22341f5809b156a16840d98a110d3202dc52f83310a6a1e2431481a301aa037c58480d307760a6c56c864d0c962bfc51e8be681a706bc0d18a5f036628440d68ab50b42037c584839b01a6124c0b6888b15fd037e151849701a503560d78045013615cc2b88be715fe034632a8238816b026c05a80d102a606bc2b78773160502d60d981af013603440a98a11016a2c242d080b714be14d43c480d5008902d60d981af013603440a98a110b4202dc52f83310a6a1e2402281ad034605c405a8acd027217444508a4f120605bc56c829b01be2bfc324815917ce2b84391885507d60e5c3348ae482df05c40d7862907b20f4c3258be7112e479457540df836606bc50885e90bda0a6c03c80df006200d421a8afc82b305c431481af0c9a1924570876117cd04e604d80d102a606bc0d98a11016e297c1988789008a06b4249848f15fe2c043268ad90cce)))) (q (q (ReplayFast.packedGroup 6 0x13ac08a8f93027613f47ab80f309ee39dc20e820907e62e9442d823d21b608dc13481e88277170c40c88d511c204ec7ab80f309ee39dc20e91f289ef17e416cc013223504ee6c28d890bee0bec60886dd0dbe07ac1cc87090ee2081435e8f9f0e4209c4354882d05b2212a08ac11509d213f427b880f07ea04ec16d862e89ef189440688d524523ce47a180f31ca63d2a08ac6250b86203440c88d511c248a408a813b10b64384200846122ee3d0c2af8f4a869f3d542af8f5c827718942fc83f507e610fc20e887d1eaa312c7ae41158bea0bec60886dd0dbe07ac13483990e0e1c243b88209040a09c433e8835106611843f6890d087a04ec1a7886b0fbe0452275c1b5221217cc1e688b3229e203c2e184eb07e613f427b841d082e22343f386a91b1236142be875a911b17e416d888b9e7221f673585ab8026052a2cecf9d1f2e16743128fa5189610fc1fa886310be203c4398f488b3b21f43f3444390f63e3c7c5859d0f561c7c2fb8d7d1af2110c7a980f106ba0b4a221c4f105f612cc440887f21c21f7446d90fb09d632c42008c1f0dbe0fd420b85ab069e110c553459d89e206d488485f3079a445c8a784b109d632c42008571082e16742338d7d1af2303243dc6ab1f3a172443d880f07ea18bc43ec2db1e9121ee40688d524523d2243cc209182607a443bc23d1729211e7bc8f7708360fcc42f88b3108e2fba439d129116648a2423c2db1e791aae27885c48b9306d42f5418b89ca3d7c7b4818b0ee63d840db85c90d763d8a2e4cf631ece3d8423b843922ee10fc35583f51eca203c2af85f30c4a3db20c5c5c90ee63dac3828f5f03163d8a106c41b0651062e20d862903ae219487d889d113e0fbc311861f0d46083424886810afa062a2e4cf5f1ed63d9c2e48f650ee63d8c0db85d107d920ae2af8c4b186e45da394c2fb036e17d42f98bf123fa453c8a4877108021ca460845d18bee13a427e8f4d01e6394c2628f6d0a9618943a99109116623d435186d10e690fb62e185f30c4a3db42af8c4b22ee10fc23083ec8b87453c40785c28b93132427885c51ec513962e485d109ca3d8c413882a8ec71d8c7bb482b9056211c7b8486d8b0617ba428c5f507e60a3420a8dad1ce9211e6d4825b04d23df47c48513108e305c551484f97e244a4426c8451e7d20ae6d482690512192441548478b9a17d41fa83f3087e1054208840b000a008423880ed012920ae2e68d7b1ee2082c41588291f2247e489781e8905713a40f4912f096520a626b8355237a1192272c5d10b923d8c27288279f1a176626a8f4089cb17342fb8d7b1efa3e2c27285d8904b14643f7c02b082113962568f8d0fde138e27285dd09c51fbe06b8f41036a0b6c3f7886310be1f6c0019117020a055425a47ef85b606d42fa83f307ea10543f7887f096a12cc274840b09021e540ad819b16a51fbe16d9107113e25f431d8ccc8ba317242e88f8c8f5b09a46d445d18c1217242e846e5837e1a7c31145d18f5a1b942fb85cd1b5209a43f785d11047106c55187fd982e0fca2ecc5d91f111fbe2fb8d6b0bb23d92372c6e51ee51fa62748a988dcb35bc2fb85cd0bb1174626a8d630dca0b442e891a48c631f9c31783f510c6217c89488b30c620702317c6330c5e07043e986a88fcf06d48848bf1079a22cc89486a90c7607023d6c7ad0f9618223f2c6330c5e070466687d39166202a3e5c35d0f891eb63d68f8c8f9309a455147ad81ae3e447a984f30836154c5d947ab9f2218947c547919f0e18947c047599f0e3e043a987588ef3082c20d8a4283af075c6a147779e9618947a247759f3218947c9477389aa3cea3b1c4d51e791d763be86bc8eb31aa446a88d111ae203c457916722520fd431e863903811d562a5880f0e97379421d473f8f8a350c6d4825b0cd6484a39dc41d0412290a398d24907e50d5612b83548e531184134867c8e4711442f7470f8472095c1f191ab0bc6159402246f3955a1a9a374ce3322ed1b9e26a8f428dcb03d47a184d51f291b861e8837506ee026e2fc843b0872026c04b46bd8abe312c0f9845119191aee23b8d428d6717542b246af887245dc21f854b1bd91aae7b085a11ed1192e44491f88bd722b41e685e18a961aaa2e4c5f70b9a17240db85ad0bc217ac3258d6b1b0203d45398d870c4a17dc3d186af00de3242357c7a3079a01bc355c43f0875192e2fb85cd0b5a17ac2e7835706a20f8c18382d1000e03d47a18f951eca193c312864b1f25193e26a82db22122fc41e687d7225210fc321c10512fa05a44f945eb9f32364c2ec45e7887e105461945e18b5a12b42f386490bd617847b08f8323f221fc8838f3f041621122f5c6490b5a06dc06b86430bd5192626484cb1e8d190e2d684ad0bce035c32185e30bb617a46b3856509ba14742798553196d190e2d680d70b9e0d4432186250c92192e2298d431b5207cc12d866b01a61972324cf451eae154c279913517fe2c72321c553115917ae7ae8fa309e613242e245e788ee45dc61285e70bb615922f3c4770b9a17dc2fa85cf231e0d5c1a8800b07c60c1c16845cf8b9a17dc11d8239059e0a2412b85ce8b5b17dc3be835d0e9208e43e285ac8bc33e8c2d08f868b93035c2fb8f4f1ade17247b985d981ea0dc416885d186ae0d442e7c30707c5173612685cb84f608da2e4cf770992) (q (ReplayFast.packedGroup 6 0x3dbc1058a79037d0f7e20d88b483af07cc2a58f651ec20f7c0eb42bb874a01020d1c09b03463d8c7c48f8d1efa0b5c7c587e705763d047c784f10fc90aee16b85f711d23e441ae877d19a5068e04d82d70576068c2d68f771f2a3e0c39d85c71cf213dc7ac45ad8136068c16b85c51ee63e4c7bf88e91f3216b408a45c585ae068c427887b05ae068c42782bb0b8a21344f9484f9f02213c79f484d8bf2171c39d884d109e222a426c84d09ee39da427c84f07ea218c42f880f10e527ce7ba88e90b5a3dea2e2c1a305ae27cc1ae85c51f2623a47cc45c5836a17ac2e2879083473d7c7b28f611ece06dc0d185c50c4a13c47b685ad1ed50aee07889bf13f221fc15d8f951f06474c7ac42bb942203c44df82bb057e002c00385f70bea287c37e8a251e8621ec79f4a2585ae08e411e837b049a0704179880d06760cf43ec880f020a0fd41f9888d02d210fc20a8c8b0125287e16b8703067e1a9c17988d506fa0dec4078bca942303c44df89f910fe0afc2748521096627cc7ca49f9800e0b5c88390fb03820fd411e843f087622a6454809893e70b5c11c823d038220344059119116612cc35485ad1f261d4c7cc49bf9eca3d842e38f4c936f21bc1ff496b883a30ca1fdc43b0872152c23084b722620fea4afc455184d251e11c89471c4a254e22a8098928f08e47128099094a02424a2c00b0bea271c14285cd040208ec1ce83e28e47113439146e1889a10e424f86e0921f0e7448749098bee17d4484490f873e343a483c741120d242e32e809906f2472a484c50323da1302483c3790ed524161099208920745dc9108ce09203174c2ea84e691ff177c2f284e691f7218c1f948f98b6a066a477c5f90bee17d42ea877f0e021b8c37b48eb866e0522474c6250fcd232e26088cb0989233e09d84e6919b0aa407648cb8b06139a3bbc0f50eed026e40b809a91830a142b448bd8cd6197245acddd07e5226644c91d29143441c87d889f037e0fcc30e86a69133106c89148978f22225614291709123203c88c888f87ea178425a487d847a3932428c5f70bea1bf437c853d0b721472427c43f0876152c25a8b2d10fe18ec5c8484d9f0213cc7ab4817985e18223bbc31705a11dce23b9177245a10e2272c5f3101e13923b3c31502e1139627281388e971dcc7b446e781ea0b42370ccbf01291af620e83f28c9320344224633901a06fa2eccce3059d16866d490db0f9116762f9880f115a13962a5874a834717cc456880f0a96068a09dc5830b1610ea04dc09b1f1a026c2ec813a8317082c25d413b81363e34272818b013604ec7be859d1f1e3dc43198f530a2a1682319c2fb041612ec0f584e91032203c428459d8b3a3e3c7b88f8d1f1213a427a85a18bea3d4c01584111e82105416d820b148516767c78f8d1f1212cc43f889f1e820b6c8b444bb85f607ac40b88a6813704ec04d8729016d12c66c584d51ac50d3e1a786491f290d3e26486e6816f3e0c26a8f3e813704ec0c581b509ca17dc3b3834f09d212c43948f83016e12ec7a880f30b3a13142608e730136082442744bb89d20bec2d086e10456026e25d809a8b4306d45f8914910c102de0da85f71efe13d47a885eb016e12d42a5843b22ee07cc2288791112a323205bc88110fe436c88390fb07ea03c427b8e730412304c0f581e9037e0d9c31980b689631ca47c2434f8ece12c42d0834f1f0611dc35d917708723e6c2af843f1f4618941e6434f895a17d435e877708ee1aec4bc9177087210fc1fa885b21b6236c4268f570c4a0d3a426c5f517591dde6ba80f5013610ec8bb81f3186e1e42370c5f701ea130c04dc5550abe1e4422985cd0f8a096c37091ad01351af60da910917e20f3446f9129087e10e423b86bd1ea21674739820910991af617d88a68b4322342fa8d8f1f423e1423b86bb184a45dc7ce85590abe17bc35e8fa489631ddc25887291efd12c62d084b11f05168643e888f0b4213dc4488e730412482244ac67322e122462fa8477005645dc207854b082a2eca3f2cb1d05b61f922d0c5a11ea1223e259887f21f60fd421f843908ee03c47a8487d85f612cc423c881104f236c453478d8a9610ea3bbcf851f2e12c623b91770872152c21f88ef09611d9e7b787298d76182235ec7670a0634043a98cbc8277062c272813b0ec6209c32484c70bee211c35e8f950e5213a427e84c101e63d62394cf95036a17dc105841b00a2134c7ac82f501e60b4235ec649108e131c26a86bd09d213f42fb887c8d7b211c3948d4308c21004432889d0d791ca62638649108e13543948d63111a17dc7a1877710ca21ac437910711be45243c68f3901e6130426185af0a0e38ea446c46d089a10e23c6c2fb0dba304434f82690f1a07023bbc40108c245dc2af87768e5306d42fb85f3229e1ca427484fd10fb3d0c26080f31e711ca66b185f70e5210042308c2522ee10e42268f430ab217bc79c80f30a0e1302423cfa109aa3d223adc54b22691c262008461180904ee423813b05f31eb441140b785f202da383c41b05ed1af6105841b199d1aae6a184610c5f106c221cd2d07e504ee0da813b1f423e6c7c684431f2a18bc2f9862509d63e8a317c80f0b860fcc27e841d1eb239e42cec0f309ed110e3558f8c8277211c221811502761eac7c484eb86ba0dc209dcf8b0fce0b6c7a041158b3a) (ReplayFast.packedGroup 6 0x132c43dc21310e704bc212828d21ba00fa40bc00b102d19065dd864090cf180c2fa877d232a2ef242ac42104264362427c4f30801190e00382db0c85208e26484cb1fb91d6e279875a8abb1574411484d851608da3cdc4f30f36474a411c0f100160d748b882870472067404580c29037118422147978f2e0a3240bc0e12206204e06183ab03390fee279841b016e0fec432843f18691fa626586ae8fcf096c43347e588fe1aba3e4c28b22051ca614591708113022407a8f89011203c47a98f7d1132132c7a0434d88c20d34619471189962262387c3f323de02da355c41b220e43ec44e81bd189a18e631c862089a3106c105882310ee2e9205bc4f307fd022605b860301ea03c404484d10e51173e00585f5050a25142e2c3030401134607a84d11efe106c0da85cf189a10fc21c846107fa43842e2915c8b9f203c2f985c5912a1dd2268c4d11e7e132c0da88970bd51346078841b09a2132c79c84f307f60ffc21f886521f63132268c1b501e217ac2e38f570c4a22547ae4089816e022417482bf05da03d4078870f0d5608ec04dc28907c5022607a80f1016e1ca40da86030bee17d40448f731b023dfc7aa820b0836026c0288f970b9e1c4418387750fd21bf2044c73d01ea03c405b8729036a180c003809b09a208f411c875906ba022404c843f0b8a3cfc3c884cb0bd5171630185c5163a3d147a58625153113460da860309a23dbc79f820b099606f42f588090f22436c3e4917089a303c426885c50416106c20b81bc8ec7152c432843b21f610fc62645c58bee17d427484f109e63d6c38883070df9134679e86e11e9d02de03680b686eb18947ae40e79eea18947bd409b8e7a001c301809b01ce0dd43ac8c9922a90dd6073824d0bee1d2c1f185c5059d039e0058007144e134204dc09b01e2001c2fb80e7059e1c3c1ba8759193217dc3a582ce86eb09343a5408fa35a023c1ba474b86ae0f8a387cd811aea359c6b186e18996171a073c0f1058a039a044d1ad01120dd62c4843a81cf1aac2fb89390e1e0c6c232877d0d621d2204dc0f10016001c30185210f061d7404d83d1044e1b843a580e70d8e14ec376851d18ae175c1ba837712a5039e1e8800707060e14048809901ce16b23a5c53709bd1cf612b923e8dc30f443ae874b0dc214ec29b85390d8e322c1c183850121026e30185f70e7a1d8c04d82ce81cf039c22a409b81e21d74003894706ae093404d473d81e21d7429086030bee17d43a5853b0a6e1b1c3b68763059e1cf437c476381e2148416283130d56026a2e7c35d0b9d1d762e985dd0a391d6604880950b2646b23a5c51d247a16dc8bb47299eca3cec26589be8d57093411c409b87c646ac2f4851c80af026c05b86ab00ad1aee2d88d188d5717d4016920d03460bca27bc3f30966105427483ba80af026c16b860900ae1d2c27b876280af026c05b86090e521aec07a82d70d561d6402b875c8eb3182435d8f708e530d3c04d80b70e521aac7b882d70eb21d761058a43084a39d23acc2d7004217d47c68f8904162284521887f19451aae04d80b70c1218a47af87590d5639ba3acc20f084a0a3442d87b5114a00f43abc16d0c411aae02b82bf0f89193e18c812680af17e402b463d96861a9a268c5e309a117462fb835705aa17161d2823a8b8745dc21c85af0b0a15922d6c09117a602622d4d12912f902de40b80b68b430cfc38e459b884a084c5214505835e06cc04844d18bda06bc4af44cf860607ea22ec28503f50d5626184c50a6e139a17cc4390b621592102c31703f5075e2fa800b057e483411c837b05e5068e1bd845c822b474c20e9122816f026c0d18115016e075c7c6876303ae131c102835505f1105e40d83fe85f317dc07a84c1098616bc12d87c506e6034c2b38c290b12197404c8097002610c2102c0f50e960d541024207834a166a102c4d1099e13540db85f7098e130c2a584c109d20b5c3d591f722122fc42f9910711ea45248a781c1037e0ffc11e8205040e105c20087ab05f10fb63a9873683af03d42fb84c70986152c16b855f0e96075c7b78f8307da13de10581bf0b4220221f6cf87036a3e043c8875323ee442488388f50382204c39b41d781ea17dc26384c109d21d2c16b86091a8611840eb84d51e7a1004432910707bf082c0df42f9847208dc1a4826921ae3d2c39c87370ea61e142d483950eae361442a41158136068c07a81151ec23e0c7be8d751ede0b5c41582f9041606fc40588b317de1a9c7c2870304b613da17cc7910eb104560d1809b022a3d8c17c82d71f1a3dc439d86311cee0f7c3d5835586aa0bcc1ae833307150f7e31881b50026193c7a243cd8836366208ac1a30d56026c16b83df036a03d41f681151b163e6c4158fa30c4a0f348fb9109220e22fc47a81c10c7218ec31e411581360b5c39d84ad0c62361c73b8013022a0b5c2fb85f5143e13dc11e837b03820bcc40683070b8613a437e44f78bee17d411b823905721bf437c85b90a0a19cc391843887db35bc7bb8f75105623a47bd43df87be1aac7b343df9ebe06dc7b485f707da17447b583df23ee18943ae8f6c87bf43ec44f83f50d5210fc3a98c4b1ed9068e1a781a283af3ddc105841b037e206c1fe41a38136068c0eb8f7d03ae3d8c17cc2f91ee1075e16b81f30a96075c1ef8f730ef23dfa1efc2d707be))) (q (ReplayFast.packedGroup 6 0x171c1fd8a850e612bfe1bb8afe960b111c896473188362c1430387310eb52c165808b03836a2a22580cabb159b01a400145c7811e171c54286e181e23b4a2e3c08f0dc2181c57285c68dc31b840478ed5036a29bc55f8aaf15992bfe0b58aee86ef05dc1bb8e4895fb060408b4af98836289256fc5f500162b7a55ec5f500162af257ac44700d230ca1a6c34d24992bce26584c91fe92bc67608ab51ded2bae30386031dfd2ba615891a895cb132c2648ee095c744ac0018ae1887e2224653843a95bf0a1411b81c903f92b662238c4c959b3af455a8ed6958b13248694ac180d21e8255ec285138e08dc0fe82ad04cd2ae60db8ab695672fbc81c4aa188c2259447c917694df106c4a2d14f101e2ae2442d17704d21184161408f81ea023a43bc87700d6060423090fd21de45dc3fa823d0a9608e41a481668c6313f408b45ad9032435a1fccd4303e6096c3e28da90b6219ac44292130ac905e64b2924113a1023e2e68007011e094c4948505046e30ac442828b06a20afc71283e303b2088c2d6408f94de18c455981791bde2a842e7806b208606dc0789173157a401c26a81810f3244ac4a287c1087e0fe40474ab382f241945668253036e08dc20d828b157a3e52485c007121518c600386311217114c6a1825b0f8a36a4335890a8c6306e45378aa1036a05e431890cd158a3fb2321c43f0c8518c60dc8aa1036a2acc0dc8aa1036a2b0426a82db0c612b060788179206e2b340358db5157a06043cc87a31032105420e87c10c4a3ae4868917915812b3671f85cf21192ace07881791b563ebc2e7818100d636d47e6879910321f0455e8415083a3a0c560826922e22acc7f94ac589aa01ac6da912b227a203421f87d70c8529be30383f707aa03d40bc8ac51bde106c55e81b70b9e410a047ca6f011d2b1e6dd8236958b06d430383f7157e0f5243bc06b10ed2b0e6b481be90ef43bc43b82c291d301ac3d148018b9a181c2fa800b000e173c14281b1036617a440088e89583002c00381e9015e080c065805e80c3080c0304abf88362af6035922f186621bc021c43f00860ff255dc41b10de218c55cc3fd17fe313255bcdb5155d221600384510876162404c46a98a9622143544ab5801614d2559c6250f452ac63d08aaf8416203440c8aad837a21dc5514aab84d23042553c31717e62112550c3f70111292e005847f149645da537c0cb016125168958bff21d105e654281788f1f0c5c3c7478da256222421f878d22811d6e0788fb282f30fec0bc860701e23ecc20d873189921cc20bcc3f7011229bc21d84390a9611840bc8aa10eb603c40359137228222249158944954305e43ad8a8981e23e9a0bcc1b514de10e423083f70112106c03581788eb729bc21c84610eb610ea539c5530c4a22b24a2d0011b7a25148064a6f887e0fdc04480f114de29cc7d38a85883629e6265873094e710fc20d8d25016d29be0da841b00d630ca4a2c5f500162514142830b040129b616b81be94d321bc444870894c713cc89980b68a6b37d4202c5f505061b3429a8e1d0809297e101805a949f11843574a4b94020a2c51fccd7019123a60fe8201066a08ba372c2130dc922d626488b4915f017402d8415040631c2320c5f321be47dc40788af220e19041f8479390b643843c9437586ea3d5a319c3830ed9023e003809501260e04047455d85b6133450840bf81c2001c21d88e91981022604483d5017d09262b78632817f03d4078855d017e092251ecb5d108928ee09782db099a084c508c1031c522112124d09f0492413239dc7d5220e43ec6f2864284933f5c752888b203d02fe07880bf04910f56044855d01e203d41ea82490e762844301884f1fc63ab481590b90426108442a87b50f6e202442d88b90c732e6c31c83f0942303d40788a108f8f10744aa473b81e202242ae83d504921cec30187c714763a247d6902d0426108426586ab174a21fc11e91f913f240ca51dca3b143e3f9410984210d56219405b4a3b8e223a023e3cfbd200a287c748473b8e761f1a51cd1291089205e26583f28e7703c440b8e89205e3eb416d84cd0bea107439d8a432026080c29a4817902e3a047f3841d144b13243874817902e287e20e894989961c3a40bc4f3036a3ac468882db099a25248e9812d110221fc44487dd0faa441c44f8003020a21144be86a7029e080c11e8703022e08e411b82f5057e0d1c0ba47c781e23a447de900520ba13cc09784cd0966220443f88890fba1f54088810102fe053c3e3922b2081092640b85d70baa10ac070800b000e09221eac55d01e203d423083d5017e213c7568fe3144a40aa508c84f143e2842513c41d07f9287e85d8fe320560b6c0978a1e944b10846a88854943f10748e84a1181ea3ab24fcc35d0471213e07a905887ab27cc1ea84610aba03c405f89f91422287c7f28213109e1aac4324a1f89e6107426591f093f33a0420d89f8942310747d689f98996110a4a4c4cd05b6474c4a48102937f13242658fe687ab11842ae80f1017e3a4449c84cb1f7902fe4df85bf033a0e8405f823a84930f54124805e93e7001c12d87c51b520d4405e8758937f002c0708a4492bf0b6c26a810312a7473c1fa4939883a110a2aec0f5001611fc8bb84390aba11442b285b505160322474c5890125225e15483e28abb10e42ae91769117) (q (ReplayFast.packedGroup 6 0x292c3c889f9047a094c5c28ec4970f18a40478a4b0f2202244fc8ec5047a2e16034808297030ef40bc85f115c12dfe18183e28107111c0b5808307e92bc6444886322560fcc21f8415087610442a590d4954f20640f545eb8d3217d4005805715e23b3c5538ec282f305e400585eb12261dca5bec4e507792de62238067225517ae1de817909cb2d542f94179877a132c25685eb0d32167c271817916f213925b5c107013a06045b5896496f306dc083808f149611ec56f819b1ede2dd60c0896482f30ef42f5859f08c212b434c84e30996023c2fb8b75036a2d940bc8ab503023d825bac3bd0bd6139626584e48bd7041c1de84cb011e292c2f5860715be3e0c83d81b716d117ae0838a4b077a18a4047880116ca17aa5b4c06b030244f489587f7087e10ec21c854b08c2059c09882c296cb06dc0da903e8bd7132c0478ae10bd63d82570c4cb15c12d6e9178b5c909f17d40058b5a8d5712b42fa800b09920d3c6d986aa877b12b40838b6516d2181c2718629109e18945ac8fe71fd6132457c89f9077a3d04129818108b23b6c2238b78909f2d945ba8adf16fa13247e581b7167e29cc4568beb1fd23fac2a584e9109d2df63038fe696eb2d945b48b6f8c522d625b6c5691fa12da60478fd7020e2da45258f3e96d312b45b2860709c6023c7ee8fd70992041c04e818116d225942cf8b6b8b7e066a5b4c08f16ca181c7ee8fd709922b86035922f15c244aa5b2cb650c521824256810716d2219c7de4b6996ca18a430484ad020e06d45b48aaf0f4201ac4338af91e812da65b38abd1f952d9e083886696cb023c7eb808f1f7606d46d18629020e292c2e78f3f156e3f225b1c00316b92d863fb816696bf09a45bf4b5d8bea14260058b5688531424214841087ab29ec1ea4b5b88f229ec8c74b59801611dc3b984390bc617b40d781b31162117a5abc88910c62d325aac4cb0bea002c5a7c80f22322d3665183f2968704342594b3f89ea2faa55ec0070b9e331455e48678bea002c23b8773082617b42ed85e90b86219c28f4b1782b612da57cc00b090a2804434828b01920e8491a4801811e173c55e85ed1002386a559c7030ee21bda4ddcd9b0ee51ba600587728d5732bc23c918a87ab32bc23c8dc30dd20f02047c6ab011e03d4078902b011e0f5430386ab01e23eb43ad902f158a217c88b91f90966493c25a903309d240c42a5884f8bee2d0a3c7c421025e083c01f46ab8d560f54303808f0bee17d4003882901ea389c85d84e309aa106c1f9885b10c643841ff80d909d242f43c7806900d63c847c48253125208dc16282bf02ea46cc37e478f81ea0fdc0058003245626ec840878f085d20a607a8fe28d570f54303808f0e222be47f345c781ea171a1eac6ab07aa023c07890048d570f540478b3f109d0f5635585f500160f544148abf01ea03c458a8603206e0b6c26a841b0ef20fcc521901510be080c0ff88b3062e2aca55fc0f5162d20a65a6860301e212b40da808f157e106c4148ac4969b1aac1ea80f1011e40b21eac1b50d56023c1fb8b3f01ea42e47f186032176106c26a83f30e62218c1ea8f20967f1aac047871115f22c02355c08f0d5603c459f9004968f133425a4b438efa135c162874e967f023c35580f520b21c447de4949874206721dec5f707791aae355894895eb082c64743d5a45e0f524a4c1b5011e03d4078902b1f5a132c20d882907e51aae0da8629011e0fdc355841b15ea03d459e8f21156e0f52355c1b5011e106c4a48af50d563b6a59ece270b9e420259bc87511352cd61a48d7e96672ad46bd85ce91f33f2c55a8f40877b23e48c083bd0e9d173e2e78abc96632cc4302860721812cc682d860320b92c9687187589647106c05b47c99dfe3a543e48f66961b0a2c6d44b07a1ce02da414c85b21c202dc407808f10522abc8024b019fce180c7f24953888e254c8854829811e216c43190e1245e02dc7a98ab520251aae20d808f1f7a369c35586251fd617342e78fcb156e2abc7a0914f14020ffc658835b09d220a47f446ab811e17cc8fb8db50d563d041058ab51f952afe85d8fe70e2240ba550d14f155d023e07a808e928701a476a45c781e2401a047caa100d22a842e38abf0c0a2c8c047800b161a041c035915b08363b2426a844308c245dc21c858508be175c252881390260312442c09d0302058c4a188f9033616fc8bb4163830244f43e787f70692058c11d854b11092a8659185c7011e2a845838b250d3206dc5988b00960f171c0478ec9163e2c1a598c4e306ee2ca2550caa1157e2c8c34c85c7011e2c940db84e306ee2ca456f8fcc965305ac26a894c9543027459186990b8e023c58681070302456c20d8b2509c613545508442957f2afc2e3808f1dfa45cc1bb816b00d22c8c34c84d509c625345924631830218c2593d043156a3d92592c00315752c8e55f85c7011e2c6c0348b1f0b8e2c8c3038adf21192c8e04785c7157e2c843148abd20852c8659090650c0a4332590c6070c06418a58fd22b15752c6e79686071df92c5e0788fae8f7f135445040838f7e020a58ac0f120692c3607a80f11ddd29be5378aae961716fc0ce4b0989aa1cc2580cf43156a3f3255fc1b5160206d42e3808f01ea29bc55f8aaf1d922c1e55a8f0a91cb09cc10b475b899613243ad473180d206d416d88e48b8f) (ReplayFast.packedGroup 6 0x181427f8b2109aa02cc0b181b716022da485c44ff8c0e138c059800b154a189427f84d5156113fe0b181b7016613fc58286ab14bd2a9630380b300162a94558cab121752a9630384e30166135427f8aa500d21aac5c48f888d5718144278f2104a61aaa52fcec914be24a2552c163150f06dc3d14a5f86ba3e6227fc163036e041c2fa800b013a48bc0c0806b10c644f41f987df082a103c208846109d235dc161811704d2079427f8b3a94ab03d47ec4a118b421bf24afc0f52155251e2128c329217105455248f981ea058a398c07715dd173e13481d785ea343a0b1c163016617d400581d70d32138c2e78fcd2102380426a884f231e2db47b945cf8d32138c56f8163011202cc2fa800b22e637bc593905909aa2db48c741d7811202cc0eb8adf01660224590862903ae37bc2e74483801637bc3b99058880b18145ac41d7a086181c84641638166023c83b80b3011e022456f904e811302cc07a8163011223e424184d505b61a640dc81d70e6210147c48f2112be284475644058d32213c02b8ec883af03d420280f509c623e44278f7303ae251c580890b15fe3b224a3c6290c11120e04480b302c6041c07a8483166642ea355c5f50016001c11c8237128e0d442ee85df0eb2038405e8a86890703d442784831f2910167c48e27080a4202044c0b301ea058c0dc808f01123f6478b806914be03d4059808f02c606e40448f171efe06d4598823f15ea2ad483b46439e5a180c7954163967a06d403587950faa1e8440680f501661aac0b184d50e6244ac3218f208d57295407a80b300161aaa59ec1b500d61e8455780f5037202cc5b381632176180c59e4b6794aa03d40598fef16ce3f8a52ac0f50166023c7ec806b14be023c0da87a103722954557907694bf06d43ca87d50f42203404784d50e6244ac3218f1692bf1a640dc800701c2257c21f809504b618224afc4d505b6002c003895f18ee04b452f4a11841204bc5084b9189aa442a43bc42521b1058e03581b510ee2da407e81629713002c3b9847700de45da5afc23d00ea08dc13480ae96b7002c0ff81fd05ea2d7a599caf90907219c7c44473890611cc2f74b31a156180c8544b01a172213c7c94ab19c7e1dca52ac08f2156385430185ce91f33f8c4278f428d573f8c6d587728b3f27cc9214179836a1e8a059c0b302f206e42cf8605011e428459884c90bea490c35584851f151aae0bc81b90166167c59884c90c0a023c85085f52486181c2568b5a8b3f167c55886070c0a02cc579459f8166023c30286072162167c2648fdb095a138c3558b6b15c11aae23f8f8082f305e405985f514aa1aac47c8b3120b63d8c264924316ba2ad44f990411df606dc56648f982f2295435580b3172202cc5998b5d229244a43ed85f524862e543018ab513e62c0455688f917123c22580c0b3160242145aa8aae972b02cc2fa8fe5099612149214b919f163d0430184cb1f1a2d7416d87db2216015c7634b8b97d6203c64e4aad84162ab2355c6ab15612e2616d910a8d5702cc265884f0d56180c7a24b7da10a180c8414a5582f202cc25685f514aa2df459886990992490c5adc4e316d62d6a5bec17916fa06d45ad4b7d94aa02cc599c4c909962c0252ac17914aa2ccc5584b6d96d62da2599c0b309963f043018baa94ab05e452a8ab188ee1aba52ac1b502f212b42fa800b0992132c52a860307f236cc770918f00ce11843d082c3155e09a45b64a55899605e4059800b1b5e1dca0bcc0b3011e05e452a90a1209a180c85184c901123f5c3988f1494ab041c0478a55095a02cc5be860309c6023c599808917122ac42cf82db1122203446a884512fa1a9c11e8239046e0afc335861918412ac60da808f1f063c6c55a8069156241ea5c4c08f01662ccc79f8ab5110a3f225bec089011e3e048288f19156a06d40348ab120f12cce26588230c063f6a52aca4b1ec122164488aae82f302cc0478179214241347eb8603036a132c03590a30f2a0ef616d88a082f302cc2568107011e05e42658a5507f20ddc1de8ef900d605ac44243bd89960ef252ac08f20a20ef60da8b6882f302cc0478fbb1fb606d45b48603104502ce1de84cb02f202cc52a8b3316ba18a40838b7d15f217c43d589f904a6000c5c3c0691d8d2df61de84cb016617c45ad8b33895a0ef452a860709c602cc3128179011e429c4fc835d04a628045c38f7c94ab2ccc0598b7d0c4a05e40838b8915f229525c4c0b3077a2df42f884cb16b52cce1de84cb01662df45ae85f102f218a49178b3296fb02cc2f88179077a132c314808f16fa41340358abd0f422abc83a45d98f4243bc40c82d70bb129567b18f711f2213964fc9171047a09a452a40b3816605e408384e5036e2e245c58adf15f23dc25c5c1b7036a410455a8f629713023c7be8ab520e92e06097895e89cb0ef427283bd02f202cc265808f16fa29cc3d190a700d227e41298f1496fb023c044904d1e2a073611f8b8481672e041de84cb095a17d492180b30c0e138c5b58b7c81670ef42658b810bea490c2308b5d039a05e45be81b7000206d448990410ad209a40c080b296fb2df45c04b87899618a422c8b871386111c78a4b8789962de478a4b819702023c0bc8adf11d206dc83a4b8182f218a455e808f16ca23a20bcc3bd0996041c0bc86af170211dc0478b870c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f040da922f02363d12202c4f503ea36bc005811b1e8a06049178c1f022e3f3c17a848308092d76044800f22c12d6e8838a6c96b30c4c231479f8f3e12ca5aac181232522a60f9845304ca22a41df4b4d81e240ea59ec0f11f612cce26a8bee8cbf096c3e281f308a61d0432f4abd89ea1f8488c8abc9663003c6d8823a964f096c229865a964334d488e4b178eca1b2a58ac12f02252c3e12a8e4c960344648a04aff80d63e2257cc18102cd2bd60358ecc95e344648fc4adf89922d3255fc7f502c92ab60038255228d257e26488ac916b154c45a482984aa07823adc80f0519167607890148ad303c481844bda29244a455643f9899616720fac60d097a0fe40fa44bd83ea0224007800b01e20f6a0fac0f503ea06d4044800f230a15a485f8625097915a60078089230a15a40fa81b50c522ad4284848512be48bc3d545e78996223a2b4c0f50112003c0058569157e041c3ad88288ad30224007800b0bce041c3ad8568956f002c00781070eb718341ed45698ad23f2c2f38089001e183430091850d220b243458feb02b23fa42718fe70aa60bec2648c3e8bcf2ac430685e68ad307d42b4875b157e3d0c55b88288eb7022430a800f00161d6c08383db15bd2ade30a81b500d6060487e87990f2a2d6c3fa9107040606f411e8237047209a41a48ab695bf15a404481830c2a07d40da8f4100d606043cc879516b6441c10181bd047a0b2c11c475b8112060c30a81f5036a003c55880f1230a1a2c7db875b0c4a167255ecb17183d167e03581810b3e44f255bc2c31802059a2f3c1f5036a179a4a9c06b03022d8489e491581e23ed2433c0f12025213e0788fa883eb18340fa480181e2406a0aec965136205740a889d718f225322cfc7df022d07d60fa859f109e07d44008b6f03e9213e23b8ab48a13132c28441f5909e167c55b8867157a02242658007001607d448a828d10be445c25984e9124a17a4460486781123f2c26588670112001c0348952957b369c46049159a2223020fac91503e92ade4278deb1182410255ac4cb2485273e0788fb692a7254c5878082909f213c5b789ce87b711dc3b984130c02170c2ed85e907b52ac60788fac954b0b5c08149f3884a083c14690dd21b1273e427859f14be06dc044800f000e273c31286010d563ca458284c90d1643224e7c1b70112273c26489f3160a369c8898eda939f06dc5528fe70112003c4e74aa58112003c2658b05139e38bc8898f2491fb13d447e4a5f81122956007918493e706dc4af48e984a60782427c8e9109d26ee0c08c1e92bf132c0058b8b0be523a60db85e70b3e132c0db8089001e29cc8c290608bcf002c23b8b89081e179c21c48e58d92062436241f5a1fe352c10d81f503fe077c15283a5241a0f8a433cdfd22263c22427c00b1b361dcc7de4801801626ea374c59108bd1aae88982530a0915a60058df5050615a208dc11b15f1190619f8c868b3f167c07a862900161dcc5ac8dee8bd706dc474459f8c1a03d4044800f0b3e18943008695217d167e07a84bd01ea06dc00590810f5e0a14162823a897b2fc4078922f15f23e22241c00b0592091c1288216880b244c47243f9811214a400584bd1c59058e11e8232811f1c0c26380d4811303c4047808902c63eac0b18089011e17dc2fa800f01e203d481084cb07f2408c6ca86032006409416d88a110fe45048fc854b2052407c21d865313f10fe631484050c121a6404780f102c6022480181b507f2407a202c08f011203c40b18607204a03d481084cb080a08e4494823d170a3baa202c34906ba40a42a987530c4a37a205fc43f017d0fe61fc808f156e292c7a843f9900240420b1c163011203c47d68163011203c4374416381e2058c24180f5011201a403584050996167c4278f5707f23afa2cfc08901ea10142fa8f53205a167c7764405962a257c1fc8eee82c729542658867080a058c0da8089156e404c0448dc91181101652a84cb0906058c0dc80890c82078c355884f1eae180c7ac82db080a2d543ed912911aa442c8b485ea8d5719040448ab51ea5190652a84cb0906058c0dc80890bea190434c82db14be1824202924304161f6c7a7910b109e27cc776464181121aac3204a5f82c6211489484048c830224320486782c606d42fa800b00062bc2241c62901ea058c0dc860910ce18a40b18483036a06e40448abd156e404a241c0890905295652a8089001603d46e6877294ab02244af416381e202240b1800b1f5a365c3b9416381e2058c0448aa50c0a40b4044816314aa297a552c163011240243018a5f095a132c80584e3200a213c7a6806b07f23b9c1bb8b2916c5297e2e3860501ea2c520b1c0f102c5295626585f508ee490a0b1c6290bea2954265924302c61a6430484770996022456f8483202601ac0db8b6282c718a4044816294ab02242e3808916de257e07a902a8dd3365c37448f98bee17d428c86fc82c7058c3038b59205d058e00581632009046e005811a8d57180c57c8f588c832be47ab44ff888e08fc320411b890a0a2c434811b0191120e57c8f52880b132c5ae41639b7a1dca059c1b72255022647c81b70112181c0b180b3020e023c52a895f09aa03d484f8b6914963dfa044c163011202cc04780f5209d058e07a80b302c620a40598163011210148b94163811202cc24180890166) (ReplayFast.packedGroup 6 0x18405982c90372003c0788695230a0d748b889f9156e09546e8815b00d207dc32f866283ef471c0fb82e7059d197e0db878c8b530b5c87742c98b520224164865e8e23222443185e68cbf197c570806122e20d7434a84cb016602243f4889108c219cc406874f0a9644dc4fc823d06ba03c4388897d1569197e03080b30112213c59e8b030cbe1b841a6c41b069916a60ab80b30f3e132c03080f106ba27e48019023166208f448a85a920491e7e0788faa8f371c1c84c465788362fa2269c4c917d10d36034834c82b73bc46e89112817f222443184c9111d02ce007808900c2195c570879b017e02cc34a9186816702cc265815b036e3f2a0adc4c9099613cc0038fbd1fd23f2c7f382fb08362e8c10184d2817f195c26580b309e6002c0da80bf0f36106c5918b0714c62194435806b02b6441c3ef8f41022e0a0c17a87e6817f02cc32b84cb0f3602fc7e5479b87f602ca32bc899016502fe5508b22816702cc0448ae10f360b240ab808920fa02fc32b84f5088e32a23cdcae1016602240da82c900c2055c83e835d09ea3f2450084cb0f3e3dba05fd03f1bf2444c78340b38166132c0308157011202fc035835d14023cfa05fc1b7001e1e8440c8c41155502ce059806900c2055c04480bf1c223c5488984e5209902fe059806900d62b84478881900c2055c04480bf22e209a4608879a91e3055c407911907ea10fc55e40bf80c2055c4488915101a20643ed869513f245c4555823d04d22a946098c1111e23aac7c280bf1e392aae8b88aab1fbd2b860308089001e3102552c35d22e209a486b82f5021a2a9416740b3836e000c44480b3087e01840ab8089001e310455ec4b3096a13d42a5843b2149198e331901694e714dc37e49cf888e3c3a4ddc4f109651e36265922b0f1924564318889111d1f9e0fc8dbf046d1e6e82a8e1f22263c721f6c62507d91c460788dd7169a2ab480646639b822ab48004657a0f237e4556903e80c3022400780610c5f1a448be406180c218b604482c887f3132c57142c9801e002c30787af059218020c4c553214d01861fc84ad02ae03c429081891f963fa455884f505f606dc256815902ae02247eb8061098e1324202881911c2304436e82690e0608ec16282bf188603542a98ffc80c3002c00384b30e1e220420a841d0fba436c740811300c207aa0c4c3f9095a055c07885210c5e06247ef89150c5a3ffa0c4c1b701e2055c0c48fab139e13c42468889149648bc79c4189811206240788a4b02ae195c26384f505f606dc04484ad080a167c40c88e10be60d3c7a58c110dba1894345915104d21c0c7a28461046e1b0c32a84388caf13d40788fe1091a220452587dd13763cfa0c4c4f505f612b425988810fba436c46d8113182207ac36e812d04d2080c3818e51046e08ec16282bf06ae0b2c61e834709c604ec26f86c50bd2062412783e28c5f0fe40ab8fc9109e3f54316c5530836298a1fcc4ad02ae03c429083f90c5a18bc2b481b70996055c8528a1f23a613cc4448b1d000610fc8658eb314e648bc03490c31f1e1f9c793462f836e12b40ac84cb01e2055c317901f09e212cc4448003206601ac0348a731ea63bb4586902c8c5f06dc26582fb09ea12cc44088890fba436c0018c1f182209a411d82c502b6310a316c3f910ce055c388907487f3022400787e908c20fe430082cb0c5a195c50080f10f3618bc7ad46578c5a022400783f90c020b243f48461095a055c078852108fe11ec5b081570c5e3d448a88f5c8c5f06dc570462d8fd211840788157157a10fc21d854b16ba03c455e843f08761fa42d884ad0aca161c044800f07f218041658d130a9608ec34584e308c2132c0ab85210cd610fc25686570c5a405c80e815d14e50fe63f48461099612b40ab80f10a4211fc338847b0cc60fe43cd862f204d1e6e0db84cb02ae1e6c571806b1f090fe60db83f904760b141a487e908c2132c078815716c22d8c317902896c703c40ab8b631b52132c8fc8553110621fc3fa90fb223a0fcc20d8eea96c71894078915120452d8626584ad05f613d458e8c3d087e04ec4eac5650875198e3f4866308f6118426584ad02ae03c42908089157a10fc21d854b0aca45045ae813b0b0e21fc32b90fb07e618b420d90108c5b13d46ec89d517d632e4316907896bb20046ec907c82af12b43068156957b132c58e83f510be445c55e84f523f2407255ed1f921392ad65a68b312079142627a84ba880b2af43d043db836e06d4822437788c62e8c1d283350635055e044800f001603c41ed8b5d080a003c044918502b22d8430082cb0f8a0ddc34584e3099614244d8894d02ae275a284c0f1001e02242028b630c021a2c1658239047a2d9c2849129156a118411d82690586046c7b1897d1f192d9e2849129200a25f48174b63801e0224078800b07b602245b18405001e46145ae815916c12d8e0078255048e18025b0cb61001e02248c280f103ea142408d8f8b218643140c0922f09ea154c4b48d7713bd2d8607881f520592ade0788b3d1b2e2ab2202c08916c22adc5ae84050112003c30082cb047209545b181b51f792d8e08d8b610112003c30082cb047609a43458b63248611841618f4096c713247f34b618112003c078800b07b62ac2202c00f011246140fa8ff9167a3fdc2a984f5096e220444487dd080a)) (q (ReplayFast.packedGroup 6 0x46d2196c99304da064c497832d04750c064d481b7020e03c417e830105aa0c9419186cf0d1627a449f85490e310cbe0db83c7063a06640838305106d0cb61368119122606dc1a8835723020f8c0cf8107063a0c142df89a913a60bf40538843106609aa136c399072e27b449189688327264c0db819304d9090608c8b02832745c441688c50232245c11b819301da03ac0098da90116021c12b814b138a25442a689e7105a2314489878b09221a0431a89eb0ed21db42e9819b12d209043a58151136909060d3831d05d2212c1b4899c8327177c24484a5095627144f386810c5218d431989ea82330a3c1e8827b023224bc15b82af056625dc0c989690b4a248c2df867a8327260c4c981b5036e06941cb826d105e064c8d0806d1b5209044fc836f06da27ac121c36312a1064e4f3878b130606d4417882d2342064c4a8836d109609041218327065e01ec3148637133a27a44e289eb0d6a22aa0c9c983036a05f42c9859513d626141b78242823309ec4c983d1051e06dc08c8977055a0ad44c189e7032625a4051839704d620d43e889b900da01d403c89512286271208cc3c9023206641eb811908d2080c13d8993051e06d40db896901460e5c135883510621f4440f832d1ebe39bc06e82151a6212541978613137a28b44f444698066212449f432d84f6264c0db828f12d2028c1cb826b105a06ac1e8824b130615446b8832d13520c8440e884a865b260c13d8993036e0a3c4b480a3072e09ac41681ab1ae20cb415c899d06ce0c9c425432d84f608ca08cc20304f6264c1e8828f036a06dc19684691ebe092c4c1819312d235c408c446984f6264c051819312d10cb6014831503f1046640e8118832709ec4c983c91c1e248c0cf89ed0b3216fc2dd848f13a6277c23489508233041c0d581b701460e5c135832d106a20b449f88051096064c19085a7135204644ef4849806200dc8c189bc903b0dbc1b6836193d6472c4a8432d836a06dc019832d0af208541b38361103a26744da883f057220de17e89a8891f174c1e891ac88d3123c14781b5036e029c1cc826d106a20cc3e88849121a036c234877b00ea13c44c1824b1ec9200649e90428b4b0f240cf438781da17342b541a193be245c0da81b712b6269c7bc90491e2203340678ea1002a20042df81a11326248c0cf89ed070e16948b7826d106e24420d0c28902960682400c1b7036a412400a89690302200480d801d109e421a4d3c1b7050a0c244c98969052a0e5c05185a704de20cc6bf890d22de27b42de8ae092b7277c11581b722ee274c2d19087050a0c241e0899312b625a414a8f851f2e09bc2798835100a481a2e0d1770baa06dc2e083090b7627b44ef90870d9e1b4436b89e91a3a26a2333c35d069206d400081b70cce05fc70789230612410c33e904b2326182c3069049127b13c45b24667836a06dc4d3893d0c162b8c3334b0389563912571c69106ae244c00582370efe0c5c0fd885705a1269e0da81b7134e00a400e8f5f086224724d3c0f106ae0d4448981b5036e25047af891d056e10c41f1813d060a048249ec1b5036e24f4333c9411ebe247415b84ab01d6199c11b494186ae0d444898e4f16fe1eba49ec35706a2244c0da823705620f8c3bf860f0a9a116c0168303123a2b847b081fb1e9a3dac2dc84fd068224f44d3810912cd1dfe15881b5036e3d7c48e84ab01d6199e045843920811986333835d036a06dc11b8661071e0ebc8bb80c9018e006c1da8253208119861ab8351122608dc15883e30cce19841ae8349036a00040db86910efe0c1c57182e905ce0cf419f8fb920961bf42748941019205fc0ce91930a2e410a4a0c1b7036a0d7482590470d220d44006801b004645f474690010c8e04bc1ed87690ea62502571c35705a205c40058cd895c30d5c1ae8780957b002c002868b05de0b442bac57505a52ade3d98209243600fa38ac689098515162a28714879b06d41e64ab58bf62ac621d84c3098a162c481c53712052ab619983390d892aae2d885ee910f221c1f84aa58aa6254a544c181015d23c679f80671db122a62f38fda8b031074104881480af01b402b439387261602241c5fb090515ee253857a8af30a7c2bc489187ce4612447c6051559063e1f4818e8853184421447af8c1e1eba3bbc68f0eed209630888248a5b3674296450180521402427c3e700211f9e1428df08fbf11ec8bb479f893a19da3c6c27b07c51a0e15a86828dc3311c355cc170519198e23b8cd48cbf094c72646458bea11dc3be8439177a19f42518645232114d62fa828b08fe08dc33c84390562332a164c4772391056e00b86aa82af009429a40d184aa08e432d8659089e0342059d14f00850186316815b0166022400380610592132c43381b7160a055c35580f11dd9055e0ab806101660b2426580f10cbe4012164c061059115a60db81b501e24002030c00f011201842b481570166213c3318089000e0d3435586e0869b06dc1a6466380c202cc2728a8882af02cc0ab866301e2407a331c00f0112055c03080b30f3e15a63f491850ce245c20fbc0071151056e03080b303ee056c07889f904aa40b20fbc15b01e202cc80282c9099607dc030835d01e206d457080b30ad240b427887c509663bb456688888cbf134443342c981662ac20fbc0f10166055c80f415b8112) (q (ReplayFast.packedGroup 6 0x254210dc357047507160878049038a0cec489823b06ae37ea0e2c9a913260e4404e81b5036e25dc149832104d620c440f8841042a0bf40cc821b067a071210dc107006206d40db8145038b3ee4097893e833300940fc410f9352012404e8913036a06dc08782eb05ce0bbc70c899322e20e440cc826b1062207c42081c512ee0c8410a82fd05fe00c408386cf028a1c5c49f89e9021209020e4c21b12d10716024891305d60b9c70c81c5046d0666149829112ee07144c1410f9352046408788310325043e0e4893f1352014c08c835d133a0c7c0db884105fe1b3c0cc8345021e27a4120c9690da6086e1d789ec833326a40298119036e267418f884105fa041c0e4893f06ae066448983e3049606841108144839326a4029811906ae267418f81990092027448981b70352072470c83e313260a3c125826b130606844168367056a212c3c589e6839326a40298119133a0c7c07d81ab908620cc0c9c049013a06dc14582751325046602483910516264a07dc357036e043c17e8969020e04340ce85bb13bd014e500804980a603ec02482eb0331012607d89a900a601240c98119122606dc0d589b508c60e240e482e707c60eac1d6896913da06943c2821b127e0c8c084824105f9086e3c281a5135226d41c481b7043627a419286d305fe090641f884b02a20d941b0421b87621524078871903df1a4416a41c981f626a40d589b50712014c2318049122606d44ce82cf059a0c7c34a888f01e224a43b4817713d625443c381a705ba021c07b848e835703ec02981930232244c1ab823107c60b9c0d08219068224fc08c891306ae0f8c02980fb032608c417381a1044626744c181b7035615cc074892f02ee254403a80f71dad06ae2fb808905a106860ed81d90bee03f600382d081f7014c0c98119122606dc1d2819b07c60c0c1738339066e0cd44ce89e9127e25dc07d89b506ba08c416381db03b20af43038017002a1da407489eb125e1a740198e9e81f704640c983a51226014c0cd83e3067227a43c4830501f625a41c680fc83370d444f8419986a209441398247059905f648982cf09060b3207ec969034a064c1d280530092046448983e3063a0b9c19c8335133a27a404389eb01fa0d7411882c703b60af4303876881fb25a44da892902a225442ca817c81f70e940cc4053832606d40db8053050a3d7a043c1b506d61a7416f8b7280a7014c142819280a7014c0c981191226021c4b480fb135203f41f191451a16248c4ef85bf13da274c1ca86d7065e1dec3d88910830f068c16640fd86a203ec724895104720d444da83cf135206d40db8de31bbe014c02481931226010412b899d1dee05ac16e40fb80a6064c0cc8d0b063216fc2e0408780a6064c08c8913036a06dc0c081870ad24004043830507c60d444da815112a20df41c0838519b60b4c4f5904b0bee1a2c392904713da1d4c33486592089021e0da81b71bc6377c02980490326046448989a9010e0d441ae823107c6260c18e810f107e212c1b3836f06da26744f5895105d2033e2ca876a810f26a40da81b7200215a46f18ddf122626d416688d302a2412c4a8834b06fa0f8c18e89f705f9014e0c981b5036e0f141ab83ab074a0a041d689b512d23d7c4f6818102a240044a888d3091246d4825404983260a24024892f053e25dc0c9829b130608c40298087136a046448981b5036e215c1f1838104ae254407d82cd03de3d7c0678ef681f703c40cc809b82a225a2043c1b5078e0f3c1a0833b066a24fc4ce82cd01e206644b48a2301ee03ec4a889d70b1e46b2029c193009224bc14d898304620a8c4f3829f12ee046448b81c503920954129837100a60cd41a189a9059a27a48d486690c5e03c42eb85e513da147c36981a080a70124497829b130609440c981191226026a024c1930232245c48981b70356279c14e82a1130625dc0248251038a071c129899d01d603a42ef85d700a6052c111821b127e066c1f1817d12d20e944a889a901ee04247d44049832608c408c8913036a01240f782810716215c4ce82cd059e03c4345819912d2288c0438053043e24fc1f180f707022542043c0e901da021c2ef85e512a2138407e89d6809304640da81b7009203a411288f3010e0d044ce8951127e03dc7dc4049836a06dc7af8193122e01240a59001030225a41d581988357064c08c81b5036e12ac07581ab050a19ac4949177208106ae2188917023212ac07580130296064c48981b5036e0d441ab823123020f8c4c18969053225dc0298335043e088c49f89a9021240020c9c99303260a5c14a89e7048224ba0c9c99304da046448981b5036e064c497832d12d2028c1358831103e21040d5835106ae0f8c18e810f13520cd419b8977127e00cc10a410f863a06dc17e82ff021e042436789df127e0d144f486d313da16e4570424386c616546d4817c8357264c0db826d032624bc1968969014609ac41681ab023245c448989b502a22544180848913d61e1c1b2884b063a090c1f14301870208d2121c99304da0cb44b481b7032624bc051826b136a05444a88831108220b40d59171078a090c4d48301136a12244f5878706ca212c1928323091f27a41d8893e89130d8c2ca87c502f9090e4da899304da064c497832d12d2028c8b881b5036e0ea418789ed1ebe3dec47381510486) (ReplayFast.packedGroup 6 0xb9c0d4834304460c7408785b50b66175c1a881b70bee1a2c88980d30ad609b44c0896513b626644ee892b13b206943c3839b0536021a0d0c0fb06ba01240ac85b10872057410b810f0b5e16d42ea85990ba60d5c1a88913036e0f8c147824b046e452c26f82a903420bbc15f91ad14b209b40698149130225944a689db127624ac4d189d106da1e1c0528392842f0d5c1a88913057206a419a8df7229506a62eb85d3035218148d7845f002e07620d4c5d70ba646bc0ed410f86ae0d44489855107c60c0c1ab8351122615441f1821905ce043c2fa85fb05a2001c0ef410f86ae0d444898217000a043c2fb82c122c6077c11882191bf5043e4898351042e002c1ab82d105ce043a0aec04902ba16c40c9c5b308b505760db81b5208603ec1ae804902b20f9c2d785b50b6616c42eb815d2002061c7af81810542182c31791cd0cfa23bc8c8418788720a2c06480c70cf608dc00d808b0769057602485af0b6a16c42eb80fb06ae0d4448981b5036e03c40ae8b65030e0ae4095812523f6008c19e83871ebe0f8c13d891c830f03c40db81b501f60d748258de31bbe01242d785b50b66175c1ab83510692244c2f880d7209213c48a884b712ce27944cd888111060e6c46d91670e6e061c09582f5060a1b741f1832b051e021a0c3c1b5036e008c00e8f5f070e0294496415d80561dca07dc049122606d40db823b0352280407d8d7f052209ec144824101e205741f18187063241240c985b10b5e068c1b882d3208608e42fd8383237e24f416e4193809208ec0d48a0101f635fc0db81b505220904078828904f6244c0ae83e3030e0c6482481932086068c1b841938e3e12b40ac81a3019e118423b915116c90576024823b035228046bf8291048203c438f80fb036a06dc182838b04ea0b348219047067a04947dc81930b5e13340ae424181f606d40db8f5f20020a740c0824085bb16cc2d789e313ca1c944d94241836a06dc80082890e3e08e412090490546410c27a896705ba16bc28f85dd0ac10b76151871f05410a8e1c5925106e10906489869104824692150c1b7036a410c8008913209213d44b385210b86101c3b94291809208ec0d48a0101f606d40db8d7f1226412c14880f111a6336c1d28333053f01044fc42918d2a012411d81a9140203ec0da81b71afe244c148904704f60a2414e82d519b60ccc8fa429d836a06dc07a806120850a466bf8049047606a450080fb036a06dc7af81b5036e400434a891304f60a2414882d519b60ccc18d83e30efa0dfc90842918d3206d40db800b01ea3ee482184cd036e06d4821818112ca160c27085d50a6e158c164896709e62d9213ac68b19dd090e0da8f6d20d241c4807819304863f1a139c383247d09be350869b133d064e2c186b309c103ee48980fb050209dc0be819b07c505f6173830302f903ee48980fb0326001c00780f1111e27c448f826f0d160bbc303846306ee1b14375860084df03d40db826d13e224a491c80f509c625944a681511361064e07d8913036e09bc1b882cd05a627c41d285f70d1624a411c80d30496064c1f188c3066e449407484e304da26644b289731362276c495893b06be0e343c3857884df244c173823905120102136c26d19763f32136c4d50996423207dc9130d2a091c66d82d505ce0e9407d42478d2a244c44789f113f2092c12382e705de334c1d683e2848f001c34a8913059e0e941f183350112077a121c4cd16e909064b182d4842b0c1419e8120835328040d441c98a42147c29c840e819f0dc466d80cf038b15940d5c585087106a611d80490b6a342a0c9c91313e20f8c17383050599047615885b10b6619ea067c37119b6056205cd1a90cf5026e1d382d480a71774291404980922804029809b0092033c05c410f8aa20f8a067c35706a2244c18380ce81bb030458580c481730d5c1a880530092244c05c80cf9c3224dc1f140b986ba02e44c980cf07320e5c0e440cf81360cd44bb80b913260a4c19b893f03520ce44f48789063a0ae44ce835d06a2012404e81b704d6021c41689eb1096090c1b4895080a70124145809b00a60ae44ce835706a2012404e8913019e0c6418383e3046e0a3c48981b5036e37dc15782b112ee24bc4f3832708d2125c10a80dd0fa22082067c9930136014c15c899d06ae0d440678049013a244c0da81b7209208dc08783e306360abc41c811d0456277c4348800821f06d40db831d060a0ce419b8335200227a449f8977052609bc418881f10760854097870505c503ee0208238819f14b4024409b809214b404d8119135202e44c98391009245c44ce831f021e06d40db904b2086033c348823b20920d240c9883110820bf408380fa819f06dc08781b5013604648218049017245c48258171059e40041a480cf0d9e03ee27a80fb13bd046634b86e681f702740da8001036e12b48c9852102fe326c24280c8819f26a405c89930722026c4ce831f036e06ac17f40b98516012204dc10f135201240da81b7038a0a0c6ef8de3019e26d41c58389208602e419d809b12ed02e60e280491226068c70c409b836a06dc02482831bc60b5c19e82e9127e411c7dc84cd165a12d41b2887f0af21f5449781050172026a067c04912260d441ae811902ea08c418e833d05d20cec4c1893f12ee03ec14c883f10960dbc1b689eb019e)))) (q (q (ReplayFast.packedGroup 6 0xd7408e8083042e457c4c241a5809203ec1ae811d0106085c029835104a6005c922809881d3014c07d835106ae244c07483e304960692074c0e901f60d44024806d247206dc029835d023a020c10b869901a645b41738339023215942c18b291f9d03a607d8351009201b491c81b700a60d7408e8083042e1a64069916d069203a47e784d502d6447c34e8958848325fc493894a842f161421b856681d303ec1a8804900da48e4041805312ae03a412a8237130e46ec03a893281d3255c0db816b1f9d020e029811d01f60d741ab83510092244c0db81ab0482085c1f182e702320c0c1828337066a0ce4041823102ba076c0ec8605002e005491c80e9212a405c8498f0d1d3a3f3c382812f02d62992074c05301f60d5c1a88913042e0f8c024835d023a06ac1738119066a020c11881d9002e05740698339060609040db80e91e223c4c4fa8f0e81d303ec1a8804900a60d5c489821707c60d7408e81ab05ce046419a80830462076400b9239002a057419b8305060606dc07490191fa2380c74f40e981f60d44024805306ae244c10b83e306ba04740d582e702320cd4041823103b2005c91c801502ba034c19c8303069203a41378959220201ec2b584a5139509be0db875304de18ec7ea83f503ab216488e40e992f6261c34e8988810703ec1ab83511226085c1f1804906ba04740d5805305ce046419a8241071e020c0ef85f50cf9020e07d835100920d7402983571226085c1f182e7023a06ac08c823704aa247c129823d060a335c19c83030d2e00040db8005002a075406486c501d224747bb8f751d863cf426a8082842f085c0294243802e1d62120c05301f60d5c1a8891300920d7408e81ab03520f8c10bc24b0b9506a61738187860e04620aec2ef0c0e076a029c04901f60d7408e8187035603d434b835700a6067c0ae81b5036e3d7c82583510692244c0d4838f042e090413d83e3060a0b4410a833b067a00740928e8d0a0e410421c8e330e463bdc07489188483199c33d4217836e06d48249001030225bc12082f506360ce410b424185a2257436b86d312ce19044b641a981ea1a5c48981b5000206dc2f8860b034240040c081670ff223dc39c8771239a19f415583e3060e090416841a181ea06a20c3c0fb06ae0474029819f02ba06d40db8f5f06ba412c1a4804908c206640d09001030e11dc8248b65048613a428b91352085090e0ae81b5036e0684800804901f60d2408e835d2096014c7af8357033e06640c3904901ae0b5c18c83e70c5e182c3488351122617c438081250dfa1dc4339833d0e061ae439c823707c6411c476824f113e0f6c3a986a4838b0c6438041a998ea145c18c80d723f605360a681248343012407d834906ba04740ae8053033210dc1ab819f036a06dc7af818112c2412c2f8800102ce1fe447b87370afa11845b8873907321fcc3e080b1092643846f18ddf08ee2d94200843d09f213b48d84199836a06dc820418788c2244c0da8001036e11dc2368b6522a2410c2aa85ef030e40040c088070879061e07a8697036a06dc28384c1098e150c0918443003a10747464053851606840ae811d01f60d7402481a90332032401381ab038a061c33e8d190ace182c02983b2838b012407d815d03320e3c330860b0cf106ae0e28158835306840ae8023019206660da81b7033106860db81b501f605741ab83510092244c66b802303520c141f18175034208da0d4c0fb06ba012408e828b035204640ac856508fe06aa120c33f0df106a616b81b7036a03ec1ae815d20960d242f8800102fe059c3fc88f70e6e1fc43ea835706a20124489823703520f8c19f82e9208e3ee41f690451b5248e477b816b22161a6c4ab41a9836e06d407d815d0092335c01181a1855e03140ccc47f2081057608e80fb06ae0124489815d19ae067c18a828303321b342fd823710ae1d9a0aec1a10a5a05720d0c0fb06ae0124489838f050a183c348831703f608040058dfb06760b420aec285023a03ec1ae835706a2012448981b508b6183c33b84610a9a2504727800b005a00a41f1830303f60cec1a1811905a2159434586910b061d74121815d1ec23dac8a88f6482bb06d40ae81a1201a419c83784c916d506864d586d10daa26b20aec9671322028c496411d809216c42d9845b023a03ec1ab8351122608dc3c680fb009216c42d985b50b5e05740d0811d046e06a408c82f5069206d40db8305060e0ce48009049042e0a2c7af4217972606044b786d112d904760ae80fb009216c42d985b50b5e06842eb8231023a19ec158877f0192031c00d92311b5202e208ec0fb046205740d4811900920d5c1a88913060604741f141a981f601242d885b30b5e05740d0835706a20ae410b823108b6244c0da81b70cf60ac41f1833f05d21bec0d44217809216bc07d81a502ba16cc2d881a108b60ae419f86fb05d206d40db81a9a08e412438289aa834b03ec1ab83511226172c1f141a181ea1a5c2ea81a105de232a0d0c0f50d2e17541ab8351122604640d081a5066a0f8c15382b50cf506960ed8607119506862eb8231049606a20aec0490b6616c42eb80fb02ba06841eb81a5046206a612a80b8834b05740d080490b6203ec1ae815908720b9c10b81a505a2001c0449138834b17540ae85d3122603ec1ae804902b2137c0d085b10872) (q (ReplayFast.packedGroup 6 0x6b43e142ff8a960d2402242fd836606c445742e3805643e216fc69105a10ab6156822c85bb1a2c655426f84320b9c13781df0bea17dc0ff800b05a10b1600582d4858316dc28f42bf8842188c6e383fe85770bbc30380d4855f106c8f9409b8d2e03d41d0809a854309d40a4429fa3760192102c61304090a7634b80f505361ddc1e182ef21ca0eca14dc71b190e0a5e2a084c0852700b413f81fd056a454a148c379051f1da448f81a90ed90a0e33b84810f0109f619e811884eb14f42a184c084df00140038c4f03fd09ae011812684c30074090424786a6336a121c189213d090630281dc842f0e9444b41b7849608840ee41b58d160bbc2ba41a989b61c520d2c27d1771066619989f9057645c208ecc47041e471443b411b82360042074c68b05a5021e2c185b30bdd020e0358af880a70a243c64001810e014c000854b06ba1a543a78913010603a416783a90472477411d40e980a645c404180530002152c1ae86950e9e244c1d6829e8107020c02980010a960d7434a874f22e219cc8bb8199048e0b9c66d4083850a020a043c0530d2a00042a5835d04e61d32041d17100a7000448981b50106014c074813b034a04641c583570352047404341a98c1e014a0d2c1b50002020c074813b0d2e152c07a84c518b6014c18b8315061e0c0c07d85371226047422d817d0b6e0f8c1a88261046905f6307817c827741842a9905881d3014c30780e8821f2ebc279905481d3043c09d81a500a603f448987810d220c5c07482d0834b014c000854b244210ec0d282850cee08dc32691a8834b09dc0bece4f0ced04ee000854b0fbd043e087800b00a60b143d7411d850a014a087cd7f00a503f61ab8e0481d31e043098285010f07ec42b823680a7020c000854b122606d40db904b0aa641040299042810703a417381a501061a2c71e8343067203f41784083834a03a408782e70002152c0418087023a05f419a81d903b6001c2fb82391c4a0d5409d417d823a03a40878087010606941738001023208e4712813b89c6085a08ec0e9021e021c000854b036e047421d81a70d2e03d41aa411d84aa094c8d7921f08b1043e087817c810f06a40d280e905ce0c741e780010a9606dc041811d04a604ec34b80f5098a0dc408c8c29076e316c0bb8231066a0fac21d80872106111c784413b810604740d280e905ce00042a581b7034e10ec09d8893042f06dc13689db129a266434e89d9068a24ec07b8fd50aa63f3208ec1a9034a00042a581b7042e45dc21d813b046e11442c980fb237604742a98f1316523f520d4c1a501d20b9c000854b036e0954302916d03b6162c22782190351069607482e7079e06943b4876b04aa1814120821903b5069607482e7079e1a2c0d2876d04822f6418180fc834b1a2c17382bc81d3244c07481a506a20d5c1f1855104821db43b5868b05de0af2120c0010a9606dc2c8858d087606a20d2c0e9048206920d4c0fb034d06964f8875f0ed103a60d280e91226471a074c1a901d200042a581b704861f7c0d34243834a06a407485d70002152c34b80f5098a0e2c2db85b904860f241d288e7017106960d480e90002244c0db835106ae0f8c2a881a5034e00042a5890101f506960d4835712260d441f185510106092c0d282370556475a121c4c50a22143c18d41a9922609041a883570351090611d860705de1a2c489824104860b4c4f8800707c6092c0f042438482244c1a8823107c60a9c0ae424186ae0e9423140e9922603a4125825107c60a2410d40e98336244c12080e923ae08dc15591548483244c2a883e306ae381a074c0010a96244c0db8083034a069c34b80f5098a03ec10b85370bde03a425291ad11621162074c1a5042e46b40db80e8842f00042a581b7034e03ec07a86971852163c074cb4101d23c4c135909681d306dc8418f090ea603a20d3d0810aa642220d2c0010a96244c0db843b244208e411b835707c60aa4155824308be164c09d80fb023a154c84b8f1312424404264894f0c6e260208ec1b7211642448828f0a81f71a5c07a84c2810700042a58913036e426c2a9908d210a014e34b80f51561012609d89028003244c0db804901f60d441ab835d023a014c0418217034a48e413a8001034e0f8c125826f22da0a0c7879093088e261415b82408507014c07d835706a2244c0d381a987c6092c0d4426f80a603ec1ab83511226069c1f1824b06ba012406981a9a29605720d3c053023a03ec1ae835100920b9c0d3858701a6247c2b2860704aa45fc08c41a780a60b9c02480fb06ba0474041827500020d440d29239042e06dc8b68283034e0464118833502ba09bc84941a785ce0c740db82830d2e06a408c838f066a0ce41828cd7010e38f44e79092810f272c4a58997131627344b889c912c21e1c0d3839b0526021a141c1b70aca160c2998f0f2126111c13689c284eb014c08780fa81d325644e5807b1311000607d8351000203a4024835d023a020c10b869901a6069491c8275088e272a13ac1b70ea609ae223894b02d63f52000c053009203ec1ae811d0106085c1a8869901a645b40d2923906ae0d244898001036e17c469b8d3b1e263c341f6875311ee23b44ac87f9117e059c137823d0462092c31f899507c60e5c14b831d05ce26841b487a5106609ac04e80a3048a24d2137c04901f6) (ReplayFast.packedGroup 6 0x6c428d85751a29023607881ad03621a0427488030246007467f85011a1201ac0468cf9064205ac40c924d21ae029c13480ac811b03c40d981af01260234282468187fe0ec44374673887210fc1f744ed81e206b40d8802309da0bd409045f3836206b407885e907ee176c33684ad0a36048c0118af705ea1404340867309e217cc704806b0d370e6c86d8c468ce706c40d680f10bd20fdc2ed866d095a146c091802315ee0bd428083ff10d621bc88b88df229219cc34a835d22e2232413490d71c111a060d881ad01e217a41fb85db0cda12b428d8123003a2bdc17a85011a12347c2788cb110d621bc88b9149091a435c8bc8d228cdb06b40d080f10cda21bc27f80230d020ec46c04681835a06c418c812509d203c434882d506ba19b4435911710de13fc01186728bb308f42ec4673891a0ec46c9466d835a0c640d88c49024919a62308ad48ccf1a2426046618c6607a2329c1b3035e004c0494641836606b414588388c7f08242cc463b9b4605ac69f463790d6237c4534635a2161f541cc4633864220622f9cd8f09e235d22f8cadd00ee28c22ecc2090375174e13485ad864216b2276c023036606b441c84ed0185172e87083848b8317a42f683f70b8112de2ca84b68b8744743fa83968b8310b45234353836606c41a945bf836606bc5178b11148201d45fc45a986920fb22d3c3d9035e0f740d881e30412089435645a5841209222cfc3d903660f740d8801d178116666b2839a8b2b000c4444593836606bc066816b141d16461f280108af306cc0d8805b00ba080c20a88148aeb00740914569800626da2b0c00311f514de2ed85e30ac6011227fc1ad036213fa056c1b3035a06bc50680ad1411144627984fd1c85143e688812f1b4d13fe18c812089f31c143fd437d8bb6178c1e5837d008913b613489c086fb0a8c2b1436587fa000c4374353803a0172196c3e50c1a461218ec1b3035e292217ec3d907a60bcc0d781b1084a341c68d8cff05fa0b6c611861d0d590bf626a8cff042610945cf869f178d020621f85ed0bc646bc04080f1047a0bf418e83dd07b2089403081af036203d468a8def1b5638046e6812f0412304c8c48a5d101a053c2b7431d80c208f40d981ad035e06c448d80f51a2a37bc6d58d811b9a04bc1d8806b0302218c1f5924b14b50bf6030800b000e0bf407a8dee81030d4c1f385ed0bc646bc11e843f0bb606b41e983dd079606c40408365063a011411884ed003a0984427801304ce194c326837d0cee18043a1832c89db0d240d981ad1506001400980c115ce125c57383d907a60f741e58d6b1b7a366c699818102d60dfa270c4d5063d13364be84d50f4d125e0d981b1064a0e6420a9107172e0192000c00117190fe600083f889230004566440580021012247c0011581122600089468907000459f44698002257a228c0010b3d10f60008b04881300045bc4407800213fa200c0011a410fae00090ee87b700046da43b1800248ba1d7c0010f2d0eae0008a988273000409c43a980021e8a1d3c00111590e6e0008798873300043ca4397800243f21cac00122790e4e0008bf0871b00048844389800247da1c3c0010be50e16000915c8007000400142c380020b0a1c0c00121d10dfe00087ce86fb0f641ee860d044e2a3a18ec5ed0bc646bc0408365087e06cc0d8837d00ca000420a831c86fb0f641ee822686cb17b42f191af07a60f74040835307ce2e3c00982670c9a194c00f8bfd086e011411891870bf60b1c100408186a610fc0408365000201bc4a343658bda178c8d78353010201bc21b808d07a60f7413386530caa0f9c2ed80cf03561a5c1b2436f836606b457643658bda178c8d78cf906ca0004683823d036606b4684836d19f6031c13482310bb10db60008b8d155d0d96000843f0bda477c90a8c32819f0d748b891850d2a02be3378748811b0d4c040843707ce17b42f191af047a10fc046801106ca00b4013802b00020f741ec822500de152c067836d1ad636f41bb8181069230cc87e823b22f609a40578035006e46221b6c001036606b40d88c330f2a441c60981bd1ade370401b8039030227f2067c00100de152c2ed8d0719f6340c1bb8349019d0d9612d8364819f43bc16b80ce86cb0db4000806f047a0d941b780478002011a1b7c96b1bcd0d96000806f047a341c2d485db019e08c41b2436d86da0dbc684436d80de0dbc1b643778002254a1b7c28506c90db66fc8369883a0c921b2c5ed07ba08ec1b1c0b9071e182c8d4867886a717b42f18d6108a9020602282310bda178c8d7843f22ee1184040825b06a611dc1b14353a2ee11dc02283d90bda0f748d4822f06a6183c33b835d0bb60f2c102878086c30d74022435f86ba348a040d177008a08c42f685e3235e08f41e983dd04ce194c326847f01010d4e1ee83d9044a17b42f4842d035a06bc90a835316722b3c0a98bc486a7084c604408186a645dc230843f06be10241b08363010234a46ba43639a523432040c00101010d866948d3e86bf01141aa83e70c020d7c3a1867686bf176c1e587810ced0d561f3862e86a70064427434b80022a92197c66d0e8d0cb63778780865710fc1924301836606b418043278c224582192c00118650c8e1f390ea864300043d0431f800244aa18ec06f18650c065a48301146602b451043018366))) (q (ReplayFast.packedGroup 6 0x336c16b89f922e208f40e882690152341a008c0390022105407881ad0362047c401812502460d4c17a80231a4633ec052813519fd0296008841510060d4c01c81b1035a03c4091802319f600ac6868d1f036608ac056855322a213c45c180a514a504d601c8011082a0d4c03581330a960c8440c90d704d208dc11d8349026a170c67c4135836606bc0408092823f00e42f485db036606bc2748135000a00ac011801d023e343428d8cfb02320e2c03582d7069233fc0aa8cf911621414683823d07d5055667d806b0b860e042a5815188c245dc688413589d204cc01c8011082a03c40d981ad0362048417a81511a3e0d4c0328013040604d46ad415182a204cc0d681b101e2048417a80390366054c6918cf902aa0c8440c90d704d236a40608d1719f618942f54155807201ac6888a8d19f5054e00884150a02167a0a8c1ad036203c409082f5026600440348321103223840f5861d0db904d60f580690c6504ce01c8011082a14042cf8d0880730044280813302a204d401c415180220f7428083d9006205541128207026637846cf8151006a03dc0dd824882a3004410385010bb606b42f181b114ce054c0a88a7714e20d742b2813582f604d20aac501026600c400881b3035e22c469c8e0b03ce081a09ac41d1bf104ce018801101e206b40d8813302f600ac09082f50072079c1038155006a04d45334207836606bc0d88a0b006a29720f3c50107b20f741164155826605ec01c81ad036203c4015812105ea00c428083d903660f7409a822d143904d60a78598807300442ed81b3035a06bc2f181b1006e00e44fd89fd02a6054450387a913fd04ce00881b3035e06c40998135006e00e44fd81551bce22c431d4155883a004209ac3dd0a020f64018822d0266004409a8155083a379a0aac1b3035e282c00888b1083a18ea09ac011036606b40d781b1006a2974533814f02aa22c431d814f0cc204d40518d2702d6358a0aacde70cc204d450241338062004428083d9035e0f740d881b904120894099806f037600d452e815514ed06ee03781b3035e282c0aa8a2a826708241908132826b03c40d681b10d3904ce07885e90bb606b40d8880d103207ac0f482f504d208dc11e81bb05ae035c08c8af6811b0bd4553401181e214040d681b1060202340bd802b024613a4099801115ce36046b7922b111212dc246854b06c2364a008c08d00560f9418080f10a6e0042099c301013a2b9c0d881ad01e20234015812309d205ec0998dab096e152c2a9804506ba36e2099c301013a2b9c0d681b101e20234015812105ea048c274817b0a020f641e983dd079604cc6688d39064212dc40c90d70aa609a48b88d5e8267079c0d681b101e200ac090812309fe05ec2ed81b3035e178c066816b141227ec5098399026604d420187b30f76285401e807d00fe122c14c843f0872158c0228a1915c20ae42b88a1b0b260d9c103408d8602023469f8da30a0202340b58df900d203c40d981ad036210b46ba80231072048413482f50b5910b60f380310bd206cc0d785ed019a10b4509430183ce00c418084ed02bf01b42f485ed02bd13b60d981af01260dbe040850486bf01ac2df4301836206b4078802b024601b41f2801100e6100c1b7812105ea13a40bd81b3035e22c40f3850107b20f4c1ee83cb0602358c8c684ed00d618fa180c3011bde35ac26584b300d61652180c301031a132c0358e01156e0e62180c3f310c6217c88b84b31c0215d46c041e7811a0c040f38803002613a46868cff02f615e468a4301811a0c04686808d1a7e0d7c046835d1c4603c40d881ad04c20d242f485db003a13fc091851b0d2e387c27482f51b46174c26184c707e6216c42e880f11b61fd41c386df0e5a44722e9c0690b23152c2e1435f8bd2176c078801d09fe06c40d681230a361a5c1f483d907a6178c1ee804506e20d7c2b3884f047608e400a826701020bcc21c86030ce218021afc5e90bb603c400e84ff036206b4091851b0abe3842180c0f10bb60f640d683d30bc60f740d883e502f600ac09184e9060214dc573835f002a164402282390aca08ec1338cdb1b620bca2c8c5db0bc60d742b28591064a10fc21d8e268b2316442dfc553096d16466dc8579899647a21afcd15096e152c2a9835f008914de0d681b101e200ac091817b036617b42f1836f1072100c0398a7b0a6e08c422b85be860303c4015859083cf03c40d981af0126141412d81e70022052c0158d0c811b0c040d681b1011a0bd409284e90d0113b60d981af1a5622c46cd4301835a06c4078808d05ea0484011866d0bd2176c57b800504c233ec2808d6f024a13a41ff8865220e046416b81b3035e15e445885050bb235aa046c5f30a02023470086411ade01ac1d8856910de218c27483fd076611846fe84c70ce5023604685f301e206b40d884ed09d2048c01183011b0208ac037869a860302342ba886f07fa1184035803107ee17a42f6842d0ba60c02350c4c7076515d6035922a89db023440a820907fe21bc27681b3035e1a046b588b115ce48aa046c08d07ee19b42f980ad01e214040d681b10aea33ec684869d80462d44276457587d203c428081ad0362007409184e90aea004c2bc86411add15e62768ae70ad115d60d881ad01e2007409184e90a0243ac2bc8d6e815b03c42f485db035a) (q (ReplayFast.packedGroup 6 0x3932037c06d002210fc0018863189901b6037800900220204034806b083e0554282806d19f645dc2e08c0280db002420f80110102027a004c0c3002202042f185ed08ae002403685e907b206cc0d783dd116214140858123026a10d4117871d09ce0bf403941238c1a057a085c5e30bb6159c08580fb098e00442f185ed08ae06cc0d788b1018600cc6d38d1110f637aa085c5db0bc6159c06180330bd206c426f8e371b4e389c287855309962a72061c5ed0bc600440aa8456813f11fc061407786920b5c1b840718c4a0e1a022c033072a1fdc038401180220114019843b08721ca42a5855f08c201dc6c080610d2a0d74091917105aa35d4134828505ea13cc5fa8d6e80ef00cc1bb813105850116008804500d20e5c3fa872900d200cc6d38d7b02d601c60c0816105fe06ea022c0110e5201146bd803300220ddc2a58360808b0d2459a804500de0e6488381b3035e01c46a28097047a194c1084071836606bc4588d44807344a453640118bb606cc0d681af0bc6027c00880390ace01146a2831d012e13b40aa8231000a03042ed85e30ace00cc6bd806b030208b41cd8697098a1f74274850f022100e601c8011006610ec2a5809f06ee476c6934039802200cc21d854b00e21a5c07a809f036606bc04b88b109da05541bb8133047a01bc1f582d705a608c40e58c1a802301a404f82070bb6178c2b38241007206cc0d6891b00ee38dc0858e2701f60044263843d1c55042e01981ad0362154c25b8b7b02162a5a03bc033036606c42238e371c560e5c3fa80111c4e154c25b816502ce01dc0858a0680230e643ea80110bd20f642f183cb01ea1a5c26280fb098e369c273910b0c060b5c30082d10dea0c6a120c0331af606041bf816b1b4d08b67138033069638da103d1db006601b4573809f0876152c1bb8206844b13d425b42078b86358a0f3c41d249904ce6b58d0714f617046f3409f8bb6178c1a480450266159c1b883e900220f2c21c8d7f054611dc11c83d9036606bc1e9862f03a60bcc04f815502be024a0ddc18124760e5a0afd21502bd04ce02285db0bc61592067c4f3096d027e1e983dd14ad00ce00880331b9101c62ed85e313a900ce00881bb1a5e027c21f813308c2111c6e883e7019e00cc6ea81e71b8a1cac103868900e20e02103c0111b8a00cc6ea81bb1a5e027c2238dd10c060f9c06786010c1e370420d924c83cf027c21f8477026506ee067809f087e00440d981af1452194c04b8dbd1a0608f40a8c56f101a2e6a067c06f013e10fc008843b1b91027e0088dc9019e34bc04f80670375027e00880cf1a5e027c1cc8d970f7643b204fc011047a079c6de8011006637543038151013d079e008887d1b82070e1908aae813f0044019809f1ba905460088dc902a206ee5468d6682a300446cb831f02a2132c6e641518022054468180151b7a0c7c26381bb069208e411e8496837700440038d97019e34bc0198dd50d16164426141518022365c00880cf1a5e03341cc87bb02d601fa067c0111b9201b40aa84ed02a2371453d8d6700d6033c192415580260dbc3294153882a0c9209ac6870bda178c300860308a900260048504818706cc0d680c3000a141204fc2ef03c100ce00883d9036606bc1e986990066027c69788b105e5027e008803305ae365c26a8069013d04ce00884391b9104a63f68136813f004431a8d9680671a640088153026a359c019809f1a5e111c6e881330c0a20a400885e90bc600546cb84e71a0603340944133802236f4008809f1a5e00cc0a986990bd206bc2f18d9709ce0b6c3988128813f00cc21f8011026a359c0a986990bd206cc0d681af0bc6025c6cb84e7026608f40948dbd05b625f45a9880d013e0c82019c15300221a642f485e30362365c273812902aa0fd40408863225206ec69785050266004c6de8d0305b621140198a7e8377004409a8d6702f7019c0014155835e06c460e8b1901ee2a5209ac011026a05546cb806909c10556008869902a604d46cb85e90bc6139c09481af088e01dc03c8dd115de2b7416d82551b79054e00884d51b2d04d60088d2f1b2e04cc6de82db026905460088d2f0026170468141358e52004434c8d970bd2178c27381af07a606c46ed876b15021d4c6e88011077e36f40d981ad1236096c6e085050026169c6814133835e06cc4584129836606bc0d88a37142e03dc50141238c1a1a541f29171024627e42bd835d0bd20f648c28895026604d409484650d621c7209ac01107b20f2c1be831b058a0b22099c0110bd2176c1e58403177a0a8c28f41298efa1d22091c89507ca00442ed83d90bc60f2c34a835d13f20114306832d02460c6c322877d0ac61d2427586510251048e1ae80450d2a176c2f180a505aa158c0058662823f095412040cf8022109468140ad87b206cc1ee81b1045a089c010801500b900e6006803881531a541ae82d4814b0d741c5407180222b2c2888dcc807306cc0d68a44802300e407885db035a178c0d880110632068434882e3024a098416a8d151a1a13a41ae85651a46154c0a89134802304cc008835d008a234c17a80a5015a45c4054826900e102b62ed85e307ce0fa42b140a98a02054c1ae80f119b627e4479823d05ae04cc01c83d30bc6070c68381d3174609543b780ce814b04cc01c801102a60d7446982f501e2) (ReplayFast.packedGroup 6 0x71214bc603052d0b1601682c4842b03c410a429d84de0a72149c60f052507de1f381f6827f007409f411f8c0a047a10fc693078106960b3821e804b00940d2417d84ee05f20dbc015036d0df619a837c8b9712142e544ab86f212aa288c68f0a210f2e07983ca8c6b161c483408181e20202214c02108510c2629683088be7019c5af414d803a008c1d98e0f029916e627983aa8b6f008400a884e8b6b18343f745798b6e16e433e43a18b6e16e433a40bb8176322a180c301074241f4279908e874313d427e9076833f16d41d0819e875b006c064431d80c23e22186c30d04260c721bdc57913f21a1c30187650d860cfc1bd824f01f20d6c3a4823b075a01022f7c6110a26102a1c5c777062e184c1c545ed82321a5c1d983c322b113ae2d785230bba159a052c0a5033213aa193c3e5064d17a617482ed01f1178e407911915bd176e34784c48bb3154c59091f88443106c059c40101660e1a0fbc017016a07dc61c898c831b03e40c6822103b104d630287c5026a36a22e7c28b046e01cc06245cb804e33522ddc5d70b75170e00d80e101b914de431912910b6436c0f581bf05ea14da2e0c02d0c2a07f22dfc5bf1f66132c81b45bf899213547d745bb88f6465a186c30d1cf516c620d903e89571d0448f42b789560adc8d445ad81e600a434b83150b4f0e2c168459f989a47bc629459385b62fbc1058a3911ad16463ed88d68af7106c4aa45798d0e180c58b4575800a16c42da80c887170f641c545738ab201221dbc2dd1a3a0aea061c5f701850a5e2fc85f70bea0edc14b86e287b3037c100920d06c102561ec8bee8127024c650809486df1834205836f087115c62fa85fb0d91158e2fb85f50dfa1ae4168455b811217dc2a4c41b085b10b4629448188de10e2160c4110582103a09fc0f30a0e04fc09342ff89020bfa2a1c415194a1fba05ec49f017914de16b8a34822f229c08b87e311c50c2e1dc88508433184c10c830b03f510c620d8cb081db10c407684a50cb514c607a800884cb18146a1845304ca263423f84310cb50a66033829884df0c0c137452b85ce010228dc0690b8512c634a84b08a23001c002850f8c22144c26284c10937104c24d85b10b0647b408545058496468c07c4501873a07840ef833502a513fe39086a289db150453944e78b2a12ca26fc2a10a8623ac13e43ed8c4a0e3447a83ec89630d74164c2d305920b5224bcda9164e19ac6a14473888e278205ec0bd11990b26199823b059208e21e9c3d303d1047e12a811f047208dc0f09139054e0d82232c4ab094a19721cfc4c7103619d2027c679073e013a22bc425042606fc90c8622886f17dc2fa85170df910b62748ce507e510ae2128213110d107e62387fb10321a7c5e743e38c4a3ada198c6090372433458d8ad9215505ce1098421037e202487087b5114a0ffc01f803d0c42188c2958331026e05cc1eec8c70fd50f2e28a83ca87b3227c1c440c3818613121e9c0a700790f2e2fb84c50056030a1e0c55f09850126115804901f5068670781a0859b0b340888238856b0ad41dfc33501f10eee002809881d70aa4075427384e61da21cfc3ad0f0107b630681ec86fb0e740a9400980120b721b7c58b0942042a039c4a500e50d162a483450e310d861b9839f01f10d4e2e58cb0865736dc1c6431d841e3ee2186c20b1cf90c06808901b09e2405217fc471021507060e091e107e50bf65d5906509aa3efa164c3a500810b1630a83c1093616c4085429982d606ea12ec5b50b7608aa10fc1cb109d087610e821f01f1090626086bb098908be20d83ee845b002c062422785aa0b44487837301f106d61079208801300240da421780122af2108c009042d014e004805280930024024420780122ad20ccc0090331021e004808683df002446041cb8012223a0d9c00908e506c6004882a835f002439141ad80121dca0bac00902e90636004825c82cf00242984165801238620afc0091bf50556004914a82a700246fb4135801215ca099c009231d01060048040826300242ad412380122aa2088c00910ad042e00485ee81f300241f140c3801217d420985b109361304484886c815b17d43128753071a22cc47a86a315661cd204fc6b70a820ee438e830d024d022e17a84e9114d020618c81ee80e7022c918406d87ea017687d8388808b0024308858309be144c24d8aab082500ce07589ef193100460018a6880130024008807308a6017453d806d087e12240408415006601140d981b111b900ce008843f00da1224004807308a6017453d8033008b33e467d8dff008900ce0038081082a00cc02e81b30362019400a8203015a370c1dd846109d2027c16185cf08a1027e0088009086e01cc02e8a7b07ce10fc6b18d6b013e203440783f5098e12c438a818c813f21146c586030d16461a040c01100da0caa039c01100da10fc2448011087e01b400480810bda178c22f815500ba29ec18f84c707361f742828007006633fc67d84e1099606040228d1b1a2a03e4344811109d2130202ec011010217b42f1805d08be05540af850480df1f5c07f405d80e60024008845300de01b421f80c30bd206cc2f681b1002a10ac02e801b1aea18ec022407387b20f7404f8073044d027e04f806d00de004421f81b303620194061c4891a19027e0368011087e054a039c0110102))))) (q (q (q (ReplayFast.packedGroup 6 0x3c1c7868d371a763c24209852707623b0a02ac2f5011217dc105811304920ff44048054849302242fb82d105ae3c542938ec500d609221fed0db03d209a445290e10bea106c1fe862108c22caa293c47f0c8d136e07c8053180d105e4238ac88827218c437841b07fa0ffc62683f30b46122c0b785770a4e2cda1eac089005a0f2c06183d51de613a41e9c4511d990ee63018f111dd203dc78342ed8bea080c10981ff003e395a171c57b1da90ad604485f7000615a44318be107e6339c77e42a192aa3b52108c0890bf200545c741fd81b20bec6b98630822707f478c841b008a3ccc08983ff10ca43ec2bd8ede8227044c79581fd1e32106c04485f709d2130426285830421099e1f9821d8762218a108c4c7008a23fc221845f08c210e4791411383fa3c6420d80450c12044c73280151e6602242fc8a2522363bc20fec0450bf218240898e65002a02246c8413181121aea089c0451e6602242fb820f084a044c40c8811229e203c44e828d17c2188c2638f2b0e0a13042ad8f350a263c62089c425041e01143048f3301123b7c26a920b12aa21cc79a885b1de2151c87087b5114a3c640988a2681ef022417183b911f101162fa86990c062bac303804505be03dc78681131e4607f4031826908ee099c33c41fd884a204455b8ede826300f41e987568227180c78c860301ee3c3434c804505be10945758aaf128a3c8a07bc6030dae1a6402282df15d6084c30180f7098e21cc76f40f78d32011416f86d105ae2bac30182a11e56222c76f40458c0607f478c802102623c3402284c701ee1b8c79540458c062bac0fe8f19004204c4786804501ee3cac4428f2281ef180c78c8aeb0112104c06182a10a260b5c3698f34808b180c0988f0d15d6082c0fe8f190042181c04485f70d820b4416982f5073a3b7c0228f3504220f2c20980c3063607ac36984e909720f3c19a881922761f84407811307ea1b3407b8ad08423180c76f80890bee181c36082d105ea04c47868f2b15d6082c301821103d501163018edf011217dc30386c105a20bd40fe8f190bea00848f681311e1a2bac10580450d7e07ac79582119032203c88c83f50d9a4502098c60306723bc40fe8f19044e3cd40108edf056a087420b82110262203447e8f2a843b180c34c81fd1e320ad401084c7099604c432142118c062bac0fe8f1906723bc415a82271e6a008420f8303061e0bd404485f70bea105c0988f2b09ea33ac8f48881082a236c20886dd0f06321c30e81bf05ae0b4c36383790d52087410880648263107c181830f044e022409882a105da081220bc6031de23cd40fe8f1900421a6404485f523da136c20a83f310be445c6758643082e030a26dd1ed08220b0420bc50d09b6042a15ac42708e2370a0fec6990c0617d436a864303fa1954786801f0b5a0e2c77884fd1e6907f620d81fd098e47ca0fec6990daa190c0fe82d7054302242fb84c30c060b4c255829a83fb180c34c86d50c861954786801f0bee022426084c30b5e105c20d83f715d617d40df820303fe07f417a833918a6167c43588df07160c0c79a852305421b742f285390c32464403282b52376320220bc41b082d1b5630186d51e1a1b7c371c4cb1dbd1b7e575820b0836022429b83f28dab180c36a86d786723bc236ac41b09e6298c366859e8cab2bac10580890caa14dc437855a8da7082c17d8ac2848f17a412346d195d61a6430186cb1dbd1b3621f854b08763c8a365c50510121ed48708213011217dc2cd8877098e132c32184c109d22edc20986031de60f2c78d44139de20f2c78c42df9cca180c73342b5887e118421c8f250c063c8a141c4f1070e4464246400d862e057c317800d0f5d09fe62d8412840b17d407c829304fe07f415a828282bf0a1404485f7062e081416f82d506760d5c0af4413a332104a362c4f114d11b0e04485f705911aee28980c28c8f17d414582370c8e19e21b5c6a70d460dac3b0405580aa06fa35cc349059119a621f84c7087219a426046b787320e6c88390db10f11ad6406881910f11ace1cc839b220e436c1f746b187e22ffc51346ad8026213a32ad149225202242fb83ef837e06440f5433980520c5420f429b81ea1a5c26081190d8e0ce4376829a8087453c407804307dd107e04485f70bea0f661ec82d0811702242fa802d01be022c06143c9804603221c1c3830caa491a159c335067604620e7c0890bee0b5c0e7841e818f0f2415940738c2e476c23f8a010516335c11b8073018d1aa610e8d308d4b02242fb8337067a0b4234ec425221d1a6e11a811105a5099e11b8e510c8e0ac4574888d04cd089e2fa831701bf00b406f80890bee089c90682d0848f091c661830301f111f623e810a8ceb0d7433a456f80d615ba159c2b301b91a1e88c8aae8d030d0490746758bee1aa425a467386c208e2336c0670729198e51e8b468cb7181429a4653801606b2328c28101f119160038b248c831554085463f8d8a1b2c2a08d1c8b131c146c188a687b30f6416a40878a7e021a154c5891c490a9615282a90eb10b162c191ed058918ee169850105bd08be20d822f19ce0ffa2a3c02b0c0e17dc2fa8319104a0b7c28c86fd0a8e0b9c38e4505842606fa0ddc06b037505360a6811886df11dc1b744df84a214121e0c69709bd046e013811a821f041c08741c58d22) (ReplayFast.packedGroup 6 0x3c2a0e4cf2f0e0a105431188bb22520a8a0e0c0211e5e1c142fa820b1e16037c17a81c111b2229c2748411082a3b7426a82db0c7a25520e0c20304163c2c2e085f50672008487d81c9082210540e041c9913a008479787050bea072428f82c1082a187c33f83a08393175429e8539053e0722151c8451db90916731821324163b720e7c20b039e06fc40588b316663b720e7c2db1db907064aa8edc836710940e7845681ef011419f81c101ee02242fb84c30a1a140c1e585f5048a080c109820b03660bd406f8e5d0636042c2aa8f088367143428184e90366042c2aa83d31e1106ce286850309d20f2c151855f03650c6e2fa8021084e103c24f80650d4a1e0a0d9c5df1e123bb47308451084e3b1c0d98dc28547177c1518566848b011419f81c101ee091404485f7098613a418d855506d60e741e9c3cb1dda11440ab8ec6873b011419f81c101ee091404485f709860c6c2aa836b09d2180c2168f2486d701141e585f505ea037c78482fb1dd90c6e022833f038203dc122850d0a060f2c30180890bee17d408583d306360bd416882d706d61c142328457073a3972232c705011217dc17a82d105ae01141e585f505f6115c72c839d8042109c238840e86d73bcc17d8f0e86370f4c02281c10a1a140c085833f01ee091404485f7098613a41e58603085a3bcc7878ce90da635b440c881105ae08f44079107113a0464169839d0c6a0c6c23286a5066a11ac1f8843f06d511ae20a842500ca0b7a216c8a711b2238c8839149108a07ac76b43d3808a07042868503021611c42fa804501be0bd401681c10a1a140c085833f01ee091427483cb0c06370c20a84a907a61c1404588b70c45091604485f709861434281824502160a8c793440387120e4c88383d5a29206fc0f583bd85ae0afe17a8118848b155479340f7808a07041e5852501ee012479340f7808a0afc0e0833f07aa1c1401084c709d217d423580f7081e10541f9885b10be2294459862317de082c64a40f789d20f2c23584c70c0606e40448403078203dc2e58603037202242fb83bd05ea0b441b982f307ae0cec1228064877b229c46c83bd085911ae26385f501be022c17a88d911420b6c0ab842d87963b4c2288ebc87ab011415f83cb067e180c779842d07aa3c3a1e9cef310260f4a1eac5f50c06037c17a83d51e4910b601084c7079602242fb85f503c6082c67486d310320b5c407811905a60fcc1ce84150636103c1eb86a5066a01942e58244857f131c0e084e9008a0f2c19f8603057e082c1e282ed1de6399c3558ce885db062c0da8e58857f131c02283cb057e3bd4734887b1dc50afe02283cb098e0cfc30182ed008a104c04588e111b2203c44f8bef05b60a3472b41c1808a0cfc301808901860ecc0168021098e070415f4413920a39721e2cf371cd20cce21281cf0b350bb67798e6710f63b8215fcf251cc23c240da8f26838302242fb84c50766160c2ac81c102160a8e235857683830ecc2fa84771a01057e76b887b1cb903de04485f705a60b541518333078a0bca075c31901ed01561ae86c2808b0afc0758055008a057c79683391de62b9444c415f857e057c0758055011217dc0e08d4d1a923cbc18b841f05a2007c16b8e630a0a44a420941c18836132451280890bee0ce477a8317083e0b4400f82d703810afe0af80eb00aa02242fb8f191e3a3c5c30183171e36107c16884c9003e0b5c2cd8e5e82bf03ac02a815f1e323c5c30183391e363bac38284c909ea33ac440887f11b6441c36e82f50c61057e0758055008a106c0af832906723bbc382841b144a13f406c82bf10d6398c46f801f0a8e1b720afc41b1e5a0ce42788ef30b3e298c21f854b08763c92075c055011217dc2fa815f008a0bb47998f1b1e6e106c19c8ef309fa10b42cf91f3101a22e421f84c70982130c2d785230bca09d429c836b0406084c16f80eb1a610dae04485f7037e06f431082d7047a19fc16986350cb90bb60af805505da3c746ae8d590826055c1d88ece85db0154176836a885b02242fb914f101e10b21b5c3391dd6106c1b5914f101e0ffc277c3f3073f13a4350436b88360ce438285f511722384311861f042619fc72c801f083e0bd445386db09d21dc41cf83b285db0154382836b09fa106c62991f310ca21ac26a889d11be188c45382f505d90dae38280551a8234f4323817900060c844718399101a18c417a88a70db613a427d84ef0766131c18f90fb113e1a8c1f9857d0e42108c42991e706d5191e03581571d8918c604485f7083e0b4400f82d70a0a397a2a3c2f5083d0cfe02281b90c1103ae032815701d50afe10982be8383166c72c415f82be015619f80551e1a180c78785471e1607047834577889610e20e0c41b1e1e02242fb8ed709aa15ec16d885b10c6166c52181c121c21f6c72e8203047a314c27481030766232c09688ff0a7e019411b828b006510de18c84368a8f3c1c20d808909922b14387886310be3ba43ed91170a8e007476b82db249e30b40818f1109d204b432745479e0e106c264870f1dd206e472e8229085e084c9048ba706323c4219fc055067e3c642a388608ab70d4460380f88a8f180c78d820b1022441c4228ed8867f01544308811113a441c40c880f2292082c022841b037e0fcc31086230f161a7c6a9841284930cfc179405580aa)) (q (ReplayFast.packedGroup 6 0x30c02240f7882a109420880211cb5037e01c80450bf217d42fb8d95010e3bf4264808923f212c478240c390fe43ec15040bb813e00e402285f90bea17dc6ca80871dfa132405d8ef9159221fc87d828d1cb600842088415054102ee01c80450bf217d42fb8d95010e3bf42648656813f00e402285f90bea17dc6ca80871dfa1324274809f0cae3be204fc4e9007201142fc85f50bee36540438efd09922b2443f90fb051a396c01080390bf217d42fb8d95035a3bea043c0390bf217d42fb8d95010e027c77b40a1805a0b1204fc09f098e00e40068f0306723b9c022808902ae3b040358181075e396c00f841f05ea045c27484fd01863be204fc039001a3c0c19c8ee7008a2bac04485f70bea130426184e923b2027c77c80df01160bd447087e102ae2bf4760409f8b5e13a438280890bee0fdc20d8c530a4621ac13a853911be2a4c453810905ea2ddc66b82d4810f00e42fc85f50bee365404480871dce028478181a118ea145c21b8023013d028601c85f90bea17dc6ca80871dce011405082f50176135476a40bb811200e42fb82d105ae0f2c77c804517de03dc46a40a18bf217d42fb8d950072021c77383cb1df2011405d84e90d4200e402285f90bea17dc6ca80871dce0f2c77c80bb09d23bec044804500721c141e58ef91ca63c1476a857b10b6217c40788db11660e1c27f86da810f00e42fc85f50bee36540228089020e021c78180a1098e06d472d80e31df20084061852500923bea071c2fb09fa02ee31b8c5281430bec0838039008a02242fb84c1098613a42d784bb114e080c10788e11cb6453c6298ef90a060c6c08585551df5021e01c85f90bea17dc6ca80450112028477c8087098213a4629886521f60b8a043c5f90bea17dc6ca803901423be404484c7010e0b441e186fd015713a415740878206080c0448297007217e42fa85f71b2a0c4c18382f501423be426380bb0836041c0228aeb08860abc1f988ff078213a442d84c50dee436c15a808721ae02ac03282691d82038c72880f882070bd42fc85f50bee365401c80a11df201140f5881901ef203c17140bb8072396c107828d07fa216a050c0390262144c01083b31cb6131c4f98ed4808b00e457585f90bee17d47998d951e0100e6022833f0c0600e405082271e1e073c05d8f2d0262144c01083b305be131c14640bb8c0603ac77982271e1e0704444820b017603dc17a831303d635b440c823d064248fc11b80f904f22bd207bc603044e3c3c10580890bee0b54168857f06e60b5c1d180f9037e202486d8aa304d2301a05dc4ad011217dc352830705a2138c572833b17522d0c53a40a1808a0cfc301803901d6089c1fb8137014203dc77781310a2600841d98e59098e0cca050c045067e00e409b860302be082c05081c9004204c41518021026210a40af81cf0416041c0dc80890bee17d4404880d21b61f6443082f505aa0b441b982d70b421bf476e84e305e613544aa810307ae1a9419d841502120c6c207806501762cea050c1c11176073c1058425051a18843728809220e1ed486d803d15460e64050816c839304dc0af820b0c0602242fb85f51cc6144c1d981c91012436c43082f505a213b450841c9908a395a0e0d129229204a20afc2271e1604c428980210766131c0af4137826e132411381c1096a152c0e481cf051a0fd421f843b1cc1073e42d886321b644a409441c98992089c0e084b50a962cbc78441c1910221fc86d910721f604a41468e5c826f089c2fa80210bc6203440c88d5070e04a464a84c91142333443f84b50e4e19d47894129811217dc10583ee81ef1b3c7748319077100e619f8603008a17d40e08039041603dc79b8f0f0672037c77982f509ea2b9467591e91102187457d40f78072082c10981c1008a17d407b8e691cba1c14016833901be396417a84f50bc6238436e40f7804203dc2fa84c90bc61c1404485f711aa238435382d705b60b4476b82f50672229c27a8ed281ef17d47888ee305b61efc43f815715be08747674039838201142fa8039004203dc0948ee3108a178c4064129804217d42f180890bee17d440688b911c206fc0c8858881ef011401c81c1067e180c79b80f703de3c3a07bc33f0c06073c022833f0c0617d407b82f503d62064572880f2232150c1f940f7808a008404485f705aa0b441b982d7037e2034407833f0c0601140dc85f515ca0bcc1f983d70d4a0cec10a841508d6103c24f80ba8073070419f8603011217dc07b8f371cce10940e48f0f00721c343858229020e04a417a82d105ae06fc21586cb10121ed486d88a5007a00fc5518621092604dc1ee88a2825310946238d6d1586206440883670f6e2adc170803f025220f2114c33f0c063c3c0e7cef319d2101440c41c98c060ce4779888b1dc100e604485f70ff6188c17a88bb00720b4207bc1c101ee0cfc3018045037217d426481c9067200ac11481cf0e0a104c2c9824523b2142c5eb84dd0ada177c2c5858f0b1a10d45e68ad317da2f1c21984230ffe21d42244245882224942a291ed17ad073e1e28f10839307040e48ef51cd228ec77141c9899201142fa92091cb213d425982ed1102104c45288db005a037c17a8588838303dc02286431e5e091479785f5004207040e4841109d2073c777818b1e160a8c06f880905ea209a0e7c339039e) (q (ReplayFast.packedGroup 6 0x1b8202bc20b0d2e0bec0f887ab0c020b8402b83c107f9022e0948423005a0e2c7c780a11f1a0cb404588d9054a3d02094c1a902f204a20e4c7d314f904a60528128836706442cd41298c1a03d434b831300d6421c1cc8321220e206409481ec813f027c0f64179835202943068103080a01ac36780f50d2e0f940bc820b0806189430083fd205a0b8481781c903663a240108ad71dda2c247d6417980d6040c34b83e520260ec40bc886311c61894205860116fa13a436c872f0e5a0dda202c06b2066101484441a9814a012a050c32d005a028407a81a8881703d434b840a8853203c4aa8fca884f0ec41c944239ee213947b142c388a22e641614277845609dc1d9411f802a047a148c3e50c1a1a5c6ca80f505210ab60ef82ad03c10b5607a86970a2a0ecc465853f05a90a4616e82ef0c0e18fc148837080bb01741f9440b8482108a04fc2fb01ea1a5c35c809e85271d6c1c3419d833a115425084990815091e01686970c2a03d41ec830f0606154407c82eb06a20dc20d4c24703520a4a211c3b31216102a20fc2db0b350f4612a823685db1eec1cc42058c2a081214ec0f505390b5628a85b4854b0b6c3df40c7854e031a140c3d105490996348863a81a317dc0684045850201120fbc68f0a1d046e30982d481d70bb407540ad83ee0992050c0891211021e04485d0810b17dc056404b8d2e03d41f48615005a028404340278c1a0f9408d84850b960a2c0138679018a08dc253804b010a48c2209c0e10c8900ee097803a88232524064440f80062d5a206c41d000615a443184e919ca1af20c5c4fd0315101610583fd8c6633a21f7c3490a960dda1eec77d0d1a1f341e9c7490b0e1dba188c31101f1039607287588797082c65a43c580a608d21e1c35d19b50f060358b86815f042405743b9a3aa0e621d0c2091ad901ce039802307410e8e03383f8874311fc2e791da873b2ffc1b24383809e3d821bcc20f0d390d16034806b1d81044e1c39119229e13c438440af822602ba0fec41d128902be2728379015e139417f841b09620d142e381fd0c16419a1bcc2ff1ec902be05784e505fe413c39f84b103ea418a1b9c0031575044e258811314950dbe1d886c4815f1a541a2835d13f245c46e98383015d0dae76484471f250b3e37882ce86cf165425a4363911a173423f861714020a2c1b1435980d2070a1a2c05511210cfe00e86ac86730bec2284333860a0b4215ac2b3056a0dc2061ce4f01850b36140804505990ca601483150f5d0bfe03084b084fb132c1464205805a38c43d782850d0609fc33b408784fa18041878303005a0a14718808704090a4e17f8292864f2d3c1c3431b85b60faa113c5b3044d0bb607882ec862f0f948b043138a261a3c11583b30482346424d85ef1a02175c010843485e708fc1f542ed8a320c642b183268333066405442e589e212da171c6950c020b94171419994aa1a540cc42e5811206661ae819905a50b8e054808923090b8634586fe824f04848a2812685bf445c4dd424786b2091a16ac691062e0f62162c5e901d103ae0758326858313d417d8b1522ae33a215ac04104750ace0ba83570ab50abe5f091e3199d0a8e00a80088543111c036429f883a0ca214ec6970c0e0bbc16e83710c7e0af4255429780ba1f1a0dfcccf243206fa143c25513f1040e07a8697020509f634b85a684ef240468c426791661a8a050c68f014109762938534849313a426382ae8353155c0d442458876488437441eb83d6106c3fe419f833e08e2114cae90ced051e13a8146844f1bdc64b8700843b07bc84f418586f2061210ac46f08f9073e29f81ce842310e421d846d02d9073e29c83b2839340c4382902e833b16142c584be8137026c0ce41498d2e05220e0c0270819067e0cf917683731a5c07a82c8835b3f6c7f087531fb9054e1a88052829303d416482b306a20d5c0a98154828b23ac13e81488143184c35f851301421302027c47722ee06b423b84390b0a013c0a2860d0aca16cc2dd41ad8c1a11dc21c81ad0042112c0dc85d50b5e10d420541b988ee10e42c2804f028a15920afcc172229013e02784770c1a34048bb855909720dba027c14508ee18340af85d7037217bc0278438837311dc250843882bf057c597416d8ab219020afc5590aaa057a0abc44f02ad057e08585030765055e225810a809f128c02741458ca612c203dc05d07e101e61a2853b024d01d603a8a1700f22c6203ac07500f6293209bc0d701020b9c098c35701f1045e8ed861708fe16141e481970ac9044e07884b0821303d40d84103879614544bc818f0a520902020c279050e010433940f784ba252206fc06b1d85030e2fa86770cf216f43c040bb9262049a04fc0890bee11441728376810f02242fb83510d35011613b835101f100e626486f31591009601c80871dfe044c78682110072021c7328425008a044c7868025044e3cd43828aeb1dfe09bc38b83391de23b7c0a284d5025e255454f885b09c6236c0454025810e00e40898f0d06723bc477f826f008a2bac2fa8f1908362894795829d042239942178edf028a1354439812f04ce2a2c5498ecb11fe186401291a91521021e01c8aeb0bf217dc2fa8d95010e3bf404f80bb01863be427984f11dce3c0c18c808101ae1bf41b982488187037c01c85f90bea17dc6ca809f01ee) (ReplayFast.packedGroup 6 0xc9200fc2ff008a007c1fd8133065200347ad413387f604cc14f8329069a39b2099c60f07ce0ca47ac82e106ea044a00fc04502660ca41a2800d003e0dbc0888e8a826701140358010808b0bfc02780451f0e013c30780fd050a0ca40068e4d138e3d447c2823d09ea154c246822510fe01a48838ec5037a173410184cf01f1011617f8045009e0ca41a28e4d003e08f403581511d0d0116006804f02660b0c85b402980520c54022411187620da2022c0fd040217ec16482d1008a08dc08881f884030c54014820103fe049c34082cc85870bf42658fde826713d403584b709ce154c2658fe10c2a00b416184610265011618a802901e2011419e812685cb13c4142830900d60b941c0855308c240cc5fe81810a9a0eaa1ddc4f516a90eae5ed8b4a873f0f94171439d90c621bc2a443958e0e417a1c7d1a917f90e2e830862520b50046279801086fb0f8c75d417b82f602fa179c06705e50da620e886f10c61ac21b1c3e7230d002e00581b086a701a4764434d803e0d161428e4d0f5e1f9c1be823a86732ccc2c88b90865b222443184f68657084c212838707260e244079129113a18e218cc4970c0607120afc06b02bd0c5e034844709110c4e20e839d06d10726070801300b5060e0e4897c80ab1a5402a818285fb0ec432542b5803e1ab20eac0f303a90a86265829283df0f1c15041b3809215642aa81ef03660ad217dc44d09010ba61f480f321e50b5624f856a85430f5c18281f2853b0e1c264875508d10a4626482a08493000c3624247883a0e1487083ff19ce017207dc0fb222208aa10fc01f023507ce2f48a3481931074102409b800a15d404d80c883ab145c2ed41a98aa6033a040c0810352413481f80af20ae189482881d5209e3eec3f484cb08fe24541d88f6083ab06e4024834906ae0d442a5855909b6055c7dd81b303e6146c77c41b38d2e09220d4c081036641040d4905900c212c482c841b20c2189482d8fbd09960fcc43181d5245506a6052841b20c2189482d81a903ab01ac0348f63161a3bea0d9c0810366075482185b11f72091c3c987e883ab1a5c07a821f2096189482281b900920d5c1a8854b0ab2136c0ab8fb903aa092630184d905d21c4c36441d58692411c0f9857b03aa3bda10fce530492087a0d9c1b3010107160f987c4836702bc0e281b320d2106c53c8fc68367071414881b30c06125c16a8603092e0a7216aca8505f506ce345862520c6018420d855305920d34531835706a23bfc0d985cd0bd203e41828a34852318940e2829105aa17dc04482c903e60d3401242d585aa0d547df82fd060f1c1c7e242d58c4a0a4417e82d50bee0224164834903e600942ec82fa85ab18941488355092e0bf416a82fb23f221fc87d857a85f70d3477e42d5a0ca0a96383906e8523418c304906b08360d5426984f120d9099e0348394838b071413381b900920d5c1a88559054a0a42133c625037201241ab83510ab2099c152c60309b6055c174871309b20352133c0490a9606e41a4841b1f8206a428d806b1dfe0d8c7b341c5838a0a443148266852302bc7e380490a9606e41a480af083606a428d806b1e0a0d8c7b641c58c4a0714133c1b9009218d41338291053b250c58f42918092152c0dc83490a363c04012841b09aa0d544a281a908860e3c78188b9068a1184382861f051619fc33d42679a8636a4229825b1179055e0ab8210838b1894304906b06aa06e4024906d0692152c7e0841b0c4a135428d81a9036a110c03584610f910206040904d038a413c7dd838d222e132c8a081f58bc201b20e2d03f00ae03d47dd8387101e0e343fb83e70bd63d8430b91db0a9610fc88e91151df2384c7474081844207d482c841b06a6417c30583ab0b7213a48028081063207141a484d70ee2418419584af00b9091e40b8fb883e7350c2298da903e6096c31a88bc8273154c09c4103860e040a117c3490ba507d620d81f5075508561c3914f101e08ba102c4cb00b907de034816b037201241cb83490a962afa0fac39f00b907c620d805c83df08540ab8438836740247738603092d02ce20e80b283530e642b490fb09dd05e602581ef2085057e264840e823b09b46f6410385d20b42025c0270095028661d808902b5027e0af8c468117005c474408580d20ea2025c04f014a1a5c050804b010a022c0bc8f528117028402580a5010a3e3c0458f411ee203d41f282fb023a39d4010801515ae14c476382771f1a1244274809e810b02847c880f50d2e012c1f286110a26144435f8317076614c46ca854b098e3e340428f8a8143029408180a100960f94306869701ea365418990c300d6432c3128a868207028402583e50d9e183434b81031b2a0294148827709d20ce42f5819da066189481641798a5e0a7416a4129802a14c2050c04b07ca028430681ef210e144c3478d95210607d40ce81f503ee1a3c28984c1098e1afc02584091e12094c49482a90775028602583e50d9e183434b8d95014a0284844908305223f2c312908509aa0e34382875304cd02861f2860d00961a5c6ca86cf0409027e47188a68117091c0254057869206e2025c04f00ae3d8c052860d01ea012c189905e8097029402590410c1a040c8028697013d015e094808b0c1a040c0258f711ea603d434b83e500ae3e3c28981f7076600842638e750366)))) (q (q (ReplayFast.packedGroup 6 0x2940d1804b005a01dc094808d1fba3c6c0fb90a2811b012c07a83e9002a43ac0d1808d013e3cfc7eb81b90092052c1a4854b06ee3eaa04fc1f709aa1a5c0258f7d0cda10243eb90a117220b5c15e408d9e3e3b1403583a90c4a3c540d28f1880ef012c01680f50d2e01dc055808d1cfe3f7416e82ef05ea0af404f84471fb5023605581f701ea012c75290a305ba123c107808c8157068c07a86970096397c78d82dd05de0bd415e819b0dc20a3c263853280ef012c34b8699085e01dc73f8425041e3f5c0dc8049029218d45e481ad04aa0af41e891d705ce028e155836080ef068c02584d500ee01a40fb83af1d4901de26a804b1cbe1b840da89f305ea3c7477585170bd900b6052802d034603d434b83e901460054875812900ee02c47a3407781ea1a5c03b80b11d99028e01680f50d2e0fa405180ab05ba181c17782bd03360a3c8be863e8157068c07a8697019e3b82051c0f50d2e028c16e860705de0bd41b882bd03360d5c1478533155a131c07c824b02ba080c0f540a380ee068c07a86971cce00dc1ce81f504d21ee41d882f50f1e3b3408c8ef305d2074411b402d814a028c07a801503461a5c01680ab037201240d283490a96033c77283ed1dbd02ae0d1802d020a3b6a016c0a301ea0fa400a90eb03461a5c05581f7034a106c1ce8945076223dc768802d1d9502ae26a86990155028e05281a3009610bc069810501ea1a5c72b8edb083a052401b820f073a01cc3dc8e0f1d7a00f40518b3881a7034c03bc41b00ed034e26a81a30d321a5c1f480ab009215540cd80d3044e1f1c49c885b08c2438421c8bb709d20ecc47f91af08be08dc8eb86651b29089e07a8697073a0ec40398e54815702ac13b410581ea1a5c067407780d2099c2b487d709d205ac1d9822b098e152c08280770a3508967708e851f6611cc20e80d91fea3fec302862e8347005c07a818d04a608dc0d182e700a507964ba89a503ca263a10fcf311da23ca4030832283f701cc0c441d583aa31d40fd8d18817310e405c84a30cf5087679886251e55077685c8625217d07661c983c10005065612581dd054e08ca0c6c08b04a61cf42fb81d9185608dc1688335031a48120b2c16501f206540fc420188361c3c0ce41ffa16e189485941fb8baa16bc11341f987920b5441c40638a020b4a01bc03700c507d601b8c4683af0f4c3a741c980d60d4a0d4c053045208da0c9d0cb0c4a430a0c4d0a10c4a429a0bec073149643aa0bdc0530cf505e603583ba82c7006c0e441038d0a040a0afd043001b14b400640fb8512096426d40cf89220e72038c625071a23d4016c0490372152c2d44029801a033c0168071005203ec827804f20b1035638180d480e3003403880fb207e013c8204071801a01c4040415189960bf2038c15100e2013c30683e505c20e2c213407181f6057c03880af2099057e306839f00e10546306839e821f48ac4448b4680e3043c07d8151038a013c829905720a21324578807082a303ec027905302f63be2099c1f5074d046e00e884e821f417483080fd89920bf207dc00d019f0fdc04040c386b60f72058c3b1073901165ff8324806f45241ce4029801a007e0258080801b007c014800d006e01147b24037806e00a400f81e300aa05e48274055801a011201bc01f001a00a401b80450652401a01bc00d008a007c006802900aa419a014c00d112a007c0148f6b06523d3427a80611eda1234440888921c200dc5db84911cde3b0415a8f62806f00a400f802d87063d8a014c01f005200b4194900d112a01ac0d49072805b4154027905e805312b4014801f005a0ca4802402d803e00a4035889502760892014c36f003e013c030889520ae00b40149002805b013c087835e803f00340168037003d011644a8037806e225430785ad0d2e03d40258285016213ac02283b28163012c115857901f501161208044815301241f781b8808b160c0c98566806f183c0a4804508b900b6052801f805a007c7c4801f005a00dc00690bc806f00b400f8037065240aa01bc03700ab13f4035841b0ad100de016801f043900b601b801f005a0ca47a9402d805a00dc030801f00aa3e3c10f8e75143e3d0202ac02d006e007c17f8f910506154c3d580cf185e0f02016c01f006e01540308f7d1ea61854016831503fe0f64101868b1f1a178c3248f4080ab00dc030801f1efa1854016811b1f1e13d402a8f91050a1f9c3d785c504060c3c13f848d02fa21fc05880f8806f00340548037003e0bfc06183292061030e86583f7020e13cc290830902b21e72054c037003e2254054800d065240c43078061001a0a148528d0f005a0c3c13f834b02be05f41a482c5218d02a644a800d219500de367801f006e0fdc44a83290a420b9201bc061003e0a141948037203e0ca444a82850c1e1b3c030802d0b82343c13f85c504060c3c0be80f906a208d4162823d037a44a42df832c806f01ac27a803703ae114201bc037044a02a40c440b1a20e06f41a88162806f13d417a8450803f007c01b804f01623dfa01bc01f006e02c644a800d0c1e0a14726823d008a07ec10181bd22522aea022c2850476271c07e8303058e03e40618362806f013c30780fd050a0ca472689c704761aa4810823d06923a9c035818106ee15bc1cb854b101a45ec8bb843b037a118421f80b1006e) (q (ReplayFast.packedGroup 6 0x2d40af40398bfa17ec2fa806100da41f483d80390602056c16c903f120a3a5a036c10f0f36106c2bd885f222e26ec2218a4f210d0146306860b0c1e0144002826d00da3f447e68fc91fa62b1416f885e80db183c305860d00a20014136806d21324234383907a80db17d42fd860f0c161834028800504da046c83b908f0e0a106c2bd805d10b6217c87088a51166036430f862317de1a8c80a862b04060b5c84581db04c6097c036831102e1046e2fd860f0c161834028800504da138c08d907d00720c04002907d0e0a17f42fd806d0e2e2f4409440638bf617d40318170825310bc74b8425191100e63828061082e064401c411b800a1834305860f0bf617d420d8ac510be445c4dd811b116a427208dc005158a217c88b89bb1e22218c3ed841b00c22e440028f1105ae330c5ee82d30a0205dc00a816b085e2c4a028c11b025201440a080cd02960b6c26a860d0c16082c2c981558cc631dc2f090a48297033416d84d50ef1033601480cd09aa1834305839520990506028860d0c1e0204306860b01a30b6c26a85930ef242b2028c60d0c1617ec0a090652156433c796841b0416014481b80f101a10506306860b0996050415290528283139426580610c1a182c2fd81391e3642d416483490bb104e6265841b14f20bdc86341298c1a182c09481379fba3fec7f78fc3154210c2094c60d0c1617ec09481359f7e3fc47ec820b0e0a106c0c58623037e3ebc45d82d722920f2c0b841298c1a182c264812902630c1c7dd41298992183430585fb041604a47ef8779113207ac16b8fb505ea05c2094c20b09ca132430682af08363f8417e8f3f019a3f5a08dc60d0c16183c08d903f20fa41ec7e48f0705b60ce208dc60f04da1834305811b1fa23f341068fd28237106c1f9886310be1f6c88b88b3023642644dd908c8237046c5998b911e21046e16d8080821f1c1c7e940b9846e19ec15880b8821701cc8ed847f0c2e0a2c426801b0e8a19ec062864d056d01e60d8808900f1041617c843a81df131c1bd9084809b01340e040e99e1600047b940df80d2037a06ec5cd109a280412b813081a712f41c940d180d21aca067c7c502a636a2066c4c90fc9023e20d820b07be188c1f982d7011d031e07a8209083a14dc1f984c7076613a42c08bb705ea21945ad8118818703d4105839d22520f52058c5a5077a1662055c0f3067d028e11182f080f3157c3498079031d027e00a811a811b06dc00a82370472449c1b081e081170d040ed407f80d20bb48904079a2ee0914197407780e60054016c3e705d205f2002c005050e00b2036c0f105ce0cca016c00506ba066c016860705de03a42319171000e0e940ca83bf174500b6002869503360d74016806d01120b4c17381d3078901b634a8601001e0662016c35d0d2a066c0eb866f22e100961ae8695033627e48b881d7018614ac167400583c60014345860705de00b4294819b057a0bbc345806d004a001c16e80e900ea1bac15d81851c79009617786070d162e8c01281e0805b001434582ef0c0e022c10b82bd005a018416e80e905ea0d5c1a8807501ae040c07c824b02ba080c06383c10b3101d617780e905ba181c3458074805b001403682ef0d160af40168607011642e475683171e4101d631f81850eda17741db406d85de1a2c15e8607002a06dc05581e104a2239407c80b106ae2d6438d4025855a0d0c4724005805a001412a81cb02ce04d4302811f004a0f9c11b8239033609a4039805303b6080c0aa8341066a0af409380d1009e19ac0f49177103245242a5914f101e44640369141017e0c8411288f080db072419040538c0a0b9c0518dca804b00b4002811f09c6095409a80250782014c4df808d063e10fc8b691c1177e0ed403a85f080a70f041cc87b3011a3ab41bc8f88804b001412a884c800b00b400285f70bf2022400b805305920d2432d8077002a16dc0a5806d00f200944378711122a02fc7d98b23104501e61c983870752124488c806b15ca47e410f406d839201b4012821d10c60cc4077851b0bc2138203bc07f019a0414012c4910006009403586251da1014e00b802d01a600140168159011217e42718bb1033609cc00b817708b2165c03b809f00f2009c0fd89bf04010016029800480db17ac1a7836b00d900160168017000a037403f80cd019e04164448863122a02fc2f38af30c4a3ff2067c491000601ac0278355019d03362f5834f026501fe0e483a9043a1dd41be804f019a01fc077cff30c4a3fb203fc16b072e0c4c3de90a9088e01fa06ec073000b005c016800501a701dc0ec83c10f5626fc046843d05fa4312002c01708b200b4271819b0ed205640bb8597000a01e601180f103360a2c500823703f20d5c125819701a603e43c082e7060a05c42fd85ff0cfa43d423a81c7021601e40a08346800b005c016807700c2027c0cd819d0516009c500823703f60d5c12580f9020a001406e80ef0bae11d4208410585ce077c132841b040601440c9409f810a027a03bc1dd010a3c82029c0ab00ee066c02940d381ae0bac09b40778336034c11b4017802e094c0cd815b0112021c11b818d050201da069c24b043603e2067cecd1d8a395414f8ece816317742a0876d0a6502ae1739124813f3c847948f2502723b6a046cf211e523c9476d8553021d01de17380f8805b) (ReplayFast.packedGroup 6 0x17e02f800500a200040028029157239d2033c60b0e561a3c0ea40659e823f8c07e8fe680bf01540008e9880ab0034008ce4d002209bc26f4011801a0a14307879f08b5000600880010067197c006400180220004052803300fe015403680650156017a032c0a5000200cc02a806d002201fc00983e7020e05f405480e680ab02940008033095a0174073806b00a9017e80e8625202d01561fc8033014a00047e786251fa900ce18c8011802201dc02a800100663c2c74d80b900a2013c7b9907700ce0dca019c077000200cc73e803300ee000402f8011017201dc000805100ca019c79e406580ee000476b405f80062aec08b4033806601dc02a80011cba01741d18e708067004405c8051000201dc06f83f8802301dc02a800100223c3484580d107f23f3a008c0a5000201dc02a805d01ce189478980672122013c060803300520bcc008824905ae407406b909c80670294000807700aa01fc06e846d002a00e401986070146019404640338002015403b80a500fe013c06080dd08c2030c02e846d006611ec02f846d0072019411b81530471019612884df0351017e20a80150446017c032801d02860cf419b851d119e09b4892849d06160c045ea861b1971030e02e80c281bb10e48bb858508be175c0d540c381be0d92060d07f0c4a41e203bc0a5001a154458780770bae11ec1c740bf961e003205cc015034901fe0528e9d0c4a3a8a03bc00d0c1e393414280b92346137c10c878080a7076c0ae805280ab01242a581b90692000402a807700fa397428d8e7c80ef01dc028407d8ae606e4024814906a201f42f2846d0422048c25284a300ca05140d0813d15c205ea03ec049006601fc0b64001800a01440148ab9000a0144027800100520294537879080030014028802914de0014000807d00a20304002802906da00e4027800500520f9c7bf82e1097a02fc7c140c18632030203ec00500a20c64000807d018315cc0ab85e5006601fe34b814901ea073c13a806480fb00140288319009e01f47628f1700d60fe476c4001800a0144014804f00fe18940008a6f1d5100060028051005229bc002831900a200a40278001155d026e28383050249000672f80011ce501fe0028051014a013c0028029038601ac5378f8680fb00140288a6f0051014603e807300fa0f9c03c83231c26006e00d805d0516185c23f85730136031456d8051026a055a03ec07900fa0a2c03f80c100b63b6a060c0a51d6a39843128da91d5d01fe03e800d1f960d647de407d80f201fc00d800d14020a2c426805b069208f4060807d1e11030603c807f00b6009c0608efb1e2a046c79084cb09a10306500807f109a08f41a4828b003601f60b5806907320dfc3dd817f00fa032c060407f80fe18940068e991d223abc1458da906b2398203fc0a51d6a01e400680a5004e28044268349047a016c03f90890d2e029483080c3214d01fe052813700fe0e2c085813b0a35016e50083570516006c06e801315ae03842e18305027a17fc02d833b02e101fe0528e391c6a42fc79484cb00d2146c03f81cd021e158209bc0a5214d04d6182813e814308dc0ba823880830acc11d804105a501e607a8089001e280401c848680170f9c00580a100f102e63cf80b8826308fc76b4129a12608fc78740a5814a12c401c8a5e82371a5c0614117809e3f22087c627088a110420c854f1135042e0148b0d1e09038e002802700510346033805d1ee9011621f807e80730344022860b0c1a042c01c810f01c6427a087c60b0c1a00e4022810b01a2043c5378aaf00ba00047bf410f89ca043c8578f17097a0e4c312909f063242a2087ca6f01c7106c10584d1097a131c45d862301c642f466488088217042c02280050c16043c014805d20bd043e022810f0216182c08b84d109963fa208bc04514de043e0858045000a1834305905509ca429402e84bd155e3e141c981ff0632000478e410b80c212c430680450216043c0028fd7209a090c3439140821f1834022810b00ba001401484bd155e222443185e707b63cfa085c045007213c420d843117d221942639107113a0344071c3df04160b5c31187030ae1034602280050c1a183c04040cd86a20d5c26d40b580ba00a203ac47f07590116306860f016a01147b7805d20e9011602280b500721834307860b20fa01842fd84b105920d5c83f834906a205e480881ef09b603e483c80750b9a189481f84071e0d02d602280b501a203343b1843081a3182c3078a851fa503362789133086102d6022860b0c1e421c27882ff2112123444090e1086101461598a00808b0144307860d20ee106c02e8f7300d60112036d08b0c4a4242022c04506c901761458a01021601cc23f8617022e006c51f40518c1e420201cc60d0c16183c2fe85fb00a200e402e806d000a04d400284c90262132410580b51fbe06d42848e7f0b563eaa05ac20b099201843bc819103d501b6002813680bb0014306805d00da42ac83284bd157642ea036c60d0c1601b409c90a280db132c00286af122a11fc33891290052082c563405d89aa0014306860b0bfa0174014806d20ce413c0da80e31d26171c709406d800a033202ec4d501a20b6c10585930ef2055201cc26d007241dc8478fcd211a1c1420d857b00ba216c42f88a51166333c30f8bef0d46080c31582db2116))) (q (ReplayFast.packedGroup 6 0x4018804f00e60c6400180f501be0184189907680070074001804f000200c4013800d00e600bc427808f0079009e00e8019000600f400080310c0a072c12a8b0f047208dc027807306aa01dc045827b05ce01fc16e80ed023209b42718521060210bc5288c85006a2a6a00ec037007a009c302801d0032000c0ad8255161e404c8448f09109a099c034816b1ee21fdc0dd81810e66058201bc027003200f45878fca804f0064013800d1f95009e00c8003007a000400690132082009c83a83e500961834170908114764212013c0030032404c000803d084221543da87b31012219428280b701b20b5c03b9081030e421a00ec027001a009c01e826f06ba0072013c0270006006480980011f9604bc01e87cb03963c241e1826702d60b5c03740278006006480980011f9604bc01e90410f963c24133816b0fae03fc08082db01dd00762a888e713e2194200cc0190002107400e803d0c521ad48a7880f144e2edc35e83f10ade123c24585a308ce21c40b74019806e007400080a300d21ad42b78019007a3d04426802704b63c5201bc001003a1ad40fe8001006201cc00e80a3009e006401e831911e10076002803f000a3ef400cc00503c6006400f8005003200a4000803100e6416400280190052009c000803100e6000c2659005022a413200cc01d0032000435a80a3101e44642f3803d000200c403983190391007600084e50006007401b90330aa62c0435a40378002082401b809d0d6a1edc86c803b092a213411e80a900be0e4414a8271106a1f4424780da806f00740008209025e15741608019007a1ad403b856f063a3e340818f8e803b006401e801d0145006600c8001041202c403580690d2e03d4025803702363c5201bc04b007a000412d8da9109a09a401b8f7c803303d402583e9000a078c001803d000200c40398319005e3682001c003011a00f41f48065014a019c00c80050052000402580591fae031c028405980ca000400c80050052024402c8ab6812301940008019000a00a4104808d007a20441cc81e90f5a0f02032c019000603cc02580a7011a00047e590751ee2107403585610ad2131c26a84e90cce421200cc00301e60fa401e800100622134879825504b60062001c0a50006029c0469081007a0234001801d000a02aa00ec06915fe2c347904003815e0004002809100520824032808d0006132c7eb801d1e81000e0578005012200a40008065011a02e4046800100060d9c43186bd04850246057800503c6023401e800100622134145825b04b2093c00c816501e207bc87a809109c617fc0b889bf11e60792057c08d007a02bc296884d140242247e5825b0692132c2ec8f0880cb009c03280af865202348448fcb02a23dc2032c02707ca023401c803d015e3fac1708064815f009c0028029011a000426580af017301ac35a8af11f2102be0138005015d014604680051f7a041c01e862900023f9c7f48fd702e6108402840af814600a2055c0a320b102a66228000814f02fc01e408d811a024601e830500ed0236000803100e600f418c808d0052013c04886b5014607f4035848f1d89024601e80f10122029c2b981570a0e0532053c03d000200c403983190072015406f839921f60f9c170826d0519028e35b80008123213c046803d000200c4047c31900310236000803100e600f40e5860502ce095411b82390512022c0468cdf033d0236090812b00fe33f2045c03d04aa18140008031057248140ed407f867a022a036c26d06cd017e1d0800080b31094000405185ae0afc27c4047a10a421c1069074807b029402a8047007a0004018804f00e6030408880e6808f000401e80470d6a07f401e8051009600140578001006207ec3c880470ade1ad2028c005007a02bc028804f00b242bc31290a880b300f4028804f0002011c35a9119101e016431288a880b300f40278051000a02bc00080470d6a446440785e71fc10146000803d008e07f435a4047800a00f401fc001006201cc014403d814a015401f8001000a0e2c35a803d05160f6c3d5403d80aa00fc0008005071608dc11e804700d61eac013803d031100fe8448625210500f6000841d000a0e2c104828b109a1ad411e914f0f6e35b45138bb7007a00fc17a846109d2032c096810d045a09ac0ce401d80d610740f383b9014e1982000c0590c4a0004052801d00aa422400280510f5601ac03f40598002007402a9083000a014401480a515721eaa00ec05f023e0144014800100aa017c02c808d1ee2023c78480912026219c00e806d019a04f4182826106ae02ea036c23b014601b2048c00100aa0294035818107d60b5c0488371034e0a647e5409180aa00041a4837f02d63f2a047c05900aa00047b880a500d6017c04690890f8a096c6d480cf0692028c809918103020d2c1bb83eb2102152c39682d704562d1462d8118811b3dc411e8237047209a41a480cd014601ac809818107360dfc3e08169015617cc0658f090026024202cc08d046e09a403b83cf000a0144014805f0002028c05480130eb2032c02c8ab91ea50166002802904162a8c40c881100b2203c883889d01563d044228f8d0c061a2c0f6808f1ef902ae0358a8881530f04002807e81470074078813d060a049a046c25b000a014400083c100ff070c0144077819a01b611c80fb0475) (q (ReplayFast.packedGroup 6 0xa000c0010007000c0048007006614b41e040098012001e00380170016008402a8109001e006402481b90036021c2a583490956007401185cd00220034009801509b217a414d40178016008402a80070212003c00c80490372152c1a4801b003a008c01380170019006e03e801b0059002e02a80210016056c1f3801f006d008602a807300bd005e00a801380620fb43fc8083202d00462b981af0421001e00880550032422c02c8f0b002e057c012868b00420d441ab8013049a03e4003804b00ce3a6c1d8803d0019004e0088055004a1a2c010835100b23c2c11b8029087e10e421d92450132025c00980bc8053004402a803f00c90096008805500b23c2c00b815f1f9a006484580a5001e0054136818314fa1d4c11e88d511a2203c8b383f5087e00aa003c00703e5008e003833e8043001c164401f800e2ec200ec00700b500660088055003200c402e831901d1006602a80190c06125c0d980368033006402a80150042007c00e82d700ce44a44be81bd004607142b98697037201dc08c8529060a00941868949046201d403e4019847a008c00c8025800e08e411b82070c6a199432c402380aa071412e8036804302940108255047208dc302814900a500860088055015a00a2008c0550062004401c83db0019004600384b1001e00d487d80312232179c01288f5008e0d441ab834900860114256802f098e132400a855300421d440088fc907f63ea2008c00703de03e400381ef0d16019c25883e70762003487a802304f201040508fcf19260934062803b08de1b1c06b80110bba1c6a023c00705921a2c0344043800e013c0218fc90996005c78384b1001e154c2ec8ded06921d7c0234043800e106c03180570062010c2648015054639f2023cf07088e41e2022c4ad0169003e004800f00b23c4a007c045001e41fa022c04500ae3a8a022c00700a100b6016805c80770b5c098801c807311e44d78caf0a9610fc01d8025082a445c026400f809e0022003c00f000e03c407a807900c201147aa400f8c5a001c07a80610b39001e07a800f000e001405a8001000f018431680f5000e011c8464007800e10fc07a862d00c201bc01c815f1f9a13842668b8100d608f474d800d082608e2003c62d00c203d4007806f1f9a00e40af80070876024c023908d04da1cec1cc806b001a0384036406f8c5a03d4030802880cb013c83b403980c218b407a808902b600a602c8f0a801f18b400780050011003e316800900c203d4044800f0c5e00e403c868b05962bfc0148239047608f41348321103230447f8831b219d011e345803981ea022400780388023117c082400b80220014027800b008e41dc0028607002a181483c8065002e3c1a023c00b000a181c20d803104da010a005c00b0c0a013c0028607002a011c0389078808f02242fb841b0062011c8a786690085002e302800b009e0014303801520fe00c4407857b1fa901b67e68e9b083e057a01cc0390c0101a6034801480030004069406980020a72032c0010521015e00080b280970004195404780020852022c0010bd500fe0008400805700045ce402580020e32010c0010e6d00560048015208e005c7878025211a008484d802b0aa6111c08e402581ea0004025907b002a411c1f3838703fa1fe474f80490372027c5d8854b06924064041800c804300548238021211a06c40e5800a8043005482383e7005618a4010802505c500860009099009e044c83d4015802a013c83d40158002005402e8427001900567e8869701ea01240dc80210a960aa41a480f720320ddc00a800d00b60bec74f814702da04bc20e81cf14c229ac0a7840c804300fc00ac0211e1e04a400a8fd0807f06e41a8835700921a5c07883e705b222342e6807302da03e47078275013500ae84984ad007e12c4015909a807f0184846402b838a3c3c0348021211a154c0364021838a3c3c02481b9045e3f4200ac0150a96011421d401580ae146a004c00900564102004c01500124204025803f20e90026000804720820e1c4078fcb099609f40328e9920ea008419380090c22404c241908680cb00040f8406380020812023c04700c63a62023c001070a22941c99129084a01bc1098293065614143119085098e2df416b80d48057005c0234015805641d403280630d16420407a8015073901be34c8001210a1324149401581ea0ec4248801480cb42147e5800109aa0f3201fc065007e4202032c0011d320194842868901ea091a01fc03f1d31019e000839280cb000474c82971f95018e030804700a3016c02f404780020214784402b80ca3f2a00ac0511e11002600080f1005642143458009002a3f2c74c804705424202023c0010096091c83a402b800200ac840804b20ea0e1c20d84288057000434c80f10992019c06b8047052600ac74c801500c60c9a033c00105ae025484380eb03e241d2032c0010096420401084cb0c1a0c9a02fc00d00d6000a02cc0690005014602d800c807f00040648fca807b0cdc19a81628077000403d400d801a3dc201bc0df000500d60008388806300041c3400d801a3dcc79e84cb000200340998f72805f00042e4402780261a5c07a835106ae0a3c013824d01c9009e07c8aad03e5007600083e080331a5c294400d80023dc402582211edd000e1d48001803a009c0068019007a) (ReplayFast.packedGroup 0 0x3000a078c000808101c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40975 : (runProg 6 (evenMask 217) (s40975,get4 s40975 0) p40975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h34 h37 h50 h51 h52 h57 h69 h74 h77 h85 h89 h98 h116 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s40975 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3456,Z7307,(R u1 Z13 1)⟩,⟨(R Z988 u81 81),Z4741,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5500,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6422,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨(R Z270 u2 2),Z3699,(R Z7605 u37 37),(R Z270 u2 2)⟩,⟨(R u85 Z1185 85),Z4989,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u119 Z2020 119),Z5764,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2864 u55 55),(R (R Z6756 u37 37) u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3877,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1386 u25 25),Z5140,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨Z2212,(R Z5964 u74 74),Z2212,Z2212⟩,⟨Z3051,Z6956,Z3051,Z3051⟩⟩,⟨⟨(R u13 Z735 13),Z4341,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u96 Z1559 96),Z5293,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),Z6142,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3260,Z7140,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3514,Z7363,(R u65 Z118 65)⟩,⟨Z1027,Z4774,Z1027,Z1027⟩,⟨(R u52 Z1828 52),Z5634,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),Z6596,(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩⟩,⟨⟨Z303,Z3762,(R Z7771 u37 37),Z303⟩,⟨(R u32 Z1219 32),Z5047,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),Z5787,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,Z6816,Z2965,Z2965⟩⟩,⟨⟨Z559,Z3989,Z559,Z559⟩,⟨(R u32 Z1418 32),Z5173,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2239,Z6024,Z2239,Z2239⟩,⟨Z3107,(R Z7009 u37 37),Z3107,Z3107⟩⟩,⟨⟨Z775,Z4461,Z775,Z775⟩,⟨(R u96 Z1601 96),Z5345,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R Z6184 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3325,Z7170,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z173,Z3575,(R Z7493 u37 37),Z173⟩,⟨(R Z1116 u21 21),Z4859,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u34 Z1937 34),Z5692,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R Z2757 u50 50),Z6644,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z347 u69 69),Z3813,(R Z7809 u37 37),(R Z347 u69 69)⟩,⟨(R u89 Z1287 89),Z5068,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2133,Z5844,Z2133,Z2133⟩,⟨Z2992,Z6887,Z2992,Z2992⟩⟩,⟨⟨Z601,Z4113,Z601,Z601⟩,⟨(R u96 Z1456 96),Z5211,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),Z6067,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3141,(R (R Z7045 u37 37) u74 74),Z3141,Z3141⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4577,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u32 Z1640 32),Z5375,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2437 112),Z6242,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3384,(R Z7210 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z191,Z3639,(R Z7545 u37 37),Z191⟩,⟨Z1138,Z4911,Z1138,Z1138⟩,⟨Z1977,Z5727,Z1977,Z1977⟩,⟨(R u119 Z2818 119),(R Z6723 u37 37),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z380,Z3856,Z380,Z380⟩,⟨(R Z1330 u25 25),Z5100,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2185 u74 74),Z5866,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3026,(R Z6914 u74 74),Z3026,Z3026⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z4217,(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R u32 Z1521 32),Z5259,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2342,Z6100,Z2342,Z2342⟩,⟨Z3182,Z7086,Z3182,Z3182⟩⟩,⟨⟨(R Z934 u81 81),Z4681,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1657 96),Z5408,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),Z6350,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3428,(R Z7264 u74 74),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z7315,(R u65 Z23 65)⟩,⟨Z992,Z4751,Z992,Z992⟩,⟨Z1810,Z5511,Z1810,Z1810⟩,⟨(R (R Z2574 u98 98) u116 116),Z6442,(R (R Z2574 u98 98) u116 116),(R (R Z2574 u98 98) u116 116)⟩⟩,⟨⟨Z288,Z3706,(R Z7611 u37 37),Z288⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5007,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2030,Z5771,Z2030,Z2030⟩,⟨(R u113 Z2927 113),(R Z6771 u37 37),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z518,Z3881,Z518,Z518⟩,⟨Z1394,Z5144,Z1394,Z1394⟩,⟨Z2223,Z5978,Z2223,Z2223⟩,⟨Z3056,(R Z6963 u37 37),Z3056,Z3056⟩⟩,⟨⟨(R u13 Z739 13),Z4361,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u32 Z1573 32),Z5305,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),Z6151,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7145 u37 37),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3533,Z7369,(R u65 Z128 65)⟩,⟨(R Z1038 u116 116),Z4792,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1853,Z5644,Z1853,Z1853⟩,⟨Z2734,(R Z6604 u37 37),Z2734,Z2734⟩⟩,⟨⟨Z314,Z3767,Z7777,Z314⟩,⟨(R u96 Z1235 96),Z5056,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),Z5809,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6851,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z563,Z4017,Z563,Z563⟩,⟨(R u32 Z1425 32),Z5185,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),Z6032,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3114,(R Z7015 u37 37),Z3114,Z3114⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4493,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z5356,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),(R (R Z6204 u37 37) u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3331,(R Z7175 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z179,Z3613,Z7499,Z179⟩,⟨Z1121,Z4863,Z1121,Z1121⟩,⟨(R Z1948 u37 37),Z5696,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2774,Z6684,Z2774,Z2774⟩⟩,⟨⟨(R Z352 u69 69),Z3830,(R Z7816 u37 37),(R Z352 u69 69)⟩,⟨(R u89 Z1296 89),Z5072,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u34 Z2144 34),Z5851,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2996,Z6894,Z2996,Z2996⟩⟩,⟨⟨(R Z614 u74 74),Z4149,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1466,Z5225,Z1466,Z1466⟩,⟨(R u112 Z2287 112),Z6073,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3153 u117 117),(R Z7051 u74 74),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z922,Z4609,Z922,Z922⟩,⟨(R u96 Z1645 96),Z5380,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),(R Z6262 u37 37),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3392,(R Z7218 u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3645,Z7551,(R u13 (R u1 Z199 1) 13)⟩,⟨Z1148,Z4926,Z1148,Z1148⟩,⟨(R Z2002 u55 55),Z5742,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2822 119),Z6729,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z400,Z3863,Z400,Z400⟩,⟨(R u89 Z1337 89),Z5110,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2189,Z5870,Z2189,Z2189⟩,⟨Z3032,Z6919,Z3032,Z3032⟩⟩,⟨⟨Z671,Z4233,Z671,Z671⟩,⟨(R u32 Z1531 32),Z5263,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2346 u77 77),Z6108,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3206,Z7092,Z3206,Z3206⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4697,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5413,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2483 112),Z6368,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3434,(R (R Z7270 u37 37) u74 74),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3498,Z7323,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1001,Z4757,Z1001,Z1001⟩,⟨Z1815,Z5548,Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R Z6570 u37 37),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3719,Z7617,(R Z294 u69 69)⟩,⟨(R u32 Z1203 32),Z5017,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z5777,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6798 u37 37),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3886,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1398 89),Z5148,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2228,(R Z5998 u37 37),Z2228,Z2228⟩,⟨Z3082,Z6969,Z3082,Z3082⟩⟩,⟨⟨Z743,Z4397,Z743,Z743⟩,⟨(R u32 Z1577 32),Z5312,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),Z6164,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7151 u37 37),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z141,Z3539,(R Z7375 u37 37),Z141⟩,⟨(R u85 Z1070 85),Z4806,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5658,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2743,(R Z6620 u37 37),Z2743,Z2743⟩⟩,⟨⟨(R Z322 u3 3),Z3774,Z7788,(R Z322 u3 3)⟩,⟨(R u96 Z1242 96),Z5060,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5832,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2983,(R Z6860 u37 37),Z2983,Z2983⟩⟩,⟨⟨Z573,Z4033,Z573,Z573⟩,⟨(R u32 Z1432 32),Z5190,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),Z6040,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3121,Z7021,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4525,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1627 32),Z5362,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2429 112),(R Z6216 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3339,(R Z7183 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z183,Z3617,Z7534,Z183⟩,⟨(R u85 Z1126 85),Z4883,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1959,Z5706,Z1959,Z1959⟩,⟨Z2778,Z6708,Z2778,Z2778⟩⟩,⟨⟨Z359,Z3845,Z7831,Z359⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5083,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u34 Z2153 34),Z5855,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3005,Z6900,Z3005,Z3005⟩⟩,⟨⟨(R u13 Z621 13),Z4169,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5237,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u13 Z2311 13),Z6084,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3158,Z7059,Z3158,Z3158⟩⟩,⟨⟨Z926,Z4621,Z926,Z926⟩,⟨(R u96 Z1649 96),Z5393,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),Z6274,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3397,(R Z7224 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z251,Z3671,Z7565,Z251⟩,⟨(R (R Z1172 u21 21) u55 55),Z4941,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u119 Z2009 119),Z5746,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2832 119),Z6735,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3868,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1348,Z5122,Z1348,Z1348⟩,⟨Z2203,Z5879,Z2203,Z2203⟩,⟨Z3043,Z6927,Z3043,Z3043⟩⟩,⟨⟨(R u13 Z679 13),Z4277,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u32 Z1535 32),Z5267,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2350 48),Z6119,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3211,(R Z7099 u37 37),Z3211,Z3211⟩⟩,⟨⟨Z968,Z4713,Z968,Z968⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5417,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u49 Z2501 49),Z6376,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3441,(R Z7276 u74 74),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3505,Z7329,(R (R Z87 u74 74) u98 98)⟩,⟨Z1017,Z4763,Z1017,Z1017⟩,⟨(R u34 Z1820 34),Z5603,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u52 Z2646 52),Z6584,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨(R Z298 u69 69),Z3758,Z7630,(R Z298 u69 69)⟩,⟨(R u32 Z1212 32),Z5028,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),Z5782,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,(R Z6810 u37 37),Z2946,Z2946⟩⟩,⟨⟨Z548,Z3973,Z548,Z548⟩,⟨(R u89 Z1402 89),Z5158,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2235,Z6012,Z2235,Z2235⟩,⟨Z3101,Z7004,Z3101,Z3101⟩⟩,⟨⟨(R Z771 u77 77),Z4441,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1581 32),Z5336,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,(R Z6172 u74 74),Z2401,Z2401⟩,⟨Z3319,Z7157,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z161,Z3564,Z7381,Z161⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4839,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5671,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2750,(R Z6627 u37 37),Z2750,Z2750⟩⟩,⟨⟨Z334,Z3799,(R Z7798 u37 37),Z334⟩,⟨(R u89 Z1281 89),Z5064,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2110,Z5839,Z2110,Z2110⟩,⟨Z2987,Z6866,Z2987,Z2987⟩⟩,⟨⟨Z590,Z4053,Z590,Z590⟩,⟨(R u96 Z1446 96),Z5198,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),Z6050,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3131 u57 57),(R Z7037 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z883,Z4553,Z883,Z883⟩,⟨(R u32 Z1632 32),Z5370,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2433 112),(R Z6230 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3359,(R Z7202 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z187,Z3632,(R Z7539 u37 37),Z187⟩,⟨(R u85 Z1130 85),Z4903,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1973 u98 98),Z5714,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2782 u117 117),Z6715,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z374,Z3850,Z374,Z374⟩,⟨Z1325,Z5091,Z1325,Z1325⟩,⟨Z2165,Z5861,Z2165,Z2165⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6908 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u13 Z632 13),Z4181,(R u13 Z632 13),(R u13 Z632 13)⟩,⟨(R u89 Z1505 89),Z5252,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2332,Z6093,Z2332,Z2332⟩,⟨Z3167,Z7065,Z3167,Z3167⟩⟩,⟨⟨(R Z930 u81 81),Z4661,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1653 96),Z5403,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),Z6288,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3418,(R Z7258 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z263,Z3680,Z7600,Z263⟩,⟨(R u85 Z1177 85),Z4950,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2016,Z5750,Z2016,Z2016⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6745,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z472,Z3873,Z472,Z472⟩,⟨Z1378,Z5133,Z1378,Z1378⟩,⟨Z2207,Z5954,Z2207,Z2207⟩,⟨Z3047,Z6950,Z3047,Z3047⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4301,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1549 96),Z5278,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),(R Z6137 u37 37),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3235 u55 55),Z7105,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z983 u81 81),Z4732,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1770,Z5464,Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z6414,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3447,(R Z7286 u74 74),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3460,Z7311,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z989,Z4744,Z989,Z989⟩,⟨Z1796,Z5504,Z1796,Z1796⟩,⟨(R u113 Z2553 113),Z6424,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z272 u2 2),Z3701,(R Z7607 u37 37),(R Z272 u2 2)⟩,⟨(R u85 Z1186 85),Z4992,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2021,Z5765,Z2021,Z2021⟩,⟨(R Z2892 u116 116),(R Z6757 u74 74),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3878,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1388 89),Z5141,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2217,Z5966,Z2217,Z2217⟩,⟨Z3052,Z6957,Z3052,Z3052⟩⟩,⟨⟨(R u13 Z736 13),Z4349,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u96 Z1560 96),Z5298,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),Z6144,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3264,Z7142,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3527,Z7365,(R u65 Z125 65)⟩,⟨Z1029,Z4778,Z1029,Z1029⟩,⟨(R u52 (R u34 Z1830 34) 52),Z5635,(R u52 (R u34 Z1830 34) 52),(R u52 (R u34 Z1830 34) 52)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z6598,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩⟩,⟨⟨Z308,Z3763,(R Z7773 u37 37),Z308⟩,⟨(R u32 Z1221 32),Z5048,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),Z5788,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6817,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z560,Z3993,Z560,Z560⟩,⟨(R u32 Z1419 32),Z5178,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2240,Z6026,Z2240,Z2240⟩,⟨Z3108,(R Z7011 u37 37),Z3108,Z3108⟩⟩,⟨⟨Z777,Z4485,Z777,Z777⟩,⟨(R u96 Z1602 96),Z5347,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),(R Z6198 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3326,Z7171,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z174,Z3577,Z7494,Z174⟩,⟨(R Z1117 u21 21),Z4860,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u34 Z1941 34),Z5693,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2771,Z6646,Z2771,Z2771⟩⟩,⟨⟨(R Z348 u69 69),Z3823,(R Z7810 u37 37),(R Z348 u69 69)⟩,⟨(R u89 Z1290 89),Z5069,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2134,Z5848,Z2134,Z2134⟩,⟨Z2993,Z6888,Z2993,Z2993⟩⟩,⟨⟨Z611,Z4121,Z611,Z611⟩,⟨(R u96 Z1457 96),Z5217,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z6068,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3144,(R Z7046 u74 74),Z3144,Z3144⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4593,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u32 Z1642 32),Z5376,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),Z6244,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3385,(R Z7212 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z192,Z3641,Z7547,Z192⟩,⟨Z1139,Z4916,Z1139,Z1139⟩,⟨(R (R Z1998 u37 37) u55 55),Z5733,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u119 Z2819 119),Z6724,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z385,Z3857,Z385,Z385⟩,⟨(R Z1331 u25 25),Z5101,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R (R Z2186 u74 74) u98 98),Z5867,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3029,(R Z6915 u74 74),Z3029,Z3029⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z4221,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u32 Z1522 32),Z5260,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2343 u77 77),(R Z6102 u74 74),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3184,(R Z7087 u37 37),Z3184,Z3184⟩⟩,⟨⟨Z936,Z4685,Z936,Z936⟩,⟨(R u96 Z1658 96),Z5409,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),Z6351,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3430,(R (R Z7265 u37 37) u74 74),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,Z7317,(R u65 Z25 65)⟩,⟨(R u52 Z993 52),Z4752,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1812,Z5537,Z1812,Z1812⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6444,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z289,Z3708,Z7613,Z289⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5014,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u48 Z2032 48),Z5774,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6777,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z519,Z3882,Z519,Z519⟩,⟨Z1395,Z5145,Z1395,Z1395⟩,⟨Z2224,Z5980,Z2224,Z2224⟩,⟨(R u52 Z3060 52),Z6964,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u13 Z740 13),Z4385,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u32 Z1574 32),Z5306,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),Z6158,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7147 u37 37),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3534,(R Z7370 u37 37),(R u65 Z129 65)⟩,⟨(R Z1039 u116 116),Z4794,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5648,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2736,(R Z6610 u37 37),Z2736,Z2736⟩⟩,⟨⟨Z316,Z3769,Z7779,Z316⟩,⟨(R u96 Z1236 96),Z5057,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),Z5813,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2978,Z6854,Z2978,Z2978⟩⟩,⟨⟨Z564,Z4021,Z564,Z564⟩,⟨(R u32 Z1426 32),Z5186,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z6034 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,Z7017,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4501,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5357,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),(R Z6206 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3333,(R Z7179 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z180,Z3614,Z7500,Z180⟩,⟨(R u85 Z1122 85),Z4865,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1953,Z5700,Z1953,Z1953⟩,⟨Z2775,Z6686,Z2775,Z2775⟩⟩,⟨⟨Z353,Z3831,(R Z7817 u37 37),Z353⟩,⟨(R u89 Z1299 89),Z5075,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u34 Z2145 34),Z5852,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2997,Z6896,Z2997,Z2997⟩⟩,⟨⟨Z616,Z4153,Z616,Z616⟩,⟨(R u13 Z1476 13),Z5229,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2295,Z6074,Z2295,Z2295⟩,⟨(R Z3155 u117 117),(R Z7052 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z923,Z4613,Z923,Z923⟩,⟨(R u96 Z1646 96),Z5381,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),(R Z6264 u37 37),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3393,(R (R Z7219 u37 37) u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z3647,Z7558,(R u13 (R u1 Z205 1) 13)⟩,⟨(R Z1169 u21 21),Z4927,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2004,Z5743,Z2004,Z2004⟩,⟨(R u119 Z2823 119),(R Z6731 u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z403,Z3864,Z403,Z403⟩,⟨(R u89 Z1338 89),Z5116,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2197,Z5871,Z2197,Z2197⟩,⟨Z3034,Z6923,Z3034,Z3034⟩⟩,⟨⟨(R u13 Z676 13),Z4236,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u32 Z1532 32),Z5264,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2347 u77 77),Z6114,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3207,Z7093,Z3207,Z3207⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4701,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u34 Z1723 34),Z5414,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2484 112),(R Z6370 u37 37),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3436,(R (R Z7271 u37 37) u74 74),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3500,(R Z7324 u37 37),(R u65 Z62 65)⟩,⟨(R u52 Z1005 52),Z4758,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1817,Z5581,Z1817,Z1817⟩,⟨(R u113 Z2616 113),(R Z6572 u37 37),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3721,Z7624,(R Z295 u69 69)⟩,⟨(R u32 Z1206 32),Z5018,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z5778,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),Z6799,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3902,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1399 89),Z5150,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2229,(R Z6000 u37 37),Z2229,Z2229⟩,⟨Z3094,Z6970,Z3094,Z3094⟩⟩,⟨⟨Z749,Z4401,Z749,Z749⟩,⟨(R u32 Z1578 32),Z5322,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),Z6166,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7153,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3540,(R Z7376 u37 37),Z158⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4816,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1869 u116 116),Z5661,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2744,(R Z6624 u37 37),Z2744,Z2744⟩⟩,⟨⟨(R Z326 u3 3),Z3793,Z7789,(R Z326 u3 3)⟩,⟨(R u96 Z1244 96),Z5061,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5834,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R Z6861 u37 37),Z2984,Z2984⟩⟩,⟨⟨Z579,Z4037,Z579,Z579⟩,⟨(R u96 Z1440 96),Z5191,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),Z6046,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3125,Z7028,Z3125,Z3125⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4529,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1628 32),Z5363,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2430 112),(R Z6222 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3351,(R Z7185 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z184,Z3618,Z7536,Z184⟩,⟨(R u85 Z1127 85),Z4889,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1960,Z5707,Z1960,Z1960⟩,⟨Z2779,Z6712,Z2779,Z2779⟩⟩,⟨⟨Z365,Z3847,Z365,Z365⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5085,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u34 Z2154 34),Z5856,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3006,(R Z6901 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u13 Z622 13),Z4172,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u89 Z1499 89),Z5240,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u13 Z2314 13),Z6089,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3163,(R Z7060 u37 37),Z3163,Z3163⟩⟩,⟨⟨Z927,Z4629,Z927,Z927⟩,⟨(R u96 Z1650 96),Z5394,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),Z6276,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3399,(R Z7225 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z256,Z3672,Z7566,Z256⟩,⟨(R Z1173 u55 55),Z4942,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2010,Z5747,Z2010,Z2010⟩,⟨(R u119 Z2833 119),Z6739,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u65 Z447 65),Z3869,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1359 u74 74),Z5125,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2204,Z5883,Z2204,Z2204⟩,⟨Z3044,Z6929,Z3044,Z3044⟩⟩,⟨⟨(R u13 Z680 13),Z4285,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1546 96),Z5269,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2351 48),Z6120,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3232 u55 55),Z7100,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z969,Z4720,Z969,Z969⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5448,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6392,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3443,(R Z7277 u74 74),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3506,Z7330,(R u65 Z115 65)⟩,⟨Z1018,Z4767,Z1018,Z1018⟩,⟨(R u52 (R u34 Z1821 34) 52),Z5610,(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,⟨(R u52 Z2647 52),Z6590,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z299,Z3759,Z7631,Z299⟩,⟨(R u32 Z1215 32),Z5036,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),Z5784,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,Z6811,Z2958,Z2958⟩⟩,⟨⟨Z551,Z3977,Z551,Z551⟩,⟨Z1411,Z5160,Z1411,Z1411⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨(R Z3103 u116 116),Z7006,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z772 u77 77),Z4445,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1582 32),Z5337,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R Z6178 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3320,Z7164,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3566,Z7390,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4848,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5679,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2754,(R Z6628 u37 37),Z2754,Z2754⟩⟩,⟨⟨Z335,Z3800,(R Z7800 u37 37),Z335⟩,⟨(R u89 Z1283 89),Z5065,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2116,Z5840,Z2116,Z2116⟩,⟨Z2988,Z6868,Z2988,Z2988⟩⟩,⟨⟨Z591,Z4093,Z591,Z591⟩,⟨(R u96 Z1450 96),Z5201,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),Z6051,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3132,(R Z7039 u74 74),Z3132,Z3132⟩⟩,⟨⟨(R Z905 u50 50),Z4561,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u32 Z1633 32),Z5371,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2434 112),(R Z6232 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3372,(R Z7206 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z188,Z3633,(R Z7541 u37 37),Z188⟩,⟨(R u85 Z1131 85),Z4904,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1974,Z5715,Z1974,Z1974⟩,⟨(R Z2783 u117 117),Z6717,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z377,Z3852,Z377,Z377⟩,⟨Z1327,Z5092,Z1327,Z1327⟩,⟨Z2168,Z5863,Z2168,Z2168⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6909 u37 37) u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u13 Z633 13),Z4197,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R u85 Z1507 85),Z5253,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2333,Z6094,Z2333,Z2333⟩,⟨Z3179,Z7066,Z3179,Z3179⟩⟩,⟨⟨(R Z931 u81 81),Z4665,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1654 96),Z5404,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),Z6290,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3420,(R Z7260 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z267,Z3684,Z7602,Z267⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4969,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u119 Z2017 119),Z5751,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z6750 u74 74),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z475,Z3874,Z475,Z475⟩,⟨Z1380,Z5137,Z1380,Z1380⟩,⟨Z2208,Z5958,Z2208,Z2208⟩,⟨Z3048,(R Z6951 u37 37),Z3048,Z3048⟩⟩,⟨⟨(R Z721 u77 77),Z4317,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1556 96),Z5280,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),(R Z6138 u37 37),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3236 u55 55),Z7106,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z984 u81 81),Z4733,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5476,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2512 113),Z6416,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3452,(R Z7290 u74 74),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R Z7312 u37 37),(R u65 Z19 65)⟩,⟨Z990,Z4745,Z990,Z990⟩,⟨Z1798,Z5505,Z1798,Z1798⟩,⟨(R u113 Z2555 113),Z6432,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z3703,(R Z7609 u37 37),Z285⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5001,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 Z2022 119),Z5768,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2921 113),(R Z6761 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3879,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1389 89),Z5142,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2218,Z5968,Z2218,Z2218⟩,⟨(R u52 Z3054 52),Z6958,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R u13 Z737 13),Z4353,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1561 96),Z5303,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),Z6149,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7143,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,Z7367,(R u65 Z126 65)⟩,⟨Z1036,Z4779,Z1036,Z1036⟩,⟨(R u52 (R u34 Z1834 34) 52),Z5636,(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,⟨(R u49 Z2686 49),Z6600,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z309,Z3764,(R Z7774 u37 37),Z309⟩,⟨(R u96 Z1229 96),Z5052,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),Z5801,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6848 u37 37),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z561,Z4009,Z561,Z561⟩,⟨(R u32 Z1420 32),Z5183,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2241,Z6028,Z2241,Z2241⟩,⟨Z3109,(R Z7013 u37 37),Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4488,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5350,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),(R Z6200 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3327,Z7172,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z177,Z3579,Z7496,Z177⟩,⟨(R Z1119 u21 21),Z4861,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u34 Z1942 34),Z5694,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2772,Z6648,Z2772,Z2772⟩⟩,⟨⟨(R Z349 u69 69),Z3826,(R Z7811 u37 37),(R Z349 u69 69)⟩,⟨(R u89 Z1292 89),Z5070,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2135,Z5849,Z2135,Z2135⟩,⟨Z2994,Z6892,Z2994,Z2994⟩⟩,⟨⟨(R Z612 u74 74),Z4124,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1458 96),Z5221,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),(R Z6070 u37 37),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3147,(R Z7048 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z920,Z4601,Z920,Z920⟩,⟨(R u96 Z1643 96),Z5377,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),Z6258,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3388,(R Z7213 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z193,Z3642,Z7549,Z193⟩,⟨Z1140,Z4918,Z1140,Z1140⟩,⟨(R Z1999 u37 37),Z5738,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u119 Z2820 119),Z6726,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z391,Z3860,Z391,Z391⟩,⟨Z1333,Z5104,Z1333,Z1333⟩,⟨(R (R Z2187 u74 74) u98 98),Z5868,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3030,(R Z6916 u74 74),Z3030,Z3030⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z4225,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u32 Z1523 32),Z5261,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2344 u77 77),(R Z6104 u74 74),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3189,Z7088,Z3189,Z3189⟩⟩,⟨⟨Z941,Z4689,Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5410,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2481 112),Z6352,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3432,(R (R Z7267 u37 37) u74 74),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z7318,(R u65 Z27 65)⟩,⟨(R u52 Z996 52),Z4754,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1813,Z5543,Z1813,Z1813⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6446,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z292,Z3715,Z7615,Z292⟩,⟨(R u119 Z1193 119),Z5015,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2035 48),Z5775,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2930 113),Z6793,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z522,Z3884,Z522,Z522⟩,⟨Z1396,Z5146,Z1396,Z1396⟩,⟨Z2226,Z5994,Z2226,Z2226⟩,⟨(R u52 Z3061 52),Z6966,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨Z741,Z4389,Z741,Z741⟩,⟨(R u32 Z1575 32),Z5309,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),Z6160,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7149 u37 37),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R Z7372 u37 37),(R u65 Z130 65)⟩,⟨(R Z1040 u116 116),Z4796,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1866 u98 98),Z5649,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2737,(R Z6612 u37 37),Z2737,Z2737⟩⟩,⟨⟨Z320,Z3771,Z7780,Z320⟩,⟨(R u96 Z1238 96),Z5058,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,Z5815,Z2083,Z2083⟩,⟨Z2979,(R Z6856 u37 37),Z2979,Z2979⟩⟩,⟨⟨Z565,Z4025,Z565,Z565⟩,⟨(R u32 Z1430 32),Z5188,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),(R Z6036 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3119,Z7019,Z3119,Z3119⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4509,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5359,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),(R Z6208 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3335,(R (R Z7180 u37 37) u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z181,Z3615,(R Z7531 u37 37),Z181⟩,⟨(R u85 Z1124 85),Z4869,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1954,Z5702,Z1954,Z1954⟩,⟨Z2776,Z6688,Z2776,Z2776⟩⟩,⟨⟨Z354,Z3832,Z7824,Z354⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5077,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2146,Z5853,Z2146,Z2146⟩,⟨Z2998,Z6898,Z2998,Z2998⟩⟩,⟨⟨(R Z617 u74 74),Z4161,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u13 Z1482 13),Z5230,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u13 Z2305 13),Z6075,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨(R Z3156 u117 117),Z7054,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z924,Z4617,Z924,Z924⟩,⟨(R u96 Z1647 96),Z5387,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2466 48),Z6266,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3394,(R Z7220 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z247,Z3649,Z7559,Z247⟩,⟨(R (R Z1170 u21 21) u55 55),Z4932,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u119 Z2006 119),Z5744,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2830 119),Z6732,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z404,Z3865,Z404,Z404⟩,⟨(R u89 Z1340 89),Z5117,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2198,Z5872,Z2198,Z2198⟩,⟨Z3035,(R Z6924 u37 37),Z3035,Z3035⟩⟩,⟨⟨(R u13 Z677 13),Z4241,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u32 Z1533 32),Z5265,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2348,Z6116,Z2348,Z2348⟩,⟨Z3208,Z7094,Z3208,Z3208⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4705,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5415,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u112 Z2485 112),(R Z6372 u37 37),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3437,(R Z7273 u74 74),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3501,Z7325,(R u65 Z64 65)⟩,⟨Z1010,Z4760,Z1010,Z1010⟩,⟨Z1818,Z5583,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6574,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3724,Z7625,(R Z296 u69 69)⟩,⟨(R u32 Z1209 32),Z5022,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),Z5779,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6801,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z537 u3 3),Z3906,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u89 Z1400 89),Z5152,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨(R Z3099 u116 116),(R Z7001 u37 37),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z767,Z4413,Z767,Z767⟩,⟨(R u32 Z1579 32),Z5325,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),Z6168,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3317,Z7155,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z159,Z3542,Z7378,Z159⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4828,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5668,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2748,(R Z6625 u37 37),Z2748,Z2748⟩⟩,⟨⟨Z332,Z3794,Z7795,Z332⟩,⟨(R u96 Z1245 96),Z5062,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5837,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2985,(R Z6862 u37 37),Z2985,Z2985⟩⟩,⟨⟨Z580,Z4041,Z580,Z580⟩,⟨(R u96 Z1444 96),Z5192,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),Z6048,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3126 u57 57),Z7029,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4533,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1629 32),Z5368,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2431 112),(R Z6224 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3352,(R Z7186 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z185,Z3619,Z7537,Z185⟩,⟨(R u85 Z1128 85),Z4896,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z1971 u98 98),Z5712,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2780,Z6713,Z2780,Z2780⟩⟩,⟨⟨Z366,Z3848,Z366,Z366⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5086,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u34 Z2156 34),Z5857,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3009,(R Z6903 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u13 Z627 13),Z4173,(R u13 Z627 13),(R u13 Z627 13)⟩,⟨(R u85 Z1501 85),Z5242,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2326,Z6090,Z2326,Z2326⟩,⟨Z3164,Z7061,Z3164,Z3164⟩⟩,⟨⟨Z928,Z4649,Z928,Z928⟩,⟨(R u96 Z1651 96),Z5397,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),Z6282,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3412,(R Z7226 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z261,Z3675,(R Z7597 u37 37),Z261⟩,⟨(R (R Z1174 u21 21) u55 55),Z4945,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u119 Z2013 119),Z5748,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6740 u37 37),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3870,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1360,Z5127,Z1360,Z1360⟩,⟨Z2205,(R Z5887 u74 74),Z2205,Z2205⟩,⟨Z3045,Z6930,Z3045,Z3045⟩⟩,⟨⟨Z697,Z4288,Z697,Z697⟩,⟨(R u96 Z1547 96),Z5272,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),Z6134,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3233 u55 55),Z7102,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z972,Z4721,Z972,Z972⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5453,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u113 Z2506 113),Z6396,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3445,(R Z7284 u74 74),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3508,Z7331,(R u65 Z116 65)⟩,⟨Z1021,Z4768,Z1021,Z1021⟩,⟨(R u34 Z1822 34),Z5618,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u52 Z2648 52),Z6592,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z300,Z3760,Z7632,Z300⟩,⟨(R u32 Z1216 32),Z5037,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),Z5785,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,Z6813,Z2959,Z2959⟩⟩,⟨⟨Z557,Z3981,Z557,Z557⟩,⟨Z1413,Z5164,Z1413,Z1413⟩,⟨Z2237,Z6020,Z2237,Z2237⟩,⟨(R Z3104 u116 116),Z7007,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z773 u77 77),Z4449,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1599 96),Z5339,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),(R Z6180 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3321,Z7165,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3569,Z7395,(R (R Z164 u2 2) u3 3)⟩,⟨Z1095,Z4849,Z1095,Z1095⟩,⟨(R (R Z1923 u69 69) u117 117),Z5687,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R Z2755 u50 50),Z6636,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z336,Z3806,(R Z7801 u37 37),Z336⟩,⟨(R u89 Z1284 89),Z5066,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2125,Z5841,Z2125,Z2125⟩,⟨Z2989,(R Z6884 u74 74),Z2989,Z2989⟩⟩,⟨⟨Z599,Z4097,Z599,Z599⟩,⟨(R u96 Z1451 96),Z5203,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),Z6065,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3135,(R Z7040 u74 74),Z3135,Z3135⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4569,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u32 Z1636 32),Z5372,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2435 112),Z6238,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3375,(R (R Z7207 u37 37) u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z189,Z3635,(R Z7543 u37 37),Z189⟩,⟨Z1133,Z4905,Z1133,Z1133⟩,⟨(R Z1975 u98 98),Z5716,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2784 u117 117),Z6718,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z378,Z3854,Z378,Z378⟩,⟨(R Z1328 u25 25),Z5095,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R Z2183 u98 98),Z5864,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6910 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u13 Z634 13),Z4205,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5257,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2335,Z6095,Z2335,Z2335⟩,⟨Z3180,Z7067,Z3180,Z3180⟩⟩,⟨⟨(R Z932 u81 81),Z4669,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1655 96),Z5405,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),Z6292,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3424,(R Z7262 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3686,Z7603,(R Z268 u2 2)⟩,⟨Z1180,Z4981,Z1180,Z1180⟩,⟨Z2018,Z5752,Z2018,Z2018⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z6751 u74 74),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z478,Z3875,Z478,Z478⟩,⟨(R Z1381 u25 25),Z5138,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2209,Z5960,Z2209,Z2209⟩,⟨Z3049,Z6952,Z3049,Z3049⟩⟩,⟨⟨(R Z723 u74 74),Z4329,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1557 96),Z5287,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),(R Z6139 u37 37),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u119 Z3248 119),(R Z7137 u37 37),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z985 u81 81),Z4734,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5480,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2513 113),(R Z6418 u37 37),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3454,(R Z7291 u74 74),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z7313,(R u65 Z21 65)⟩,⟨Z991,Z4746,Z991,Z991⟩,⟨Z1809,Z5508,Z1809,Z1809⟩,⟨(R u113 Z2557 113),Z6440,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z287,Z3704,(R Z7610 u37 37),Z287⟩,⟨(R u85 Z1188 85),Z5002,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2025,Z5770,Z2025,Z2025⟩,⟨(R u113 Z2924 113),Z6770,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨(R u89 Z1390 89),Z5143,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2219,Z5974,Z2219,Z2219⟩,⟨Z3055,Z6962,Z3055,Z3055⟩⟩,⟨⟨(R u13 Z738 13),Z4357,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1572,Z5304,Z1572,Z1572⟩,⟨(R u112 Z2377 112),Z6150,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7144,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3531,Z7368,(R u65 Z127 65)⟩,⟨(R Z1037 u116 116),Z4789,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1851,Z5643,Z1851,Z1851⟩,⟨(R (R (R Z2705 u21 21) u37 37) u55 55),(R Z6602 u37 37),(R (R (R Z2705 u21 21) u37 37) u55 55),(R (R (R Z2705 u21 21) u37 37) u55 55)⟩⟩,⟨⟨Z310,Z3765,(R Z7775 u37 37),Z310⟩,⟨(R u96 Z1232 96),Z5053,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),Z5807,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6849,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z562,Z4013,Z562,Z562⟩,⟨(R u32 Z1424 32),Z5184,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),Z6030,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3113,(R Z7014 u37 37),Z3113,Z3113⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4489,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z5353,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),(R (R Z6202 u37 37) u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3328,(R Z7174 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z178,Z3589,Z7498,Z178⟩,⟨(R Z1120 u21 21),Z4862,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u34 Z1943 34),Z5695,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2773,Z6652,Z2773,Z2773⟩⟩,⟨⟨(R Z350 u69 69),Z3829,(R Z7815 u37 37),(R Z350 u69 69)⟩,⟨(R u89 Z1293 89),Z5071,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2136,Z5850,Z2136,Z2136⟩,⟨Z2995,(R Z6893 u37 37),Z2995,Z2995⟩⟩,⟨⟨(R Z613 u74 74),Z4148,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1463,Z5224,Z1463,Z1463⟩,⟨(R u112 Z2286 112),(R Z6072 u37 37),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3152 u117 117),(R Z7050 u74 74),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z921,Z4605,Z921,Z921⟩,⟨(R u96 Z1644 96),Z5379,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),Z6260,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3390,(R Z7214 u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3644,Z7550,(R u1 Z195 1)⟩,⟨Z1147,Z4921,Z1147,Z1147⟩,⟨(R (R Z2001 u37 37) u55 55),Z5741,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R u119 Z2821 119),Z6728,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z392,Z3861,Z392,Z392⟩,⟨(R u89 Z1335 89),Z5105,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2188 u74 74) u98 98),Z5869,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3031,Z6918,Z3031,Z3031⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4229,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u32 Z1530 32),Z5262,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2345 u77 77),Z6106,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3205,Z7090,Z3205,Z3205⟩⟩,⟨⟨(R Z958 u51 51),Z4693,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5411,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2482 112),Z6366,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3433,(R (R Z7269 u37 37) u74 74),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3496,Z7319,(R u65 Z32 65)⟩,⟨(R u52 Z999 52),Z4755,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1814,Z5547,Z1814,Z1814⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6448,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z293,Z3716,Z7616,Z293⟩,⟨Z1201,Z5016,Z1201,Z1201⟩,⟨(R u48 Z2039 48),Z5776,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),Z6797,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z3885,Z531,Z531⟩,⟨(R u89 Z1397 89),Z5147,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2227,Z5996,Z2227,Z2227⟩,⟨Z3075,Z6968,Z3075,Z3075⟩⟩,⟨⟨Z742,Z4396,Z742,Z742⟩,⟨(R u32 Z1576 32),Z5310,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),Z6162,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7150 u37 37),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z139,Z3538,(R Z7374 u37 37),Z139⟩,⟨(R Z1041 u116 116),Z4803,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5652,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2742,(R Z6618 u37 37),Z2742,Z2742⟩⟩,⟨⟨(R Z321 u3 3),Z3773,Z7781,(R Z321 u3 3)⟩,⟨(R u96 Z1241 96),Z5059,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,Z5816,Z2084,Z2084⟩,⟨Z2982,(R Z6858 u37 37),Z2982,Z2982⟩⟩,⟨⟨Z567,Z4029,Z567,Z567⟩,⟨(R u32 Z1431 32),Z5189,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),Z6038,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3120,Z7020,Z3120,Z3120⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4512,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5360,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),(R Z6214 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3337,(R Z7181 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z182,Z3616,Z7532,Z182⟩,⟨(R u85 Z1125 85),Z4875,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1958,Z5704,Z1958,Z1958⟩,⟨Z2777,Z6704,Z2777,Z2777⟩⟩,⟨⟨Z356,Z3842,Z7830,Z356⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5078,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u34 Z2150 34),Z5854,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2999,Z6899,Z2999,Z2999⟩⟩,⟨⟨(R u13 Z620 13),Z4165,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5236,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u13 Z2308 13),Z6076,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨(R Z3157 u117 117),Z7055,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z925,Z4620,Z925,Z925⟩,⟨(R u96 Z1648 96),Z5389,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2468 48),Z6268,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3395,(R Z7222 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z249,Z3651,Z7564,Z249⟩,⟨(R (R Z1171 u21 21) u55 55),Z4939,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨Z2007,Z5745,Z2007,Z2007⟩,⟨(R u119 Z2831 119),Z6734,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z405,Z3866,Z405,Z405⟩,⟨(R u89 Z1342 89),Z5120,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2199,Z5875,Z2199,Z2199⟩,⟨Z3038,Z6925,Z3038,Z3038⟩⟩,⟨⟨(R u13 Z678 13),Z4249,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u32 Z1534 32),Z5266,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2349 48),Z6118,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3210,Z7098,Z3210,Z3210⟩⟩,⟨⟨Z967,Z4709,Z967,Z967⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5416,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2487 112),Z6374,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3439,(R Z7275 u74 74),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3503,Z7327,(R u65 Z67 65)⟩,⟨Z1016,Z4761,Z1016,Z1016⟩,⟨(R u34 Z1819 34),Z5585,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u52 Z2645 52),Z6576,(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨(R Z297 u69 69),Z3756,Z7626,(R Z297 u69 69)⟩,⟨(R u32 Z1210 32),Z5024,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),Z5781,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6809,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3954,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1401 89),Z5156,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2231,Z6010,Z2231,Z2231⟩,⟨(R Z3100 u116 116),Z7002,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z768,Z4433,Z768,Z768⟩,⟨(R u32 Z1580 32),Z5330,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2399,(R Z6170 u74 74),Z2399,Z2399⟩,⟨Z3318,Z7156,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z160,Z3543,Z7380,Z160⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4831,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1899,Z5669,Z1899,Z1899⟩,⟨Z2749,(R Z6626 u37 37),Z2749,Z2749⟩⟩,⟨⟨Z333,Z3797,Z7796,Z333⟩,⟨(R u96 Z1247 96),Z5063,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5838,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2986,Z6864,Z2986,Z2986⟩⟩,⟨⟨Z588,Z4049,Z588,Z588⟩,⟨(R u96 Z1445 96),Z5197,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),Z6049,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3130 u57 57),Z7034,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1631 32),Z5369,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2432 112),(R Z6228 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3357,(R Z7187 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z186,Z3620,Z7538,Z186⟩,⟨(R u85 Z1129 85),Z4900,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1972 u98 98),Z5713,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2781 u117 117),(R Z6714 u74 74),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z372,Z3849,Z372,Z372⟩,⟨Z1307,Z5087,Z1307,Z1307⟩,⟨Z2159,Z5859,Z2159,Z2159⟩,⟨Z3018,(R Z6904 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u13 Z628 13),Z4177,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5247,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨Z2327,Z6092,Z2327,Z2327⟩,⟨Z3165,Z7063,Z3165,Z3165⟩⟩,⟨⟨Z929,Z4653,Z929,Z929⟩,⟨(R u96 Z1652 96),Z5400,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),Z6286,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3417,(R (R Z7257 u37 37) u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z262,Z3677,Z7598,Z262⟩,⟨(R u85 Z1175 85),Z4947,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u119 Z2015 119),Z5749,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6743,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z471,Z3871,Z471,Z471⟩,⟨Z1377,Z5128,Z1377,Z1377⟩,⟨Z2206,Z5951,Z2206,Z2206⟩,⟨Z3046,Z6946,Z3046,Z3046⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4293,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1548 96),Z5274,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2359 48),Z6136,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3234,Z7104,Z3234,Z3234⟩⟩,⟨⟨Z980,Z4725,Z980,Z980⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6400,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3446,(R Z7285 u74 74),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3510,(R Z7362 u37 37),(R u65 Z117 65)⟩,⟨Z1023,Z4773,Z1023,Z1023⟩,⟨(R u52 Z1824 52),Z5624,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z6594,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩⟩,⟨⟨Z302,Z3761,(R Z7769 u37 37),Z302⟩,⟨(R u32 Z1218 32),Z5039,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),Z5786,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2962,Z6815,Z2962,Z2962⟩⟩,⟨⟨Z558,Z3985,Z558,Z558⟩,⟨(R u32 Z1414 32),Z5167,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2238,Z6022,Z2238,Z2238⟩,⟨Z3105,Z7008,Z3105,Z3105⟩⟩,⟨⟨(R Z774 u77 77),Z4457,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1600 96),Z5342,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R Z6182 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3323,Z7166,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3572,Z7492,(R (R Z165 u2 2) u3 3)⟩,⟨Z1114,Z4854,Z1114,Z1114⟩,⟨Z1924,Z5688,Z1924,Z1924⟩,⟨(R Z2756 u50 50),Z6642,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z346,Z3810,(R Z7802 u37 37),Z346⟩,⟨(R u89 Z1286 89),Z5067,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2131,Z5843,Z2131,Z2131⟩,⟨Z2990,Z6885,Z2990,Z2990⟩⟩,⟨⟨Z600,Z4101,Z600,Z600⟩,⟨(R u96 Z1452 96),Z5205,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),Z6066,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3138,(R Z7044 u74 74),Z3138,Z3138⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4573,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u32 Z1638 32),Z5374,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2436 112),Z6240,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3380,(R Z7208 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z190,Z3637,(R Z7544 u37 37),Z190⟩,⟨Z1134,Z4910,Z1134,Z1134⟩,⟨(R Z1976 u98 98),Z5720,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2785 u117 117),Z6722,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z379,Z3855,Z379,Z379⟩,⟨(R Z1329 u25 25),Z5097,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2184 u74 74) u98 98),Z5865,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6912 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u13 Z638 13),Z4212,(R u13 Z638 13),(R u13 Z638 13)⟩,⟨(R u32 Z1520 32),Z5258,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2338,Z6098,Z2338,Z2338⟩,⟨Z3181,Z7082,Z3181,Z3181⟩⟩,⟨⟨(R Z933 u81 81),Z4673,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1656 96),Z5407,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),Z6349,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3427,(R Z7263 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3697,Z7604,(R Z269 u2 2)⟩,⟨(R u119 Z1181 119),Z4984,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2019 119),Z5760,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2840,(R Z6755 u74 74),Z2840,Z2840⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3876,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1382 u25 25),Z5139,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2211,(R Z5962 u74 74),Z2211,Z2211⟩,⟨Z3050,Z6954,Z3050,Z3050⟩⟩,⟨⟨Z724,Z4333,Z724,Z724⟩,⟨(R u96 Z1558 96),Z5292,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),(R Z6140 u37 37),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u119 Z3254 119),Z7138,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z986 u81 81),Z4740,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5499,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2518 113),(R Z6420 u37 37),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3455,(R Z7292 u74 74),Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40975 ok40975)
