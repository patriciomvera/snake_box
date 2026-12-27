import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s24018 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 918817891968114712) (lf 548875) (lf 548875)) (node (lf 4228243471) (lf 16510099574) (lf 4228243471) (lf 4228243471)) (node (lf 133605092925651) (lf 8781596042767016542276) (lf 133605092925651) (lf 133605092925651)) (lf 66528306077753)) (node (node (lf 7527046286980775231620) (lf 1135017070347386952) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711622839) (lf 9224317869750525509644) (lf 16711622839) (lf 16711622839)) (lf 9076798002144061571222) (lf 3547567)) (node (node (lf 84628054252200188107210772) (lf 6863008536317934354460) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564849) (lf 16375513108) (lf 1564849) (lf 1564849)) (lf 1826911) (lf 3227955)) (node (node (lf 8191075032088930599054) (lf 9298113888429124780108) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128106595131529) (lf 130852219371546) (lf 128106595131529) (lf 128106595131529)) (lf 15772262573) (lf 3342691))) (node (node (node (lf 22541666230281) (lf 927827290380328988) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670225) (lf 84671522357256) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158293) (lf 8781695123058330501190) (lf 64327135158293) (lf 64327135158293)) (lf 1702428286225432634)) (node (node (lf 927828394321764490) (lf 8043465042451602014224) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 138001528610971) (lf 9224254820455253835790) (lf 138001528610971) (lf 138001528610971)) (lf 14564368585) (lf 3457297)) (node (node (lf 50031738707979) (lf 8043735265026314502172) (lf 50031738707979) (lf 50031738707979)) (node (lf 1613893) (lf 1071939182068547606) (lf 1613893) (lf 1613893)) (lf 1826975) (lf 3293509)) (node (node (lf 12080971908) (lf 1098966829160628236) (lf 12080971908) (lf 12080971908)) (node (lf 14027432077) (lf 1107993268392067110) (lf 14027432077) (lf 14027432077)) (lf 16040943823) (lf 3277173))) (node (node (node (lf 900812294652502148) (lf 981891931754414110) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 168229171806259) (lf 7231763265011608305676) (lf 168229171806259) (lf 168229171806259)) (node (lf 1098997070630109380) (lf 137455329034356) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1139548161054572732)) (node (node (lf 7674638256168252833928) (lf 6862900447727854010392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107381) (lf 82466727706644) (lf 12685107381) (lf 12685107381)) (lf 121510733439131) (lf 3473689)) (node (node (lf 51129237069845) (lf 7527109338470707314718) (lf 51129237069845) (lf 51129237069845)) (node (lf 1468216364308684866) (lf 115458787917846) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1777825) (lf 3457359)) (node (node (lf 15637815465) (lf 10335821850) (lf 15637815465) (lf 15637815465)) (node (lf 131405532684431) (lf 1126035154961088550) (lf 131405532684431) (lf 131405532684431)) (lf 16577880275) (lf 3391869))) (node (node (node (lf 42334217707533) (lf 963877534318641198) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669463) (lf 882782497342373900) (lf 135802102669463) (lf 135802102669463)) (lf 119311441748167) (lf 1056881)) (node (node (lf 47832447000599) (lf 7895918118056491204636) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325087) (lf 409620) (lf 12819325087) (lf 12819325087)) (lf 6241820749) (lf 3309863)) (node (node (lf 17044242358287) (lf 8043618178033072422952) (lf 17044242358287) (lf 17044242358287)) (node (lf 57729259970569) (lf 882790193923670042) (lf 57729259970569) (lf 57729259970569)) (lf 136904835670185) (lf 3440987)) (node (node (lf 1342130966965354506) (lf 13154656324) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 7583965201) (lf 1071972167417741362) (lf 7583965201) (lf 7583965201)) (lf 205616728432694) (lf 900827137522073616)))) (node (node (node (node (lf 1597573) (lf 963853888912908312) (lf 1597573) (lf 1597573)) (node (lf 131404458745999) (lf 1098993768604794962) (lf 131404458745999) (lf 131404458745999)) (node (lf 120410953375891) (lf 9076870048736472842308) (lf 120410953375891) (lf 120410953375891)) (lf 136905775456441)) (node (node (lf 43432789811215) (lf 963883583041880142) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416524441) (lf 9224479999337111142412) (lf 12416524441) (lf 12416524441)) (lf 5973401685) (lf 3293449)) (node (node (lf 828750302635278472) (lf 7527109337371195686940) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548449) (lf 1099005860212703252) (lf 1548449) (lf 1548449)) (lf 6376054863) (lf 3391797)) (node (node (lf 1318945) (lf 134151224172660) (lf 1318945) (lf 1318945)) (node (lf 8560262142083443769480) (lf 9002956948562189631514) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16980222125) (lf 3309929))) (node (node (node (lf 1188989885655154697) (lf 963877533110681628) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879702697) (lf 1107960283043086344) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632900) (lf 127557442535506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846250203)) (node (node (lf 1187857) (lf 8043483056850111528976) (lf 1187857) (lf 1187857)) (node (lf 137451571470490) (lf 115458251046926) (lf 137451571470490) (lf 137451571470490)) (lf 14564270233) (lf 3195157)) (node (node (lf 87421711769739) (lf 9150566931048665137180) (lf 87421711769739) (lf 87421711769739)) (node (lf 1459212463588810818) (lf 1044917583901769750) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 761937) (lf 3260743)) (node (node (lf 161631296618535) (lf 945844441963970574) (lf 161631296618535) (lf 161631296618535)) (node (lf 990906280989720716) (lf 1107994367903711270) (lf 990906280989720716) (lf 990906280989720716)) (lf 13577380161132323012656) (lf 3211639))) (node (node (node (lf 1812045835) (lf 918826688061136936) (lf 1812045835) (lf 1812045835)) (node (lf 64324987412501) (lf 882782497342128140) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587207) (lf 9224471042715391262824) (lf 48934106587207) (lf 48934106587207)) (lf 16846282975)) (node (node (lf 115459056910483) (lf 8043555118842196099096) (lf 115459056910483) (lf 115459056910483)) (node (lf 16980091061) (lf 1098960780235292692) (lf 16980091061) (lf 16980091061)) (lf 138003407855771) (lf 3293467)) (node (node (lf 51129237020685) (lf 8043618172535514284062) (lf 51129237020685) (lf 51129237020685)) (node (lf 963883583378350274) (lf 135249997512726) (lf 963883583378350274) (lf 963883583378350274)) (lf 23757406274) (lf 3227987)) (node (node (lf 128105521160329) (lf 1318950) (lf 128105521160329) (lf 128105521160329)) (node (lf 1071971074416623758) (lf 1071964470836232242) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 68727597867061) (lf 3506557))) (node (node (node (lf 9887797121270329483274) (lf 963877534855512118) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 135252279746710) (lf 8560172032700990390284) (lf 135252279746710) (lf 135252279746710)) (lf 135804250415255) (lf 3219847)) (node (node (lf 1252047979033067543) (lf 9297870667660967264284) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564855) (lf 135247849472020) (lf 1564855) (lf 1564855)) (lf 6241755165) (lf 3522857)) (node (node (lf 52228882915343) (lf 7822257255745224917044) (lf 52228882915343) (lf 52228882915343)) (node (lf 119310502125765) (lf 891797393312727066) (lf 119310502125765) (lf 119310502125765)) (lf 136355079848104) (lf 3375457)) (node (node (lf 1351112876781576204) (lf 13288874054) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027448465) (lf 1126030756914511922) (lf 14027448465) (lf 14027448465)) (lf 136905775538359) (lf 963877532305375248)))) (node (node (node (node (lf 106662426919044) (lf 1134990677303123992) (lf 106662426919044) (lf 106662426919044)) (node (lf 1071961176731410574) (lf 76974940848136) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8929188018558074372242) (lf 9224480030123436720196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1121531563521802424)) (node (node (lf 43433863667727) (lf 1117009263874179139) (lf 43433863667727) (lf 43433863667727)) (node (lf 67624059232283) (lf 82472901722126) (lf 67624059232283) (lf 67624059232283)) (lf 5973385241) (lf 3244301)) (node (node (lf 972878685320454280) (lf 8855274910680699322396) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 855787295642878112) (lf 84672461881366) (lf 855787295642878112) (lf 855787295642878112)) (lf 14967070927) (lf 3440961)) (node (node (lf 270353) (lf 945844441561317384) (lf 270353) (lf 270353)) (node (lf 51132458639373) (lf 9224443978236673507354) (lf 51132458639373) (lf 51132458639373)) (lf 138554170245292) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 1135014318951071772) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879686289) (lf 115457848393736) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785989) (lf 137453047332946) (lf 121510330785989) (lf 121510330785989)) (lf 14020102025499227619420)) (node (node (lf 82209907429036952849072140) (lf 8043492064049366286352) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124077) (lf 135249460641806) (lf 4094124077) (lf 4094124077)) (lf 51133398278171) (lf 3162391)) (node (node (lf 8043492070650799079562) (lf 6862963501421172195358) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111478853765) (lf 7748515298953851863062) (lf 117111478853765) (lf 117111478853765)) (lf 1827037) (lf 3490121)) (node (node (lf 26940786663433) (lf 1318932) (lf 26940786663433) (lf 26940786663433)) (node (lf 12322920488879407095878) (lf 15972810790) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 16175194289) (lf 3342711))) (node (node (node (lf 221195) (lf 981877083783847976) (lf 221195) (lf 221195)) (node (lf 134153036562613) (lf 8781325796003048243212) (lf 134153036562613) (lf 134153036562613)) (lf 65426781003847) (lf 16577847487)) (node (node (lf 46732801187861) (lf 7896134288639582126104) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 945840589646282772) (lf 1564735) (lf 1564735)) (lf 1126021967399051418) (lf 3490077)) (node (node (lf 103914386186381) (lf 8043681222930297585694) (lf 103914386186381) (lf 103914386186381)) (node (lf 1646665) (lf 9224317875248083648534) (lf 1646665) (lf 1646665)) (lf 66528037642313) (lf 3375445)) (node (node (lf 7181131821) (lf 134151224066086) (lf 7181131821) (lf 7181131821)) (node (lf 1712209) (lf 1071965570347876402) (lf 1712209) (lf 1712209)) (lf 1675407238955171892) (lf 878285499884830736))) (node (node (node (lf 112709673787525) (lf 918841538850160698) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825655849) (lf 9224254819355742208012) (lf 3825655849) (lf 3825655849)) (lf 135804116164807) (lf 3285391)) (node (node (lf 963857191877664914) (lf 7822194192156302082076) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1056831) (lf 13288128532) (lf 1056831) (lf 1056831)) (lf 16980353243) (lf 3260715)) (node (node (lf 86441664369572614550765582) (lf 9150548930943806783542) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912455614601) (lf 8781532969282489057306) (lf 114912455614601) (lf 114912455614601)) (lf 1007723) (lf 3490145)) (node (node (lf 1548461) (lf 1071965571623272518) (lf 1548461) (lf 1548461)) (node (lf 16174948553) (lf 9076689904751377694788) (lf 16174948553) (lf 16174948553)) (lf 16577880279) (lf 1135014318145765392)))) (node (node (node (node (lf 1155205) (lf 783712101566103580) (lf 1155205) (lf 1155205)) (node (lf 3288719377) (lf 675614713446580232) (lf 3288719377) (lf 3288719377)) (node (lf 48933972369477) (lf 134153707094086) (lf 48933972369477) (lf 48933972369477)) (lf 68727732002907)) (node (node (lf 9961593105864873598986) (lf 1135024766928781398) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8254873651) (lf 9529868302) (lf 8254873651) (lf 8254873651)) (lf 14564384981) (lf 3244303)) (node (node (lf 50031738724379) (lf 7822338307344378200092) (lf 50031738724379) (lf 50031738724379)) (node (lf 680003) (lf 82466727837718) (lf 680003) (lf 680003)) (lf 1827031) (lf 3547567)) (node (node (lf 1319057) (lf 882782497342234636) (lf 1319057) (lf 1319057)) (node (lf 1495245659191222284) (lf 13153894438) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 16175194347) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 878304192522305566) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686353) (lf 135249057988616) (lf 16174686353) (lf 16174686353)) (node (lf 134705007206597) (lf 134156391448686) (lf 134705007206597) (lf 134705007206597)) (lf 139105067245789)) (node (node (lf 114908697043081) (lf 6715317487938654404632) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107765) (lf 9224443971639603740686) (lf 8389107765) (lf 8389107765)) (lf 67626072694811) (lf 3293463)) (node (node (lf 8043618172539877081226) (lf 8043564129339985739806) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 954873085387358340) (lf 9224254824853300346902) (lf 954873085387358340) (lf 954873085387358340)) (lf 1810649) (lf 3490125)) (node (node (lf 10920724719606218145800) (lf 10805755926) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 131405666967751) (lf 1098993765584617510) (lf 131405666967751) (lf 131405666967751)) (lf 16577896691) (lf 3187075))) (node (node (node (lf 84671925944459) (lf 878297596391964716) (lf 84671925944459) (lf 84671925944459)) (node (lf 30239992635415) (lf 8781343810401557757964) (lf 30239992635415) (lf 30239992635415)) (lf 65426780905495) (lf 137454927200446)) (node (node (lf 1243039680132513813) (lf 6862900449926877265948) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228309023) (lf 115454224154644) (lf 4228309023) (lf 4228309023)) (lf 6241869909) (lf 3522847)) (node (node (lf 990879889489084556) (lf 8043744273325080887326) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 40136939708425) (lf 9224443976037650251798) (lf 40136939708425) (lf 40136939708425)) (lf 1621361843598065704) (lf 3473751)) (node (node (lf 7181131787) (lf 127554154201138) (lf 7181131787) (lf 7181131787)) (node (lf 5436465169) (lf 15972810802) (lf 5436465169) (lf 5436465169)) (lf 1117027414004367540) (lf 756683906732064784))) (node (node (node (lf 6346382602072256233604) (lf 981891933633462330) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8120639513) (lf 130851279847436) (lf 8120639513) (lf 8120639513)) (lf 122609976533143) (lf 3350935)) (node (node (lf 1253401) (lf 7600842270470639566876) (lf 1253401) (lf 1253401)) (node (lf 1056817) (lf 1126008766681628692) (lf 1056817) (lf 1056817)) (lf 14832803997) (lf 3506477)) (node (node (lf 105014032031887) (lf 8043735281518988918842) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107132035269) (lf 8781541976481743814682) (lf 128107132035269) (lf 128107132035269)) (lf 16175161549) (lf 3195235)) (node (node (lf 3288719375) (lf 14093918290) (lf 3288719375) (lf 3288719375)) (node (lf 1522263958689046594) (lf 130855037943876) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 2039929) (lf 810731500307120152))))) (node (node (node (node (node (lf 17314627594) (lf 927825091357073432) (lf 17314627594) (lf 17314627594)) (node (lf 7449468943) (lf 16778535034) (lf 7449468943) (lf 7449468943)) (node (lf 118211795902611) (lf 9224317900536851087428) (lf 118211795902611) (lf 118211795902611)) (lf 113643749955257345633878072)) (node (node (lf 7527046286980976582788) (lf 963882483530252364) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416622761) (lf 9076842996352382992396) (lf 12416622761) (lf 12416622761)) (lf 9076770979996205891734) (lf 3178761)) (node (node (lf 84628054252200188107210760) (lf 7896026204447548293148) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564833) (lf 16509747220) (lf 1564833) (lf 1564833)) (lf 6376087639) (lf 3277107)) (node (node (lf 8191210140627843104918) (lf 88519813898248) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107132035209) (lf 134150754304026) (lf 128107132035209) (lf 128107132035209)) (lf 16980517069) (lf 3178857))) (node (node (node (lf 40133852274697) (lf 954848888547205148) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703081) (lf 9127116808) (lf 7583703081) (lf 7583703081)) (node (lf 64327403610181) (lf 9224444002425929318470) (lf 64327403610181) (lf 64327403610181)) (lf 16980599027)) (node (node (lf 927837190414786698) (lf 5829873768000938803216) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 104466222637210) (lf 108861181181966) (lf 104466222637210) (lf 104466222637210)) (lf 16711885013) (lf 3490065)) (node (node (lf 10404224882845128286218) (lf 9298113862040845713436) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 46734412161093) (lf 1098960780235423766) (lf 46734412161093) (lf 46734412161093)) (lf 778333) (lf 3342661)) (node (node (lf 12081004676) (lf 9529729038) (lf 12081004676) (lf 12081004676)) (node (lf 14832738501) (lf 13288128550) (lf 14832738501) (lf 14832738501)) (lf 16040714415) (lf 3309941))) (node (node (node (lf 900812294652559497) (lf 1116979577060089886) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1482805) (lf 78074720927756) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 137455463252086) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16846348527)) (node (node (lf 10403111059) (lf 7895918115857467949080) (lf 10403111059) (lf 10403111059)) (node (lf 12685107357) (lf 882787994900283412) (lf 12685107357) (lf 12685107357)) (lf 138003542139035) (lf 3490073)) (node (node (lf 33537051025421) (lf 7600896314765679738910) (lf 33537051025421) (lf 33537051025421)) (node (lf 1468220762355195970) (lf 127553416003606) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 1712289) (lf 3490127)) (node (node (lf 12416524425) (lf 945844442769276954) (lf 12416524425) (lf 12416524425)) (node (lf 131406606491791) (lf 891820483057057842) (lf 131406606491791) (lf 131406606491791)) (lf 16846315731) (lf 3416479))) (node (node (node (lf 42334217805837) (lf 1116988373153112110) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505322647) (lf 891789696731332620) (lf 135802505322647) (lf 135802505322647)) (lf 135804250415315) (lf 3162371)) (node (node (lf 47832447049751) (lf 8043492070646436053020) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564859) (lf 115454224252948) (lf 1564859) (lf 1564859)) (lf 8389369941) (lf 3326247)) (node (node (lf 34636696870935) (lf 7822203208151649861676) (lf 34636696870935) (lf 34636696870935)) (node (lf 99135754527527676485877768) (lf 10335076378) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136355549880520) (lf 3490139)) (node (node (lf 1342130966965370890) (lf 13154394180) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 14027448525) (lf 1098993765584617522) (lf 14027448525) (lf 14027448525)) (lf 1684412239320891446) (lf 954842291477438480)))) (node (node (node (node (lf 1204363) (lf 963877532842246168) (lf 1204363) (lf 1204363)) (node (lf 104465417232526) (lf 1126027458379579425) (lf 104465417232526) (lf 104465417232526)) (node (lf 133605361344659) (lf 9224444001326417690692) (lf 133605361344659) (lf 133605361344659)) (lf 136905641238745)) (node (node (lf 43433863553039) (lf 1117005965339246659) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622825) (lf 9529622542) (lf 16711622825) (lf 16711622825)) (lf 5973401673) (lf 3326217)) (node (node (lf 972865490711134344) (lf 7600896313666168111132) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1515697) (lf 1126027458379579412) (lf 1515697) (lf 1515697)) (lf 6376054815) (lf 3350935)) (node (node (lf 270367) (lf 725156514947497992) (lf 270367) (lf 270367)) (node (lf 8560262142083443753096) (lf 9076743924857162055706) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 138554573144268) (lf 3342697))) (node (node (node (lf 1188989886728896521) (lf 981891931620196380) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702673) (lf 107761266884616) (lf 11879702673) (lf 11879702673)) (node (lf 102762089264516544363790356) (lf 130855977467986) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 138005018534075)) (node (node (lf 9346855575561) (lf 6346391609265000529936) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451705688218) (lf 127552879132686) (lf 137451705688218) (lf 137451705688218)) (lf 16711884953) (lf 3277077)) (node (node (lf 102815008776331) (lf 9298140883638609985564) (lf 102815008776331) (lf 102815008776331)) (node (lf 1459212463857246274) (lf 1071939182068645910) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 1056857) (lf 3293511)) (node (node (lf 161631833489447) (lf 1071945231530573838) (lf 161631833489447) (lf 161631833489447)) (node (lf 1695823) (lf 1126008766681628710) (lf 1695823) (lf 1695823)) (lf 13577380161131920359472) (lf 3252619))) (node (node (node (lf 106507) (lf 927833887450095656) (lf 106507) (lf 106507)) (node (lf 11363716799950966136852) (lf 9395404812) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 65426915254355) (lf 9224480049914646020200) (lf 65426915254355) (lf 65426915254355)) (lf 16846282943)) (node (node (lf 29139004497941) (lf 6862999526919656341528) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992669) (lf 1107967979624251412) (lf 12684992669) (lf 12684992669)) (lf 1126021967399051474) (lf 3391773)) (node (node (lf 85837127663781805736280084) (lf 8855274911780210950174) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 113263121064130) (lf 137449020801046) (lf 113263121064130) (lf 113263121064130)) (lf 1990891) (lf 3277139)) (node (node (lf 1044936280432255112) (lf 1056806) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1071978771065200782) (lf 1107993268392067122) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 66528305913909) (lf 3539325))) (node (node (node (lf 9887797121271134789642) (lf 1116992771199623222) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1107989974287310998) (lf 8781532961585907662860) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 122609976631495) (lf 3227907)) (node (node (lf 1252047979033116695) (lf 6862945485923151052828) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819226783) (lf 137447141163028) (lf 12819226783) (lf 12819226783)) (lf 8389369885) (lf 3162411)) (node (node (lf 52231030431771) (lf 8043618184630142189620) (lf 52231030431771) (lf 52231030431771)) (node (lf 128106595147973) (lf 10335174682) (lf 128106595147973) (lf 128106595147973)) (lf 1925227) (lf 3408225)) (node (node (lf 11879686285) (lf 13288611910) (lf 11879686285) (lf 11879686285)) (node (lf 14027432137) (lf 1108019656671526962) (lf 14027432137) (lf 14027432137)) (lf 16712130775) (lf 981863889644314640)))) (node (node (node (node (lf 9463472261) (lf 1135014318682636312) (lf 9463472261) (lf 9463472261)) (node (lf 130854635823246) (lf 7748263089678137262088) (lf 130854635823246) (lf 130854635823246)) (node (lf 8929206032956583854226) (lf 115462009143366) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1121531562716496056)) (node (node (lf 9961448981879765196810) (lf 1117009268907638868) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4228341787) (lf 7305604285601620901902) (lf 4228341787) (lf 4228341787)) (lf 5973286937) (lf 3293453)) (node (node (lf 1269787) (lf 9150422815860589019164) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 8781343815899115896854) (lf 1597507) (lf 1597507)) (lf 1827035) (lf 3473729)) (node (node (lf 1319071) (lf 1071945231127920648) (lf 1319071) (lf 1319071)) (node (lf 1495245659191222340) (lf 9224480007033692536858) (lf 1495245659191222340) (lf 1495245659191222340)) (lf 138554572898476) (lf 3342703))) (node (node (node (lf 92919001391241) (lf 810734798842003486) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686381) (lf 127552476479496) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206611) (lf 130857453863016) (lf 134705007206611) (lf 134705007206611)) (lf 14020102025499227422780)) (node (node (lf 82209907429036952849072136) (lf 7822230214356251344912) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 137448483930126) (lf 4094124061) (lf 4094124061)) (lf 67626341195859) (lf 3211543)) (node (node (lf 8043618172539944263826) (lf 7527046288075924013086) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 117111747289221) (lf 8781532967083465801750) (lf 117111747289221) (lf 117111747289221)) (lf 1827033) (lf 3375437)) (node (node (lf 57727649128487) (lf 115459526115348) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322848423588720590862) (lf 16375513126) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 16175145169) (lf 3408249))) (node (node (node (lf 9597722763) (lf 1080956277062393896) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 9076473701182937939980) (lf 1499191) (lf 1499191)) (lf 47834326425623) (lf 16577716415)) (node (node (lf 1243022086335823893) (lf 6198817663272125448220) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4228341807) (lf 107756703236116) (lf 4228341807) (lf 4228341807)) (lf 1126020867820241050) (lf 3359007)) (node (node (lf 121506572230797) (lf 8043699237328807100446) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120453701) (lf 8781695096670051434518) (lf 44535120453701) (lf 44535120453701)) (lf 62129453998121) (lf 3424597)) (node (node (lf 3959808011) (lf 135250735710246) (lf 3959808011) (lf 3959808011)) (node (lf 5436465229) (lf 1126008766681628722) (lf 5436465229) (lf 5436465229)) (lf 136905641074869) (lf 702640711203520528))) (node (node (node (lf 95118293082253) (lf 927848738104918074) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655833) (lf 108861046964236) (lf 3825655833) (lf 3825655833)) (lf 118211661586583) (lf 3293443)) (node (node (lf 963870386017198226) (lf 8043555121041219354652) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 499769) (lf 1071965570347876372) (lf 499769) (lf 499769)) (lf 14832853149) (lf 3309867)) (node (node (lf 87421577519247) (lf 8043681238323460374586) (lf 87421577519247) (lf 87421577519247)) (node (lf 128107668906183) (lf 9076680874462378754074) (lf 128107668906183) (lf 128107668906183)) (lf 1958123) (lf 3514795)) (node (node (lf 1417357) (lf 1098987171535028294) (lf 1417357) (lf 1417357)) (node (lf 14027399313) (lf 9224263857341322543172) (lf 14027399313) (lf 14027399313)) (lf 135805995245751) (lf 702645109250031640)))) (node (node (node (node (lf 13221601413) (lf 810733699330375708) (lf 13221601413) (lf 13221601413)) (node (lf 7583703087) (lf 675614714251886600) (lf 7583703087) (lf 7583703087)) (node (lf 51132995625029) (lf 135253218738246) (lf 51132995625029) (lf 51132995625029)) (lf 68727732002875)) (node (node (lf 113809185431691) (lf 1117012562409111619) (lf 113809185431691) (lf 113809185431691)) (node (lf 67623924949019) (lf 107761669537806) (lf 67623924949019) (lf 67623924949019)) (lf 14564384969) (lf 3326223)) (node (node (lf 32437673615371) (lf 8043699236229295472668) (lf 32437673615371) (lf 32437673615371)) (node (lf 1614019) (lf 891795194289373206) (lf 1614019) (lf 1614019)) (lf 14967038111) (lf 3178821)) (node (node (lf 12148121769) (lf 882782501436162060) (lf 12148121769) (lf 12148121769)) (node (lf 12249052440094493409292) (lf 945863679390810150) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 16175194319) (lf 3506545))) (node (node (node (lf 756688309946753156) (lf 927848736225869854) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 32439284441139) (lf 137448081276936) (lf 32439284441139) (lf 32439284441139)) (node (lf 9003002018649834406084) (lf 135255903092846) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980599005)) (node (node (lf 7674566190327676371080) (lf 6862891440528599253016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094009373) (lf 9076897040647423164430) (lf 4094009373) (lf 4094009373)) (lf 12765570287955625000986) (lf 3326231)) (node (node (lf 1286173) (lf 6863008537417445982238) (lf 1286173) (lf 1286173)) (node (lf 954875284410613892) (lf 108861718052886) (lf 954875284410613892) (lf 954875284410613892)) (lf 1810641) (lf 3539277)) (node (node (lf 10920940896786848227366) (lf 945844442500841494) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 114912858267791) (lf 1108000964973576230) (lf 114912858267791) (lf 114912858267791)) (lf 16846332147) (lf 3219847))) (node (node (node (lf 1155085) (lf 954870334929666092) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 9224065668171392303116) (lf 65424633258023) (lf 65424633258023)) (lf 103367511432038939215151174) (lf 135255903944894)) (node (node (lf 1237015) (lf 7379409283991684235292) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 134148203528212) (lf 4228243487) (lf 4228243487)) (lf 6241869901) (lf 3162407)) (node (node (lf 990895282853224602) (lf 8855419026968287068190) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 57729259986953) (lf 9076897045045469675542) (lf 57729259986953) (lf 57729259986953)) (lf 136905372803273) (lf 3211609)) (node (node (lf 1342104577880981514) (lf 134151224066098) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 5436448841) (lf 16375513138) (lf 5436448841) (lf 5436448841)) (lf 1135041812513849524) (lf 878294295977984016))) (node (node (node (lf 7526974222789667537028) (lf 1135014320964337722) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416639157) (lf 134149814779916) (lf 12416639157) (lf 12416639157)) (lf 135804116066455) (lf 3416479)) (node (node (lf 13745439023113) (lf 8043564128240474112028) (lf 13745439023113) (lf 13745439023113)) (node (lf 96718788214909369626001440) (lf 14093533204) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16980353229) (lf 3359023)) (node (node (lf 105014031999119) (lf 8855419042361449857082) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912455598217) (lf 9224263834251578359834) (lf 114912455598217) (lf 114912455598217)) (lf 16175161517) (lf 3228003)) (node (node (lf 4228243495) (lf 15570575464) (lf 4228243495) (lf 4228243495)) (node (lf 1522266157712302146) (lf 134153572876356) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 66528440393833) (lf 837753098071392280))))) (node (node (node (node (node (lf 1138821) (lf 954846689523949592) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 1044950573076250706) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410819158163) (lf 9076843027138708570180) (lf 120410819158163) (lf 120410819158163)) (lf 136905775554793)) (node (node (lf 1171471) (lf 1117004865827602499) (lf 1171471) (lf 1171471)) (node (lf 12416622745) (lf 9224416948942327840780) (lf 12416622745) (lf 12416622745)) (lf 9076798002144061472918) (lf 3211529)) (node (node (lf 84628054252200188107194376) (lf 8043600157037493141532) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548473) (lf 16778215444) (lf 1548473) (lf 1548473)) (lf 6376087631) (lf 3309875)) (node (node (lf 8191210140627843104910) (lf 88520082333708) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107668906121) (lf 135250265948186) (lf 128107668906121) (lf 128107668906121)) (lf 16980517037) (lf 3211625))) (node (node (node (lf 40134926082057) (lf 954870333855924252) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703057) (lf 891787497708077064) (lf 7583703057) (lf 7583703057)) (node (lf 48933972254741) (lf 9224471024023693590598) (lf 48933972254741) (lf 48933972254741)) (lf 16980598971)) (node (node (lf 927837191354318991) (lf 6862891436130552741904) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 137451705696443) (lf 8781541969884674048014) (lf 137451705696443) (lf 137451705696443)) (lf 14564368537) (lf 3522833)) (node (node (lf 10404369013426366930954) (lf 8043744272225569259548) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 11953868503918762827842) (lf 1107967979624382486) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 778321) (lf 3162439)) (node (node (lf 30239724216359) (lf 10805690382) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758931085) (lf 945864778902454310) (lf 13758931085) (lf 13758931085)) (lf 1080995317913600174) (lf 3342709))) (node (node (node (lf 1138699) (lf 783718698635870248) (lf 1138699) (lf 1138699)) (node (lf 31339638579221) (lf 8781289767206029213708) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269854716100) (lf 9224471030620763357266) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 16846348511)) (node (node (lf 14161207443) (lf 8043492068447412797464) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 10066509844) (lf 12685058221) (lf 12685058221)) (lf 138003676356819) (lf 3522841)) (node (node (lf 51129237069837) (lf 7822257243650597011486) (lf 51129237069837) (lf 51129237069837)) (node (lf 1468220762757849154) (lf 130851950936086) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 999920078052524192) (lf 3162451)) (node (node (lf 15637881001) (lf 10804936742) (lf 15637881001) (lf 15637881001)) (node (lf 1071978771065200838) (lf 13153894450) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 2007157) (lf 3441021))) (node (node (node (lf 9887652997286160605194) (lf 1135014320159031342) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 104465954168982) (lf 9395650572) (lf 104465954168982) (lf 104465954168982)) (lf 135804250415303) (lf 3187075)) (node (node (lf 1252030385236410391) (lf 8855148809891132719132) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819292335) (lf 130849266090004) (lf 12819292335) (lf 12819292335)) (lf 6241820701) (lf 3457321)) (node (node (lf 52228882915351) (lf 8043618180232095678508) (lf 52228882915351) (lf 52228882915351)) (node (lf 99135754527527676485861384) (lf 1107970178647638042) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136355549880488) (lf 3539291)) (node (node (lf 1417261) (lf 945863684692525124) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 1108013059601662002) (lf 14027448521) (lf 14027448521)) (lf 205616661053494) (lf 954870333050617872)))) (node (node (node (node (lf 1597579) (lf 981868287690825752) (lf 1597579) (lf 1597579)) (node (lf 130854635831471) (lf 1126027458849489000) (lf 130854635831471) (lf 130854635831471)) (node (lf 8929206034056162730178) (lf 9076897070334237114436) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1121531563521933528)) (node (node (lf 25840603750411) (lf 963886881576763476) (lf 25840603750411) (lf 25840603750411)) (node (lf 16711622809) (lf 945833992576466958) (lf 16711622809) (lf 16711622809)) (lf 5973401625) (lf 3178765)) (node (node (lf 972878685320454294) (lf 7822257242551085383708) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1515681) (lf 1126034055449444372) (lf 1515681) (lf 1515681)) (lf 6375989279) (lf 3375425)) (node (node (lf 270365) (lf 725162012505718792) (lf 270365) (lf 270365)) (node (lf 1679437) (lf 9224317877447106904090) (lf 1679437) (lf 1679437)) (lf 138554573144236) (lf 3211631))) (node (node (node (lf 1188989886728962057) (lf 1116978477548462108) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686383) (lf 9076680864566774104072) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530437) (lf 134154512400466) (lf 119311307530437) (lf 119311307530437)) (lf 9298289549712696230074)) (node (node (lf 44531361898505) (lf 6862900443329807499280) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548349) (lf 130851414065166) (lf 1548349) (lf 1548349)) (lf 1794139) (lf 3293461)) (node (node (lf 120407194820747) (lf 6862945487022662680606) (lf 120407194820747) (lf 120407194820747)) (node (lf 117111747322053) (lf 1125982378402398230) (lf 117111747322053) (lf 117111747322053)) (lf 1056849) (lf 3342663)) (node (node (lf 161631833538599) (lf 88520752545812) (lf 161631833538599) (lf 161631833538599)) (node (lf 61028197523471) (lf 14093533222) (lf 61028197523471) (lf 61028197523471)) (lf 16175194345) (lf 3277175))) (node (node (node (lf 1812062219) (lf 954870334661230632) (lf 1812062219) (lf 1812062219)) (node (lf 16443187381) (lf 1125976880844013580) (lf 16443187381) (lf 16443187381)) (node (lf 48934106587159) (lf 9224471046013926146158) (lf 48934106587159) (lf 48934106587159)) (lf 16846151871)) (node (node (lf 46731190542357) (lf 7822230218754297856024) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091053) (lf 84665750994964) (lf 16980091053) (lf 16980091053)) (lf 999920078253867162) (lf 3440925)) (node (node (lf 85837127663781805736280076) (lf 9150422816960100646942) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117661167575234) (lf 9002956946363166375958) (lf 117661167575234) (lf 117661167575234)) (lf 16242262210) (lf 3293523)) (node (node (lf 3959808045) (lf 115459526115366) (lf 3959808045) (lf 3959808045)) (node (lf 8781650092566125265038) (lf 1126007667169984562) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1675407239156768852) (lf 3383707))) (node (node (node (lf 95117487743115) (lf 1135014320695902262) (lf 95117487743115) (lf 95117487743115)) (node (lf 135252682399894) (lf 9002893890470824935436) (lf 135252682399894) (lf 135252682399894)) (lf 135804653068499) (lf 3252619)) (node (node (lf 118207768879251) (lf 8043537106642709839900) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564847) (lf 13153894420) (lf 1564847) (lf 1564847)) (lf 14832853205) (lf 3195179)) (node (node (lf 52228882882575) (lf 8043618185729653817398) (lf 52228882882575) (lf 52228882882575)) (node (lf 110514274869385) (lf 1071941381091901466) (lf 110514274869385) (lf 110514274869385)) (lf 8255299691) (lf 3440993)) (node (node (lf 1450157) (lf 945864784204152902) (lf 1450157) (lf 1450157)) (node (lf 16174948557) (lf 1126035154961088562) (lf 16174948557) (lf 16174948557)) (lf 16712130743) (lf 1080943082922860560)))) (node (node (node (node (lf 1122437) (lf 711654507528044572) (lf 1122437) (lf 1122437)) (node (lf 3288719405) (lf 78074452492296) (lf 3288719405) (lf 3288719405)) (node (lf 8929206034056095482002) (lf 127556637229126) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1121530463204868280)) (node (node (lf 9961593097067841052682) (lf 1135023667417153620) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 67624193450011) (lf 84671925010446) (lf 67624193450011) (lf 67624193450011)) (lf 8120901657) (lf 3162383)) (node (node (lf 32437673631771) (lf 9297996768450533867548) (lf 32437673631771) (lf 32437673631771)) (node (lf 565315) (lf 9002704744784033169430) (lf 565315) (lf 565315)) (lf 14967070879) (lf 3506497)) (node (node (lf 1319069) (lf 1098966828892192776) (lf 1319069) (lf 1319069)) (node (lf 12249052440094493409292) (lf 107756703334438) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1957999) (lf 3408241))) (node (node (node (lf 110511187435657) (lf 819741998096760862) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653521) (lf 130851011411976) (lf 11879653521) (lf 11879653521)) (node (lf 134704470319301) (lf 135255500439656) (lf 134704470319301) (lf 134704470319301)) (lf 14020102025498824769596)) (node (node (lf 82209907429036952849055752) (lf 8043618164838932889616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 9002956941965119864846) (lf 8389107771) (lf 8389107771)) (lf 52232909905947) (lf 3227927)) (node (node (lf 8043618172539944263818) (lf 8043555122140730982430) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 954875284611965122) (lf 9002893895968383074326) (lf 954875284611965122) (lf 954875284611965122)) (lf 1827025) (lf 3391821)) (node (node (lf 31338833174537) (lf 88520752676886) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879407095822) (lf 16509747238) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 16175145137) (lf 3449251))) (node (node (node (lf 10403029131) (lf 1116985074618228776) (lf 10403029131) (lf 10403029131)) (node (lf 34638307680295) (lf 9224047653772882788364) (lf 34638307680295) (lf 34638307680295)) (lf 65426781003799) (lf 137455464202462)) (node (node (lf 1243039678521868309) (lf 6346391615862070296604) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4228341791) (lf 108856349081620) (lf 4228341791) (lf 4228341791)) (lf 1126021967331868826) (lf 3473695)) (node (node (lf 121508719730843) (lf 8043708244528061857822) (lf 121508719730843) (lf 121508719730843)) (node (lf 48933166964805) (lf 9003083047152732979222) (lf 48933166964805) (lf 48933166964805)) (lf 1621361844068098120) (lf 3359063)) (node (node (lf 7181131823) (lf 1318962) (lf 7181131823) (lf 7181131823)) (node (lf 5436465225) (lf 14093533234) (lf 5436465225) (lf 5436465225)) (lf 139104664330421) (lf 878287698908119056))) (node (node (node (lf 112711552868493) (lf 954870335869190202) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639465) (lf 115458116829196) (lf 3825639465) (lf 3825639465)) (lf 135804116164759) (lf 3318163)) (node (node (lf 963870386419859607) (lf 9297933718055750565916) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 499761) (lf 1098987168514752532) (lf 499761) (lf 499761)) (lf 14832804045) (lf 3326251)) (node (node (lf 105014032031895) (lf 8043699252721969889338) (lf 105014032031895) (lf 105014032031895)) (node (lf 119310502125705) (lf 9224254827052323602458) (lf 119310502125705) (lf 119310502125705)) (lf 2056427) (lf 3539297)) (node (node (lf 1433647) (lf 14093533217) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 115461874925636) (lf 16174948497) (lf 16174948497)) (lf 16577650871) (lf 711652308504789016)))) (node (node (node (node (lf 1613957) (lf 837755297094647836) (lf 1613957) (lf 1613957)) (node (lf 3288702993) (lf 82472499068936) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158341) (lf 137452242026566) (lf 64327135158341) (lf 64327135158341)) (lf 68727731871803)) (node (node (lf 113810124955787) (lf 1117024657037197379) (lf 113810124955787) (lf 113810124955787)) (node (lf 8254873627) (lf 8781532962685419290638) (lf 8254873627) (lf 8254873627)) (lf 16711885015) (lf 3375377)) (node (node (lf 50029859659787) (lf 9298077833243826683932) (lf 50029859659787) (lf 50029859659787)) (node (lf 1630403) (lf 10066640918) (lf 1630403) (lf 1630403)) (lf 1827023) (lf 3195205)) (node (node (lf 12081004712) (lf 10805673996) (lf 12081004712) (lf 12081004712)) (node (lf 14027432133) (lf 1044942872669356070) (lf 14027432133) (lf 14027432133)) (lf 16175194287) (lf 3539313))) (node (node (node (lf 900803498022609028) (lf 963857187447791646) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 168228903354419) (lf 8781596009781667708936) (lf 168228903354419) (lf 168228903354419)) (node (lf 990910679573217476) (lf 137454926381166) (lf 990910679573217476) (lf 990910679573217476)) (lf 16980598973)) (node (node (lf 7674638256168252850316) (lf 7895909108658213191704) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 9224480000436622770190) (lf 8389107757) (lf 8389107757)) (lf 12765696389844770185242) (lf 3408153)) (node (node (lf 15944730714125) (lf 8043600158137004769310) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 8781541974282720559126) (lf 1630279) (lf 1630279)) (lf 1810593) (lf 3359055)) (node (node (lf 10920940896786848227336) (lf 10335035418) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 131406606491847) (lf 1071984262045827110) (lf 131406606491847) (lf 131406606491847)) (lf 16443662547) (lf 3244411))) (node (node (node (lf 24740957921293) (lf 927848737299611694) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258007) (lf 882782497342275596) (lf 65424633258007) (lf 65424633258007)) (lf 103367511432038939215151126) (lf 1056893)) (node (node (lf 30238650343447) (lf 7526983236581629083676) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325111) (lf 135247849373716) (lf 12819325111) (lf 12819325111)) (lf 8389369947) (lf 3211559)) (node (node (lf 990895282853224588) (lf 9150566932148176764958) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 57730333745221) (lf 9224480004834669281302) (lf 57730333745221) (lf 57730333745221)) (lf 136905372803241) (lf 3359067)) (node (node (lf 1342130966965370924) (lf 135250735710258) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436448785) (lf 16509747250) (lf 5436448785) (lf 5436448785)) (lf 2023543) (lf 819734301515366416))) (node (node (node (lf 7527046280383705464964) (lf 963880284506996808) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639145) (lf 135249326424076) (lf 12416639145) (lf 12416639145)) (lf 9076798002144061571270) (lf 3482023)) (node (node (lf 31337759285257) (lf 6862999529118679597084) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 15570108436) (lf 1564861) (lf 1564861)) (lf 14832738461) (lf 3162419)) (node (node (lf 122606218043535) (lf 9150566947541339553850) (lf 122606218043535) (lf 122606218043535)) (node (lf 128107668906181) (lf 115459056353306) (lf 128107668906181) (lf 128107668906181)) (lf 16980467917) (lf 3260771)) (node (node (lf 3154436111) (lf 15973228654) (lf 3154436111) (lf 3154436111)) (node (lf 1522266157846519874) (lf 135253084520516) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 66528440393817) (lf 878304192119652376))))) (node (node (node (node (node (lf 1204357) (lf 954870333587488792) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122137102) (lf 1071972170840522834) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361377491) (lf 9003083072441500418116) (lf 133605361377491) (lf 133605361377491)) (lf 136905775456473)) (node (node (lf 25840603766799) (lf 1135019269370642508) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622837) (lf 9224443970540092112908) (lf 16711622837) (lf 16711622837)) (lf 9076798001593970114710) (lf 3227913)) (node (node (lf 101715094462601) (lf 7379535384781250838556) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548465) (lf 1126015363751493652) (lf 1548465) (lf 1548465)) (lf 6376087583) (lf 3326259)) (node (node (lf 8191210140627843072142) (lf 1319041) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7969930299079227113608) (lf 137449289236506) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16174915757) (lf 3228009))) (node (node (node (lf 1188972293469110281) (lf 963856087936163868) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879702701) (lf 9127215112) (lf 11879702701) (lf 11879702701)) (node (lf 64327135043605) (lf 9224480031222948347974) (lf 64327135043605) (lf 64327135043605)) (lf 139105067229403)) (node (node (lf 927837191354310794) (lf 7822122127965194256400) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1126004373065261210) (lf 9224263827654508593166) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16711885001) (lf 3178773)) (node (node (lf 10404369013426501148682) (lf 8855419025868775440412) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1459208065542299714) (lf 10066739222) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 761945) (lf 3211591)) (node (node (lf 1324087980348211239) (lf 9530515470) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14832738445) (lf 1071965570347876390) (lf 14832738445) (lf 14832738445)) (lf 1974385) (lf 3162487))) (node (node (node (lf 1006739467) (lf 900827139132686376) (lf 1006739467) (lf 1006739467)) (node (lf 33538661834773) (lf 9224011624975863758860) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 9224444021117626990696) (lf 1761367) (lf 1761367)) (lf 16846348479)) (node (node (lf 14161240211) (lf 7895981166252251250712) (lf 14161240211) (lf 14161240211)) (node (lf 12685058205) (lf 945838390622994452) (lf 12685058205) (lf 12685058205)) (lf 122610245066907) (lf 3244315)) (node (node (lf 33537050976269) (lf 7896044219945569435678) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393167559) (lf 134150485868566) (lf 118211393167559) (lf 118211393167559)) (lf 876611) (lf 3195219)) (node (node (lf 15637749897) (lf 311329) (lf 15637749897) (lf 15637749897)) (node (lf 999913480378695822) (lf 945863679390810162) (lf 999913480378695822) (lf 999913480378695822)) (lf 68727597867093) (lf 3473789))) (node (node (node (lf 9887797112474236461066) (lf 954870335600754742) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 135252682408119) (lf 107761535320076) (lf 135252682408119) (lf 135252682408119)) (lf 119311441649815) (lf 3195139)) (node (node (lf 1252047977422454807) (lf 9150296715071022415900) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819292319) (lf 134148203626516) (lf 12819292319) (lf 12819292319)) (lf 8389369933) (lf 3506473)) (node (node (lf 34636696870927) (lf 8043618181331607306286) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912455614661) (lf 1125984577425555482) (lf 114912455614661) (lf 114912455614661)) (lf 131957033337000) (lf 3318163)) (node (node (lf 3288702989) (lf 13288128545) (lf 3288702989) (lf 3288702989)) (node (lf 16174948559) (lf 1108016358136594482) (lf 16174948559) (lf 16174948559)) (lf 16712130803) (lf 963849490866397200)))) (node (node (node (node (lf 1597587) (lf 1116976278525206552) (lf 1597587) (lf 1597587)) (node (lf 130853696299150) (lf 7231754255613330292744) (lf 130853696299150) (lf 130853696299150)) (node (lf 8043744303020015894674) (lf 9224471022924181962820) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1121531563521933496)) (node (node (lf 43432789794827) (lf 981901280086278228) (lf 43432789794827) (lf 43432789794827)) (node (lf 1531963) (lf 1098956382188765198) (lf 1531963) (lf 1531963)) (lf 5973385289) (lf 3195149)) (node (node (lf 7969822190145161576584) (lf 8043618171436002656284) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1450145) (lf 693636809342795798) (lf 1450145) (lf 1450145)) (lf 14967070935) (lf 3408193)) (node (node (lf 270361) (lf 10805641224) (lf 270361) (lf 270361)) (node (lf 44535388872717) (lf 9076870025646728658970) (lf 44535388872717) (lf 44535388872717)) (lf 131957100478636) (lf 3244399))) (node (node (node (lf 84122371432581) (lf 1134992876326379548) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879686313) (lf 108860778528776) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771155) (lf 135254024044626) (lf 134704738771155) (lf 134704738771155)) (lf 2072701)) (node (node (lf 82208726765350394861289480) (lf 7526983229984559317008) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094124085) (lf 134149948997646) (lf 4094124085) (lf 4094124085)) (lf 67626206978131) (lf 3326229)) (node (node (lf 6862900449933387776138) (lf 8043537107742221467678) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 112713432342661) (lf 107762206408726) (lf 112713432342661) (lf 112713432342661)) (lf 106390194915959185433296928) (lf 3424585)) (node (node (lf 1384489) (lf 108862456250388) (lf 1384489) (lf 1384489)) (node (lf 61029271330831) (lf 15570108454) (lf 61029271330831) (lf 61029271330831)) (lf 16175194321) (lf 3309943))) (node (node (node (lf 122891) (lf 963862685005930536) (lf 122891) (lf 122891)) (node (lf 16443220149) (lf 82472767504396) (lf 16443220149) (lf 16443220149)) (lf 52232641470535) (lf 16577847519)) (node (node (lf 46732801155093) (lf 8043618169236979400728) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091037) (lf 10334978068) (lf 16980091037) (lf 16980091037)) (lf 9224371956933029675162) (lf 3473693)) (node (node (lf 85837127663781805736230924) (lf 9297996769550045495326) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117661570228418) (lf 9076743922658138800150) (lf 117661570228418) (lf 117661570228418)) (lf 1908841) (lf 3342675)) (node (node (lf 7181033517) (lf 127554154201126) (lf 7181033517) (lf 7181033517)) (node (lf 1071978770998018190) (lf 13288128562) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1675405039931916340) (lf 684626312694005776))) (node (node (node (lf 112709673787531) (lf 900827140340645946) (lf 112709673787531) (lf 112709673787531)) (node (lf 1515577) (lf 9076680866765797359628) (lf 1515577) (lf 1515577)) (lf 122609976631447) (lf 3260675)) (node (node (lf 819742003801809042) (lf 6862963500321660567580) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564831) (lf 1126007667169984532) (lf 1564831) (lf 1564831)) (lf 14832853197) (lf 3244331)) (node (node (lf 86441664369572614550798350) (lf 7896161326730020814902) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128107132035271) (lf 107762474844186) (lf 128107132035271) (lf 128107132035271)) (lf 909419) (lf 3473761)) (node (node (lf 12684992653) (lf 1071965570347876385) (lf 12684992653) (lf 12684992653)) (node (lf 14027432081) (lf 108864805060676) (lf 14027432081) (lf 14027432081)) (lf 136905775308983) (lf 1116971880478695440)))) (node (node (node (node (lf 13221568645) (lf 878288799225069596) (lf 13221568645) (lf 13221568645)) (node (lf 3288719401) (lf 9126969352) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 130855172161606) (lf 1744981) (lf 1744981)) (lf 2056315)) (node (node (lf 9961593105863934074890) (lf 1117010363385823299) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3959840795) (lf 9529769998) (lf 3959840795) (lf 3959840795)) (lf 103972048106303450790821912) (lf 3211535)) (node (node (lf 50029859676187) (lf 8043681221830785957916) (lf 50029859676187) (lf 50029859676187)) (node (lf 581699) (lf 9076491721079005593622) (lf 581699) (lf 581699)) (lf 14967038159) (lf 3522881)) (node (node (lf 1319065) (lf 725157614727577612) (lf 1319065) (lf 1319065)) (node (lf 1495239061920055308) (lf 409638) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1648378493627121710) (lf 3457393))) (node (node (node (lf 110512261177481) (lf 837756396606275614) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686377) (lf 134149546344456) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771141) (lf 137454523727976) (lf 134704738771141) (lf 134704738771141)) (lf 16980599029)) (node (node (lf 79724190736521) (lf 5829873772398985314328) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074909) (lf 9003083042754686468110) (lf 4094074909) (lf 4094074909)) (lf 67626341195803) (lf 3277079)) (node (node (lf 8043618171440365453450) (lf 6862972508620426952734) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 918844288368394372) (lf 9076680872263355498518) (lf 918844288368394372) (lf 918844288368394372)) (lf 1826977) (lf 3457357)) (node (node (lf 57727112241161) (lf 88520752775190) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 16778215462) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1085498367650955440) (lf 3539321))) (node (node (node (lf 10403045515) (lf 1135014319756378152) (lf 10403045515) (lf 10403045515)) (node (lf 34638307680279) (lf 84671790792716) (lf 34638307680279) (lf 34638307680279)) (lf 65427317907479) (lf 137455464071358)) (node (node (lf 1243039680132481045) (lf 6715326497336932417564) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228309039) (lf 311316) (lf 4228309039) (lf 4228309039)) (lf 1810525) (lf 3490079)) (node (node (lf 846764701413228684) (lf 8043735266125826129950) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 57729259987013) (lf 9076870023447705403414) (lf 57729259987013) (lf 57729259987013)) (lf 1621357445551554600) (lf 3424599)) (node (node (lf 7181033483) (lf 115459526115378) (lf 7181033483) (lf 7181033483)) (node (lf 7583965263) (lf 15570108466) (lf 7583965263) (lf 7583965263)) (lf 1135043461982863572) (lf 878288798419763216))) (node (node (node (lf 95118293049477) (lf 963877535123947578) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825541145) (lf 127552744914956) (lf 3825541145) (lf 3825541145)) (lf 135804653068487) (lf 3326211)) (node (node (lf 963870386419851410) (lf 6862972507520915324956) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 466993) (lf 1107994367903711252) (lf 466993) (lf 466993)) (lf 16980353237) (lf 3391789)) (node (node (lf 122606218076311) (lf 8043708259921224646714) (lf 122606218076311) (lf 122606218076311)) (node (lf 128106595147913) (lf 108861986488346) (lf 128106595147913) (lf 128106595147913)) (lf 16846282987) (lf 3162467)) (node (node (lf 3288719399) (lf 14094180434) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 127556503011396) (lf 1728595) (lf 1728595)) (lf 1117028513516011702) (lf 783709902542848024)))) (node (node (node (node (lf 1122313) (lf 878304192388087836) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 8781325793804024987656) (lf 7583703085) (lf 7583703085)) (node (lf 46734814781461) (lf 8781596043866528170054) (lf 46734814781461) (lf 46734814781461)) (lf 1702428837122228282)) (node (node (lf 783713206245908618) (lf 7895891089861657165840) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 138001394393243) (lf 9076680867865308987406) (lf 138001394393243) (lf 138001394393243)) (lf 14564384921) (lf 3440913)) (node (node (lf 50031738740763) (lf 8043708243428550230044) (lf 50031738740763) (lf 50031738740763)) (node (lf 1728707) (lf 945838390623125526) (lf 1728707) (lf 1728707)) (lf 14966972575) (lf 3260741)) (node (node (lf 11544100996) (lf 945844441829752844) (lf 11544100996) (lf 11544100996)) (node (lf 114912724033677) (lf 1098986069003108390) (lf 114912724033677) (lf 114912724033677)) (lf 132507191861423) (lf 3178869))) (node (node (node (lf 900812294115631236) (lf 963877533244899358) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 168229171789875) (lf 9076743914961557405704) (lf 168229171789875) (lf 168229171789875)) (node (lf 1098999269854716114) (lf 135256305746036) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 16980549853)) (node (node (lf 7674638256168252850312) (lf 8043483061248158040088) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107741) (lf 693636807732150292) (lf 8389107741) (lf 8389107741)) (lf 138003542139091) (lf 3424537)) (node (node (lf 33537051025429) (lf 7379535385880762466334) (lf 33537051025429) (lf 33537051025429)) (node (lf 47834058006599) (lf 9224263832052555104278) (lf 47834058006599) (lf 47834058006599)) (lf 1777873) (lf 3408207)) (node (node (lf 11879653513) (lf 10805788698) (lf 11879653513) (lf 11879653513)) (node (lf 122609439662223) (lf 1108019656671526950) (lf 122609439662223) (lf 122609439662223)) (lf 16846348531) (lf 3309947))) (node (node (node (lf 42333143965709) (lf 954870335063883822) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 9395552268) (lf 65424633159703) (lf 65424633159703)) (lf 103367511432038939215052822) (lf 1056889)) (node (node (lf 47830836387863) (lf 7600770212876601507868) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325103) (lf 108856349179924) (lf 12819325103) (lf 12819325103)) (lf 6241869853) (lf 3260711)) (node (node (lf 1302559) (lf 9298140884738121613342) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 84665751093274) (lf 48933166948361) (lf 48933166948361)) (lf 132506789159081) (lf 3391835)) (node (node (lf 1342130966160048138) (lf 13153894433) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 5436416017) (lf 16778215474) (lf 5436416017) (lf 5436416017)) (lf 205616728432726) (lf 878301992559493136))) (node (node (node (lf 7527046286980976582794) (lf 1117002666804314179) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416639129) (lf 137448349712396) (lf 12416639129) (lf 12416639129)) (lf 8191327264458147414166) (lf 3514795)) (node (node (lf 48929945329673) (lf 7822230220953321111580) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564857) (lf 15972810772) (lf 1564857) (lf 1564857)) (lf 16980353181) (lf 3195187)) (node (node (lf 7010483411371519295630) (lf 9298140900131284402234) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 119310502109321) (lf 127553684439066) (lf 119310502109321) (lf 119310502109321)) (lf 16980467885) (lf 3309923)) (node (node (lf 7449468967) (lf 16375881844) (lf 7449468967) (lf 7449468967)) (node (lf 120410953392339) (lf 137452107808836) (lf 120410953392339) (lf 120410953392339)) (lf 66528306077785) (lf 900827138058944536))))))
set_option maxRecDepth 524288 in
private def p24018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14ba389c7690a5d125e3ad849685f71c5417d46778e260bea001c67700050fe618c83f887fb0c641fe416f831605ba059c19101650d1618b834482e3062c0b8407780ee34da695c5111a5534d60cc8d349a3f065c68f4339803a0ce268cc1911a3133d63308cf499ab0c6c66a4135894204d266bc3eb19ad03060cc80c08177066405d40bf833202fa19bc31b066d02f60cc80bc82b306540ac4157832a055a0c3c193030d060e0c9818286770c6c19d4411863e1042207c31f081d103618f840c866b0c6c19a434d863a0d321a5c31d0695104e18f8412882b0c7c20a4111832e0442085c197021504360cb810c8303064c0c0418583260612696c1991a5933fe18d8cfe998f090438181e08e2f0bec2978cc70e2d1c3638682fa8e330bec38c8716993f09040f18703993e1c0a69fc173014133c61e0834e98af014c05b807c8f1f030c0b98cf0879f015c69f43c98a92315c3c74213879e14d41e4420f841e0c041094d4d8ada165a6a5c3170dc51bee3e686fa98d3005c1c445f381de17cc078470f80261c3a1a0cc6906811a6e385869a9a9317ec2f147ad8f221eb262dcc5b0de9351e18b834099570c5c65547bd98a21c72336c6210cda1ef26a2c0c302e603da6a1cc8f0355350612c8c789a7f05cc053478d8f761e32655ccab03591e063c085489a7b0224045893898cb152463283409a7706340668277020934e6011821d00ba343269bc2cb02b934d611880bc9a67144c32d4d318a3211f2697cc5303b934b61fa8239017d34ae1f183c69a530fac27785448437086c2d445d58baa13de27b864082bb06540ae4d27857e18ca692c5bf197533fe00b8cfe9a47126c28b83e50a8934860c682bb00ba053a335c0030cd6048a350c279092a14bc35081009a3f127c08646e38dc606aa68ec0190e1d346e06386f68d471dcc3514d19844a0f84058439589b60e5268bc01d0021345618e801706da0cda368c7730da131762dc854c8db30c7406285bd18b91a0634086d8996b32d42d54d1386da00fa688c36d007933e602b8cf89a17063c27580cb1a151b0636086e58f321b92683c18f1a0d1c3e06186f780aa004233dc2fb0e1e19ec37b81e88e230bec08187110d7f1ed435f4d0f8e220bea686c18f020a02d435f87b50d3d1dc63b8814c8d871dcc3614d0b857e053a15cc5c90571342629786a18d7e1ed43b6467d8cfa1a82369c7cd0da5341e08286cb029d34162f28d038dfe1ea63dd87a89a03322c11e406d80da004267fc381066d1a9634086a499fb1c6c19547778eee1522365c6cb0f861af23cbc67d0f2d33ee1b2832108891ba634086e899f3030c0084cf7865a1112392cc6f0e4933d611283e10b550ae615c86348f670afc27586030c6a1ecc3e0c7c30f811c863b3872099e716f42a646c58d021b1238dc5490e361ee43bb4cf180ae04e23a5c3fd0cdf000c3a587910cdd33be0b9813099db06a401586db8db61a0e3dc86829953323c0d646e38dc632a41a14ceb84b219a2674c473069d339e06380570021339628e854491eb157430a42bd857a0ad415888f4857b23bc15e8914869f0c741a7413587d604d2671c05500f93386163815b832a056a66fc2dd0621337666884cc99b716ec2a64135865a0e1a099c135001604ca66cc31b0a2233546664cd7865a13d41d44cd589da13bc19d4cd38e1e0bea62cc54918b2077a666c3e5199a1512668c40f0822170c2684ccf86360ce2666c369078d332e18e80109993015403c4cc78d021dd23b8c52f0d961f0c3b5467f8cfe1dc42974739857a1ce2662c533078d1ce627381e907361be4384c7730e711ace3dd86b28497092c17d87090f861c3a363c7ab0d8d330e1fb80c8998315d42c845618ac2185265fc5750b1d32f62df854c8213065c0844cbb8aea153264fc7910de1043e0cb84a9021d05fe0c982e102fd1b7664f86dc8d331eac34c4cb98aee15321a4c31d069132de3e186ca996b0bec3cb87990e2532ce3d587bc8eab1f343aa473d8f9a1cf2658cc8f03511de63bc85488d6f1e4435b472b8ece1caa37ac04f03fa078a335c66b0d8d19e633c86f4995f19cc3794cad8cf21b8a655c6e3068a32a633c872c99430c6465046978f761a5a653c47301ed19a633481ac994b1cac3b386e08ce31c0c3388ca38cde000a650c34507fa1c9e3938c9f8f761d1a64ec32b0ccb1c6c33286638cc6000a64dc71b0f721bf264cc319083a1df264bc56f18c10fee18c83fa992b31bc3a2406b809201aa353c7b90d4d0496024813d02491d363b3874c8efb15241fd877d19271e443a54c9186d6158a647c5490dba1eec3bc4c8d86320ff41208c8b8e9a1d9c3824c89840a06b2643c25b18f3152463c82408cd31b7433486ff0481321609e80d89907314437f4c81847a1bfc33486dd035531fe12d824098fb1df42a4468d8f721a3263dc2490a9208fc63cc77d18ef1e44381466b8f5619aa63ac0b700a6028a639c6ed0cd21b740d44c718cd6000a637c7b90e3531b60d68c6798ce1b7233ac5490efe19ce33a8673000501ae09e806a98d7014c0084c698e4e319e33486678cce000a632c77918c71eec3934c618a9231640f146ef8f561bba336c66d0ef71dec2a44c5f8cd21b740d64c5d88e6105262dc54918b31bbc62bc7ab0ef531560d68c538dda31463dd86dc989f01440ff856f03c5) (ReplayFast.packedGroup 6 0x3e412980f280d301a401586850d1d0b2e12c8e3a80f7014c05b801318ae01ec165815a9d43372c2f48cba9d3f12743094e9d89320ffc2404e9b8aee336a65bc0c508ea17042084561851615820a6c4eb0f8232dc319829d029917d628c82e90bea195a74cc4ab051a044274bc239018139560db85591caa06aa74ac4ab02193a4e23d834e8d971b2c0804db7874a36da748c2ed1d1f16b42d242ab8b5a163a154c2a905fa0aaa332c665065139ce739895e922b045c48a4e8d9afe07723d1c74d0f453a2e383823e9d1306bc0d04e87862a19d2742c2491cd1235e47080dd117922e646b80df11713a0e12984471ab13a0648d8953022a25d249ac0c7099204c2498c8d5126a04644984e7f836e06a273ec01d033d1b8e22c825f0dc539ee33c81e09cf301143394d3f80ae34fa73bc3150f0139d623d82669ce725fc08a892a9ce30a6464f4e6f88e61052736c697012d315e0098c5687930f246a64e6b883a0ca2734cc7d18ee08f2733c7210651399602780969cc7323c6444e61862e19d272fcc6f0655397614c8c789a4f09746934e5b857e1dc602f87709cb31db43bb4e57992a0fe271fce3f047d3956656878a9ca706bc6fb4e518ae61532632c35718c9393e2fd85de9c6f15bc71b4e4d840a06a2725c71b065139260ff81a89c8f00c40604e458f821c526ebcdd70ab1390e0ff81ac9aef0c646bb4e4184a206826aac0471aa9331e14c804b198d38fe64583fa9c7b1de43b785589c77319c0d54c5983fe316271cc57519b538de02581de9c6b168c32d42818502184a719c005017a02ec11a80409c6314e429984a5093e3372717c4ed09a138b600e83369c570bac0c2403980720a240884e29894212641a44e27818a1042712c5c30992031c2094e2398aa313a710c22b0181387e07c80409b270a5c6c94e1d8a3a0f1270dc351069935de22a8d769c33096c0d54e1784be06aa70ac4471c27105c2084e118992031c6d74d7f83ca35fa707c30706160942706c25d0481346e18f8d1a99cf0c7c6734e0b8306029a704c2c5044e0c426e1c1e51b86067a0d3c25b034d381e20e85d09c0b096c11e4e0383be07940cf8e01835e06a26ffc47d01e137f620e8ada9bf706840cf824303ca08f438181de9bf312940864df7848606826fac25b1be706ac6f8c1af1b5937be0e381a09bdb1eb436f4dad9b5a06826f5c451068537a61f3834a9bcf0a0c0e54de5838a378e12681a09bc312b41fd4ddf87de34d26eec01918d5376e0e383770acd37661fc8dd786a23756223834c9ba7111c2f24d9b8702366a64dc47319d20d341f2834d1b5e0dcc6dc4083993608fa03fc083000a01fa6e8c5c3082610442308db89b9f0ee46d04d338c5a0ba46994dcd89b20caa6e5c2810c2137260f08dc78e0608fa6b0c36d069909b6209840d000e111c6b0426984da0bfc1344dc5852e31fa6e1c1af1961370612f84590bc536fe0db81aa9b7b10d419d41c9839218426ddcdb1082536e625f84c50a8936de00d83369b6b10d46d9c4111b63001c19d4daf8b861052193c665064d36b6121823c9b5715dc6a84153826206540a985449b5310841fc4da78c2215926d2c01706da333a6d1c2790e2d36861b3834a9b3f0dac1a54d9d840631626cdc017199d36661f183369b2f097c0d64d958d6603aa6c9c25b193d364636b82fa8f6b1ed43d74d8f83fa06b26c6c36b0699362e2b385630516362624e86109b0f0c6c2a64d8586a2105c6674d8383fa077a6c0c357068535fe0d7819e9afb17ec2e74d7b8f6a15226bcc3430e4f1c9c1fc4d7781f603a435b8ca29aeb19cc382823c9ae705cc04f42a18ef631f43778c771a9d0a7e14f82a0819f08f406783f89ae3092411e4d6f87de02fa150c2a1062135b6311854c9ad713fc167815c9ad331bc1924d678b9e35963b686fc9ac7090c11f4d61999e0d441a14d5f848617626aec3590685356e1d5834e9ab310841248d019a020fe231cc5bb0c7218b26abc1f50b4e16926aac0ab18e21a440344d5380aa006c18d80109aa30c6c66d4d4f852e34ee11f81e11a73090c0f281a29a6f17ec693c7790f52178a68ec5771a270c7466d4cd1883a0fe23e6c2530bc51f0e00e833a8f7717ec21085ce8f730c7468e47b58e9a0fe23d9c01d03451eae33387a198c60d0a3cfc5a90f331e5c3b4479187be34e2350c18f0d411e1632e87b28f070c7c668477f892234ea10dc66104351dce00b8d128ecf197469342b98cbe0ae23b1c27d04c90cae18a832a8c07197c301414d831a05320a5c18d0295053e0c6814e815f06440574325862a0c92194c31506510c9e18a832686870c5c1a140b5832202d2058c191016116ae33085aa820b063c0824101831e0402081c18f020518d632e86348c63197431846338cba18ca2d4c6610b511d0e3b987628e631dcc3a1470b8ee61cc236bc7730dad000e38580028e0f1c2c38346bb8e161aea357c70b0d5d1a2e385868a8d931d9c36446b98ece1ae2356c7670d591a4e3b386928d131d9c34447418f321d0239bc7990e6d1d5e3da87568ea71ed43a9472f8f6a1cba3afc7c30ebd1cd63e187348ebb1f343ae47758f221e82355c7910d551a463d58690892f1eec24b476f8f761e12342c7bb0d091db63dc879e8ed71ee43c145498efe1522297c7750a5d1da63b7852e8eb71db429747158ed6)) (q (ReplayFast.packedGroup 6 0x7a615b893b0b8e25e40cb88cf04f20bcc0cc88b50196259402e821d0b8a04fc79c85410a7a111419681e912e6372c37c42b78b8a066445a80cb12ca087415b897b0cba04fc0cb88cf1e72150418681890c2a0b6447a855b12c225cc13b8dcb05f50bce2e28199116a032c4b2821d056e25ec02e8197119e1504186819512ea01fc179893b0c2a23d42ad898b12c10bce0cc88b507ba032c4b2805d043a17142a0853d0b8e25e422283210e71032e2e28199116a150418680cb12da0afc110822512c225ec47a893b0b92066c4b542bf819625b40cc88b50326252429b8543056e25ec2c3897507ba017c15f867d01620214043808912ce25dc2cf83ca857f066445a80cb12da0adc4bd858712ea017c0cb88cf061a0c243678d0b04a225aa15bc65d027e066445a8197119e064c4a488791e721504186818902ca24ec30a82d90a9e33d43ce8719029f09cc2f68900819704fc0cc88b5032e233c2c2858912f625d402f84e9056e1b3c0a782bf019625aa15fc30d0612094215bc199116a0f8439b8398827f3ce417982f50576050c15b813f057e25944b5897f0b0a25ec7aa8199116a0f840cb88cf0a8202d468686a3092212543cd8979127616ac2a78f229eab25944b58199116a065c46780210336258265ac22507c232d27a9c195033222a44878f39043a08944798585124d1e661f0879919e93d4638a873507313d3e4ad8f17032a3d3640f8f4892b73c5c79c8193032a046408f88171e91249e0c98195124e04544ad4f4b8a860c3c2dc86051ca216da7a4c5370606196432b897d8ae6317249dcf39127625f2739c221004209dc33b86e5037925b679c8193032a39ca4aec5430a7a07cc6c383a89277064c0ca895c92033ce40c9819512da24ec08b89009e8f15d46b64c598ade31627a2c77b0dde360a7a1c5750b5a1534311858a9e83170423884149e7708942d4479f844a0f843cf4da3892a368a79cc193032a04cc4df4f2583ea027a68cc4dd0c3a12f24fdc1c7033d1a863028564852b1b143528f3a82d7064c1a3893f0aa227ea0b3c5370a860f1423889f682cb089424a8279057e059c0b5816902ca0bec35186c30529059e15f84eb07c2089424a82790e2e14bc0b381630d4a346409e86a085b321e40c9894905b217b44b64dcb8d861a8c2498f3c8bd7150429b830d060617ac79286109a1f09dc110802105f6343c3518f388bdb150429b83030bda3c946e54f3f861e0c0c1064f3d80460f7c79dc1051e7304f405a4d0f8042088468781049e6f007c1c447578eb61d5c22e4f358326065408f81190c3a23a2799c199032622b4112894a9257064c0ca894d022e244a48ac193032a2452494c199032622b41f083d91296166c4a148bb832606540cb88bb022e230214acd19027a0402148c199031206540cb890f125624a445488bf124e0a4414a865d04f208941f087190f3a16a24aec929022a25726c8c11509d6257a462c193032a065c4628115117d253e06e82731b2205c248ac915129d364e0ff8d929e6311446d4463989de18e2752c34b069e0d442238ea49e5f19bc1fd4ed99e323b626c1c04f1b053cb60c7818b08a6039a795c18d0322012c0324f29850a3c9e25281109e4b195c74d865a9e470a1c2e986149e4308c40604f1f809a000a78ec4370872151278dc05100053c661a683e5069d3c5e2ba85bb0c6e18b2754c1f31de20e942c78ea90b2133be003800519dd3c5629086569e2710746be4f118ade1522767c4ef06720fac7674f0f885a333a786c41f07f50ce618d83389e17004c6354cfd862a33f23bec3190ef93c267828ef69e0f0dac2b34f058332065402281f3003201e273ac30d03260c0c0cb80ef1cea03c2781c01300793c0622982591ab13bfe1a881af0ad13bf60cc819301413bee02789a49df3064c0ca8309060627dc468c0c7126a234277bc04b1339343e35f8d0e8ccb0c543324e679cce1c1277ac6710481262e0cc8197035e0084021898a9de7152c16282c90b213bc600c81f303451b8e18a83590dc53bbe02b81730f1e030c776c12f09e60572775c377069534d601d804107e634d2774c27b03413b9e1d683571a8d121e18e859b07ce0f12241c4870a66120a772c50d05de20fa771c31d07ca0f1a0c3c521030d0b8618a8bee82ff05fc170818508de145420a4ee1894212641a64edf8a6214ec1e541ef83e207b418841eb83d607bc1884ea587f2325664a83288bab0b242ea4de99d8637a42db422d845a3a94761834a9dbb1a0c0154edb88a60fe276cc38b06993b5e54c8bd9075a2f3a76ac3e901813ab620e8eac9da7129c25183389c6b0bb471a4ed18eba12ea767c50f0a8a126c24c83388bd3143c2f44ecd89fa0572765c4f902b93b260d18283033d3b1e00a81c3033d3b1600a81c303413b0e1f885b69d8313d42a24ebf833e0b140d04ebd88f603ca75dc2c103453ae628e86588d2b00ac34186949c6b147471a4eb781f600b201cc4a900713ad61ab83288bd3126c6944281850217a42a64eb3884e0ca2756cead06553ac63a783f89d5f013c0014ead992a0fea650c45319412346152812e918706640c9819711a2227c04488c29d570c5c3714ea9803a0b242c185d506753a9e2c6858f059213ec3204ea587ce167c11685b69d47151c333451b8a36060272ec6bb0e5938ee2b88e5c8d1f) (q (ReplayFast.packedGroup 6 0x65445288eb0042088413b819311b20c342a086150a9e02140b0808912160d8c16a891086c714dc0cc8543032e156c2d68043079a263417bc47b06990bd60cc8195114a23ac010822103262364283830d0a8218542a781890a7a065c34f86a30d4a1cbc3cd85ab1222156c02189071306124c1b2852f06421364222890c85b30c342a080b11e9e18542a78f390332064c0ca8197023e228c45b88d304ee088401082d911ca156c2d6804311b6264c17a86e703790bd60ca81990326228c1ef8197116e124c29b85430d461c2c0598363010a0cf41d683cd11bd0b660c98197032a3ce4058811f116e06644518021044209dc16accf50f3a1ba40de40cb9e7202c4148830d0a823d3c30a854f03260654065856105b2047c40b82d485b306640c98189032a22ec452881d11b22444483811d0a0e19841f08cf50926008c3cd870b0cfe0d9426d84d919390b56186854101623d3c30a854f1e7206640c98189032a065c090811f1146205445b88e511b619841f08cf50926008c3cd87970e160d94001872305aa1da426d8dcc85ab02c40c981950a0617ac470429183260654495811f11cd05360588541061a3d3c30840cb8162150418681950196244c7a788f4819702c479c8541061a064c0ca811f11ce256c47a40b19e7215041868199032a032c415890f115202c4110822511da249c0a6893b11ea15747a58612829b032c0588f39032a243c0cc88a9044a249c148822111da0bdc0c988e3032e22fc1818495029a040c06d80dd0ec624120a6c0cb01623d4c4b68195033222a410e88f31e72243c11289270b0e246c27383dd05ea0be40c988e303121af435f87c10eb618cc286814d123d05a60b081691a12040a148c195033222a411088ed032e22fc186830f003e008c48b855f03950a0624a82790e2107a618783030b460842058c195019602c44158f47032a032c4158165861214f409acf490c8102c60ca81930196238c0cc88a90162247c09a808711f6168c79f413581960654058891f12da07a4271892103263ce42738e810a46243c15a865d02ca238c16a8197117e0664454882b0312253c48285ed127609e433b82fb0cfa1b5c0598171003e008c06f8917124a0d1c09a40b1832a032c4b681e909c624840c98f3909ce3a04291890f056a19740b288e305aa065c45f8199115220ac0c48089129e24142f6893b04f219dc33e80b30162008c02d8cd7122d07a60ca80cb121e25b415a865d02ca064c47182d5032e22fc0cc88a910560624140814d123e0224286894f1b4607a20a6c6170a6e0c0c0ca8f390196195c32c8595105605342d08291057f179c2a64281832a032c48782b50cba064c47182d5032e22fc41581890c661f2c38c827304f207a60f4890482cb0654065890f0326238c16a8197117e0664454882b1e7215040c4852d0a520f741f083d91d02249c48f85870af2160c4b682bd029a18cc3e5871904ee09cc13c88ed120a24ec2ae8280829b14dc18181418c2e166c32c40cb9e72032c0a68165052605020b2c19903263ce4065811511620654330865d124e257c2c1858512a601fc02f8984829b06640c98f39019604544588537032a0c0c10e8219044a24c449c89270af616142ce86590cb605162df862c8283064c79c80cb022a21044628141091a12544ac85eb127505060c98f390196045442088c5028209cc13c81e9127905060cc81931e72032c08a88b1056623142a08189032a150c33b8cd305f61e5c3618dcb12a20534687814502ca1c5c6c884e902821394740810512ae160c00f832d124e0e2c2a78cb482cb3ce40658115032624bc4a881991162150c18781650b52249c2af85b70b36167469e895482cb02140c98f390196045429b85430b2a0ebc1e58954828b062406582b319a6053438c87cb0cee1e5c33e819903263ce408a88b10a6e065418181450162148c02e805f12623a042c4858712da249c3198f3b0c2e165432c414d8332064c79c80cb022a22c4159819507ba0f8474089270b06161c4b6893100ba0532065c8790732032a0a2c6770e2e19f40a280b08197065c46782d91276197c0cc88b50326252443c8f3903120c2429e80cb12f605944bf82b79e8e1902065c193129221e429b830301960b6c4b3859d027f1964692865a8197065c46782d91276125432f82b7019604fc0cc88b5031206542a1830f0922153c2db85270e320afc3e5896500ba268403f858312da13ac31a4527833222d410c859d12cd124632f87850c0625fc3db85850e3208744b242d9856e032c09f8199116a065c4678541061a062416c8491131218542a78cb512f623d42ad8961008600844ca449190f20e6678b8f48856f065c467887904e609e448081e98bda24ea065c197119e21e42a083090a7a17140f4897f0c82032c139827912023a8449d40cb861214f42e281e912fe19042ba8197119e21e42a080cb019a25e4179843e8197066445a80cb12ca087409f8197119e062415b852b0a4e1254690893b0da20b6417d42b7861214f42e281e912fe19042ba8199116a032c4b28197119e21e479c8541032606543c88973056e13a42728e8112f20cb421d82f38b86153215bc199116a065c46780cb12ca1e444b9805d043a171409f819312923ce42a081891a42341c36686d100421afc4b081010ac2058c49d865f05f5) (ReplayFast.packedGroup 6 0xd5c148457d888e134a2bcc6dd07f1158670d832888870ddc1a64441888614e422045518f7a0ca2296c4870f0114a614d84b91919133e26780b08a4f1e8c2e74525853612e471f4523884e2a3226fc5710ce913762298f1b1d61136620e841f151d13560288d4e89a70c646bd4327862a0c9a140c18f050112de0c88e72896b16044ae415380aa054a258c0511b25125618d8ece89230c54638416b87c605aa0b4c5bd02d1121e18b800287c309f477443d9808e3a8a1e6c57719790e561e98394876f0f8479d43af8a123b921cdc37d1e1d0e660628e6e86cb15cc74743638a1e3a7217ac5731d210b86275876685b30b943b142d589463c8a15fc51d090d0af61778f14830f0bbc0c342b9862e0b8215bc4a70ac10ac618d8ed2852b0fd474b4293851a3a5203bc4f900ed0a4620e82799bd61144393422586c20ca2110c289021908761f480bc83d316b42b2416b87ca0cda0b4c435082205960038cce829f0eb41028caa829b135429884d2828b10843be414188b20d0a09fc4f10c8104d6113820a820700640f9819e8197144c32c40b599761902058c537032606541818f39016202d408c811f0206032c29185250a0a237c09a88e9056a18cc3e38797027e196432d8575028904fe0ca81990326228c2ca859b1e76239209ac193032a3ce405880b5023e046440b8f4702c9040e0c981950232047c40b83090a7a185c09a8f3481973ce405a82930326065479c80cb016202d408c8197023e22dc24a81991146205c32f8537060604fc3ce814112620ac410e81030a52137426d88e911ba160c47285a90b2a3d1c32c41038f96064c0c481950a5e18cc08188e8828306540cc8193114606240a0852f07ba0f8446e858711c905060c98195029904fe0658f39016202d408c8193032e065408f88b704f20664451865f03120504498813f029b137426d88e90b12237209fcf39032a064c05880b5023e0624065865f023206644518197116e09e40a08931092a205c29b8303027e23a42bf858511ca1e7c2ca8d6d0cb10506158821d0e3104fe0658f39016202d408c8193032e065408f88b704f212540cc88a30cbe062415a86330e321f24112821d0cfe239449883dd0b0e2372081c1950332064c45183dd07c223742c188e4816b02c479c8193016a3c5c081811710723d22081c195016a3c5c7a640b5832a02c479c813f022e047445d83090a7a040c26e84db09b212c448a8909121a19042be814d1e7202c4081813f022e065426d890909b224340cc88a5016a24440658141010a021c04488f703d2242a0a6c1951212207c40e8199114a008c48383270a9a0cb42e189e4828306640ca88a507c208942a0853d01661a8c3cd8cf50aa211141968906820706640ca80b11e7204fc08b88a5016a24441f082250a0e032c45d8279092a197c0c4816b0f3214bc475854f0d4a040c0b480b282070c34187801f039502d60cc819501623ce409f8117114a141c06588bb04f2125432f853703120c0c148810311d6050429787690cfe1a9439b87c9029e23bc10e80b51212160c0a682bd0c2e1c5c16d86590b3a23da0a7c291032a161448a82b9033623f205ac199032a22942a08543043a018405a839b003e008c19089070abe0e2a0a6c291032a161c2c182bd0c6624520a0c0b11e7204fc08b8195020623ac0cc88a507b20f7c48589070abe053a081cf390162045c1488199032a229428380cb117609e424a865f0a6e0624181816b07b2242c0a08117032a066445281891176141c148816b07ba24242c189150b0e0af40108221029a18cc0b187c50d7e040a148c19509ba136c48a8583121105ae010822102d214bc35280b2829b06640ca88a5031214a41ee89090b0e160c15e89150e321f2c319413f832620e40cc88ad0a860c3c0a68f33043224dc09f859d0b6d059e01183df052a14ba0a6c0b10326065446c84df1072066445680cb1e7222ec13c84950cbe06240a681670a9e04fc3cc894a827f14dc18185ad027d059e0c98839032a23640cc88ad0a8206242a1830f02ce252c2db814f0b2a24a42ce89430e2614bc49b873d0d4a1b1414a808b076e3cf400f833d071224fa0b3c53703120c0c3cf8595027d05360c98f39016222ec06585370606149425a85050a06250c4a3814d029e252c0b581670cb505ae0c9819511b206644568279092a15042a1859502d63cec3cd879d1b960a5479b893e829f150c187859b0b6d05360c98503128e149441c85370606153c0a685ab129616b432d86590be232ea0a6c193096e065446c84df10720c2429e87950f821d9c15b8914819702c479c8541061a06640c981970196045c08c88ad118220e44a6814d0522158430a88f5127e153c4a58f3319ea1e6c0a78dca852302c479c80cb022e064c08c8839073105360588f390196045c0c98119107224b41cc8f390162032c08c81970326045c4608199115a0084110894d1072150418681950c2218540a68291016a017402f89311282160415f429183260664456830d0a8218540a6854f032e230401082210a7a1a7c35186bf0e5e1e6c3bf85ab128a252c2ad893f092633ea0a6c3e107be252c2ad893e819702c479c8541061a06640ca82911e9e053430a80cb05b222ec45282d505ea0f841ef89110ab6241a17ac199032a2294475802104420bd405942d58332)))) (q (q (ReplayFast.packedGroup 6 0x30c58e40ed98b2110c0e380ed0e7131b618a8007132a241a496c4ad1e2d198626680b081930a6433040838192003c041856b0a9a16fc4bc40838192020c18a8d0518620a644964b078d123ada064c0c90106003c583856b0a9a16fc62dcc8b188b15c45db4b8d8ae228ea584c04b14852c1e2be80c892f315c4618456189e2162a064c08301b603242b0492d9a822eb22b0c5611215124620e8c6c824f0a6c25c8051062a1244651874b0d8e31dc09348f58406078a3a4c41d127115863a485610ae2003c2a685bf160915863a4800f0a9a16e418a85490e422c0420e85608ecf15c45824749810615cc57f8749099e2b5a3a4cd051609133e12c84ce8d4710743b344cf853224b222fc427185905363aa845e8107003c26780c305ee0d440a687490a9a16fc2dc808311ea1a8a490c57118b523d64bc890c8d472c1c6228249084e1a8a041c8f5171a2484124842706520a640414749829a243c2b5874892f30a6c02888d992ea30b23a4c315000e26520a6c4cf001e34842a685bf0b720532292c56f1611053619084410186053468688d9053612e44bc841f1e1a14943a4824304921b1c0928ef114f525e625c829b16021074154897891b32c14620824911b225b2686c0c3170e349c6868b829a4f030c5674d21899e030c2b583150afa1e4456744cf9682032468284ce98b70a6462d44cf9696241c2b8857c854f0c0c29e8309054e133a687c571169534364b682491a171c1c684c299047d341e2b78b449a0b003c6924cfb8ad615225a7c57705e52ad655a8b4e9777096412e8bba99eb2c042dd8b0499a739a4693841719a533ae12980f48af3365c22a857899af1d1c3a78c510e0e06ac7298e0499a717e46af4cc3883a1ed2627c6f3189d32d622a86dd1c1932ae20f8ea4993b18142ec49938e92264c3a74c95801e2f741e68bd8991b30ec1e08ab09917001c12c896d195a1c1c6f94c6d9e3624e262fc1ff1c0531660e3837718b21ce25a8cb8d01862d4262cc2930ad1313e38284d49717001c18a8a8e97131de412f8c511c852c5674481aa925717dc495834e951f323c5474b0980a207fc6e18c5895a30b8c32d4abf849e068a55ac0c317152a3e12c8e691ca606aa546c5db0bae26861438e9e932b1dec3c089938dde1c1c26a498d8a9a170c5c3498b9c762e1a4c4c2991c19261614b825903fe388a4c1c25918d925fe0618b7692f71bf43b68d7c92ef11ec67842818cbe0a024bac249062a19824b9c28f048125b620f893892d709646ba496783ea317a4b2c0cd01c92586028895f852e257612c8ef492b70c5433849598ade3a1a3c2c3a10f09255e2b78c2a92ab03ec06b4953818e2dda212c3611d6d0eee1df83bb0a890d761ae84250651254618a8942929f323c6c7494d827603624a5c47712930ef41a743c98ada0f224a3c04b14ad25160258a649287000c49c4941862a327249fc2990481049e09380e304811ed622a825d0f6a352249ec297189d24ee23286be92731d3c3918766926f1c843a687668afb107c18a857d122924c622a84d2925f07f4334492d83fe19a2495c2e91d7124a621083fa924f2c9c0628bd4924b2c9c0618b6a8ed32f540638b6a8e6f1cdc3b4492191ee031458a40c98226032248fc8d30481246e08980db1985245e1ab8915883e392a37dcc29018e2dfa103c6fb040d244e20f84d292231074269490f921e031c0628b10921f2df40618b4091830144460490d95f60314562490b95f6031c567490986ae1e5247ac90911ea031455f49098226031c47a4907959e030c56246e98dd214ba482c1af05952406124823e91f7109c64e48f7969a030c5c448f5958e030c56848f3883a3b6a477c04900051e7e18b879e91db012c73048c58d4e1bf23e4c41f11891d0e3a187c891d7107475a48e9809219ca473c69701292396382823e8d4b092435248e383fa33aa470c76b0ab10c9e1ab832691bf013c33a48db835e387a46cc2971d15234e6ca86fe919f02dc03c48c5883a2c22460c29703c122ee0d78e1884e712b4646410581ce03ac1398104916b096c6a548b181f2035a08dc747191a1acc08d80ea915b097468248a98492035a452c3591d6521e61ac8841883a1c9241cc359083e1c92415c49f0215205e1ac8d468f97108479747c7883a107c5804221844200fa3e2c5310a760f12084c10900751ede22983448a5b014429647a385d6060a3cfc66f1db51e7620f879986ae1c9619487250f2b114c1a147919e361e02084c109021a12a401f44fd80f201f427e815a8f0b0e9c2a2477f8a2238ba3b3cdd906511d8e239834c8eb701e46b780808e73001c1bb80408c2b0a1c30a472f8ae22aca393c195033201e2388c49908891c2e76d835919291be62b887768dcf0c5472546dd99160fe236bc3a1017201f2368cf1b0d9f15bc3c046cd9a06352226fc05109bd1b0e78d872c8d7f0dd41a646bd8ade2ab2352c297047d1a8e14b8e67047d1a7e07080d68d1714c429984448cff1c8c19446618ce208fa319c4110c66105231ac22b017d18ce27684448c070a2c30a45f188c20d322f6c29d189d17ae1ac83288afb0d442be834c86e70dcc233834c8a47097c0d58ded1a91136629184d91569148e20e85228b930c5478d45ab8d161e2a2d1c3590b3f0ca439283428b0b0c542c1c5490e4215862be85608b03) (q (ReplayFast.packedGroup 6 0x1b1402882a103ba3a1c2b78c95090e114475846c58f222f3c150c007062a0144362856b05411b1648a800f03ba32f448b829700a21b1420f80070f6e25d42288bb307f23a6c6468992922f0a5c02886c5083e0774690897519a524560038315122a15ac4ca4915852e014436281dd0f22003c4ba8cdb1831244e2b78c168f6f32f45da46d181f203d2362c1dd0aea2b5c36283150ce301443388dc48d8b003c0ee8cbd16051a06394872d18ee187e6568df48a5b1144296452f883a35e220dc243083316ec64442f1862a1b42082c419083e0414297845305e2003c0ee856b197a2f741fb879101b6120c19089170b8a11045cb826904be25ba20ccae105e314bc22984190836107c76d87471b961ea41788bb488372b5c29781050832114c0ee82590836105c20e861e8cd331dc6568da28c3f2c0c58085bb0ef9106e12c81d70f3d106600781dd020a0f562b58cbc820b14bc229891302090bc612e85e4820b14bc229891b03ba185c18a84d318fa152433a841b08321adc649872b1e5a0ff43db87950a0a0f541ac84bd0eca1d7436286810e260414178808f02dd074e12c87790cea31e462881d3035914be3c88bcf0a5e308c20f861f0f22356460d461f8c3e15ac48a461f95aa19a420f87910c3e134a334c79115aa2bdc0ee8315131219a457a4ad59a0a07724c4c79115ee001c20e898915a924c60d78d4a823f1adc08f80ea922f003c66d8bda922b003c65e81dc91a7114c12e8cf50236048408e88d31c19046e229811b07f91df631b86dc8e2f014467a46dd8bb6175c12185f9047a340c2f146698b7624c230fc455183514b636e83f90e8e1d3c6288707047638120eec52d03ba187c5a580c3170d187e0ee8bdf0c3e19a46e581dd176d1a7e1a885f90ad119a60ee8b048c3f1e440ee8007062a187c2b58a8f1755187e0ee879115f2107c00783150c3e2eac12c86688c3f134c30f84550492309c62e8c248c3f1ddc2698e690d4e1a7a259c6ef18ee34ea0eec52d09660774492425783fe34ba0eec2991bde245c2b584b304ae107c2968007062a39dc35786790e0e08fc1208243048a091c50c81a303ca077416b844303ee24543bd84d30efa0d541a98cb3089e12bc30f87169433063450c423b848608ec58a4a19831e035248bc91701860a642b8852d000e39dc33c8707047e090c0d181e503c2012c7788a56922f37bc14c85710966095c20f83151cee1c1c11f82491646286448b8b4296470a64383823f049215c40078315190e2d1c62e8b489433003c0038b2318ba2c9422883f90e8e1d3c63187071aba08fc6ec8a188dbb114436e8c7e9a5f34bc121823f0dfe1c0462886ef1d1a06a2697c1a1034606bc0f28d2f035137be259852d1bdb1e444bf4dd9848637ba4bfc97f167537360e38a269b97107c76d874f0e0e1d1c62880071b4709646f944b38966095c2b8841f1b46114c2694da38f222f3a259c257083e12cc229857109a512ce259852f8f222e8a259c31504b238ea12bc52d120e2b8461184530ae214b418a82991c7615243bd878109a6095c39586b90e9a32cc757841b08321e5479683fd06b20d4c259861f0a5e1b14340816f0209187e32e861e98471e44578452d984614b45ef4d2188a23482296c2971b460144611800f062a2c1420f852d0ade25d461e8c41090e25f43a78c431b8711441fc4da398461e4460e4d9584860362477c31511dd364e2dc86050bad3646243867e9af715ac2a64d6f862a1372655c1c70205308e02885711d0d2eee2b88c1c971715c42b78c228f230fdc3c84b518c6e162a55ac4550a45256e2ba8bde91ef15bc2b88c3c8f231e4404188f6817f08d405f492b8a32195247bc8f7121f15bc5ec48f78afa2b8246cc5b90c0a24aa3c8c08315c20c54655896d07823abc54c44918b5a159a041c90f010612443c88bbb062a001c54786699716075e0ec81d70cd11e46487895b0922020c18a88d911ee1e4455a48f784b638ec3c88e8511ee335c5a8490f89222eb246cc95b0922243c4bc805119ae0a5c46c48e9862a23a26b6cef10206349e12181af19012e2e18a80071716328a4adcd271ada12444858051052e256c7064d6d892224326afcb4901862e126acc25908aa0fe43a387a90bc9353e18a89609a7b0bbc32d4d2781062c0a5c4c56f1711348636e8dc499eb115412e8ca30e961adc63b80eb023e3832669ccd7187d24c6498825d08aa334a66bc00f1c71069e0d781a699172b4478b492f852e24ba644c6370bb512c62b784b098b7319c644492f84b624ba39cc56f1875124624887390106001c62d8c8b1606262420e800f160215c471c8b0498b7003c56b8c5b12da38e43838bb504ba35c45d94c8d8ade2ec2248c7390106124466b8cab12da1c1c656831519ea3c7c2b78dc5191933d6007857119ea030c5c28b8704b638e46b88b8299eb341c5a483c104b6363c5484cd789221ce40418b03120e15ac007854d0ae2371467a87070e91290e0d781031485124639c8491001e110c2b88051052e2edc4ba8e3917651246483856b001e153418a8571092233d25c5cc771be20b2a4c4c45519ae0fe239cc98917161ce266bc25919ad262639c8083001e2ed412e845515ae107c6ac83f917661d3c71c870713122eda686c0fb01d131b651a8d1d146d31662af85928e7315f4636444396c6) (ReplayFast.packedGroup 6 0x23361b58cce9197030c73a43fd8cc2030c1fe82491cea27ca459c0b1095a3c243a543fd818627dc18c8193032a065c07780f104a6111c11e87050e9a0ff42568e79026110ee0c9819701de3a0c07842a3938606541848303032e0a8c14b88cb12d2033447e402393ca15041868199032a0c2429e8197141210ec4d982511ae20924213870511fe22cc466872106560ca402f83510046267c7818990854f14dc15349c98326065c07780f104a6111c23d89cd13da00540cc8197007600f40d783511a9527164f6801f0a82150c1c389e506b2352c0d781b70ad228124ddc31513c126de4ff89b111f627824dac5c10b7e32a23bacbab00ae1dd24d6c31d197512064c780fb13610d161a2848113910d161a2800d00160c340c98303032e03bc078826708ea17cc65d8ca8890312044dc49058b823942240c345000a1204612804513aa2414121896a920b24140d049ab8bf63952468c9e9075a27f23dacc531b1d1dd65d588d119510d163ba819903263c943ba848113d227241a289b90f6a1bb462881ad04b227523dac9b903ca26ac77e81db051e02c425681df0ae2280c1d587b5099232844fb49ab83e63bda1a2c1e50332064c04f8efd03ea0eac1a286ed1e12064c0ca81db051e1ed4061812e868b064c0cb8c6318a20d140d6844719d51dd62408c2503ca3bec4d28775139207f465787b5937e076c14b89d48eeb26944e481fd09023bec61281e5032606543ba81db051e04bc06189d503a626e23bac4810de63bec61286728cb703146354481993a196c4fe8303063a14dc24085730a9a17042e1865689030c7465483cd195234744d5831d0a8214dc2a1853d1736001400587751cea12043da8f431b1a0ea23dac5370a8239d4240834d184e021477d81990a86065c58a838b007606bc3da89ad13760b2c4eb49ad935a27744db89d9156a276a4d6c0851df6278400182cb12da26b23dac9c513a627344e889b5139e25bc3da4b1586120c3c1868b151c812e6e18e8ca91a3a150429b830d06120c3c5cd800701861204128834d03422c544f08105177132a629b83090a7a0c0c15284cb016126ae654865b135626940cc8193078202824d5c19903260c3c181820d135632ce02b809e8cc314dc184853d06061982654c05713492e6e29b8193032a14f409884cb173632ea468c193032a0c2418188d0993b0c0c18e8537061214f415180b109a2133464ac5c31975196e29b85950606196c32c4775801614dc29e80550ee9196e32d8c89863a3492635c537061214f418180c30cc1196e18185370b2a196a3bac4cd0ee92eae29b853d09a22eaa613c31913ed19861518660984b0c5c4f448fb862a23ea611c3210a8614f40f983a8978307f40d44bb98106275a5d5c0b106120c0c1524b9b8a6e064c0ca853d099a132c315812e8eeb150429b81930612150c18180b102a60a8a38fc2a30161186e391871f0e421c1c3ba8549047e186c2e84b23845e072a15bc2b1056e0dac30a8982962b0db41b581ca961b1294085423189ea10fa021c01d037e08c40214af986ae167a57bce5d06852bd611a80c095b7066c2ed4ad980aa13423afc2e701e60602320c2c90c8112f626d83f58e2a1d7c25e423987ea08e2118c231033d2b56219895e82df0b6c0b749938096199a460c27b19bd1b6e14b8dc7118110966df81b70db6109245ac4511169262627685130a89260e00e81a089732eb45db84b916c525d627784d08f1b1e346a6496f92de2e6c5cf842115a525be4b78dfd15b125be213841f17711c3614280ee84eb0abc13a870c847308e405e495f8b7a104a4aec23d0dfe318c0a04951894e18322bdc0151bb6071c2bd819e89ef16b42c7858b059a13da492c5bd086a10421a0c35b0681247e14280f2923713b424c850f0a8917a6667833b0bd2104a48bcccf066e126476044dd862a2e2204cc15f0131074e12c84dd03ae074a48ac3170ce51d2e18c874a92130c5c1a048d38ae2331a36bc0130dad125624a87c28f7b005c68846c38b7a36d20b3c19102cd092e0ff856f195106d60da81b1049514a60fe804f1305137e2b78d9c89bb19d44ae81d51305046e18a84df0d86137c08d83150a521372361c6c312111ede18e8c6a8e2f068c693819e89bf137c48a4529883e2bf226fc11b062a137c3db8961176a115412e8cc3052e14a448b8cb5176e16ec38b44df863a0c5426f85bf00a235ec33a44df862a137c48d47b792c22eba3bec7070f6d1c5e20b877c883736fc3de8224824f10744a841218ad61e0208fc2591ad9046e08f81270236114c18a88d300a2137414b86730e96105c20e870509722efc11f841b1781046e18a811a823f049c18a87170b72014426e82970ce6105c3828d631939047620f8ad68237114c12c811f0236048408e891e823f09642298ca30e96047c4ae4717824e1c5c18a841d09b91c5e18a8d6f083e258456d4127824e0c5438b8d4f1769246e4b08bb68b93107c5864127824e172448a4907838e00540d045c9862a172449c8417083a241c48bc05112be2eca48acd4f1745241e31b8d92824f049c18a8c1d00a2000c3dbc96d160907766b48744820b07740828925120e04140ee87b715aa107c6af8443000e14b2483c1dd020a241a3dbc1dd020a37b23c8c63719811b1612d8d8e854316b42b141dd8542077420f8ae083bb))) (q (ReplayFast.packedGroup 6 0x43617f82fd021a05740ad870f0221043e01a810e817b08ac05e49178a220f2a481c5bd1b7523fe176865681a7092411f88c501a523ee21887c291f336c4207428b99223c1c1458d891b1922ae2b9863f1155237619d8c690669235e0c684eb1c8a0b822afc2370abe3b0a46ac007066d119623283c491a3182c18448cb82220c2413f851701ed060e2908182919333bc67c462789ea0fac184428d89560a3430840b5816a189c09f48c7885a0c22461c25f08b203a2456c8ad1c1923060b980ee917f2c6c5928451163d166e2cd83e70612119c70e48bd87720c22459c3a5067522be25681368ebf1d7c0c248ab8b5a162a453c29716dd12f628283d3097912362468714914714441a748a18a2213b421683bb06120c446cc406181e203dc2528060913f05cc078477599d20e64239848506e614443ba8f1909820c223dac04b14bd1ad635a86b70dde31f400081e28f4315b473140cf8dfe1d1c06742cf89fe0b3c0ad478587c61dfe1bc83368eeb10443bf84148e9716f421a80228e4f0c7c64a406d863a004c0c481c701da01b401fc377007d1bde1ab83248047008c20846c18016028a2f4c0090a99008e01185e88cc3008c48b4545804626222a1c0231235150601188c08a7b008c3c243bb80460eea29bc0231e3907ae01181ea83df008c0f744958046125225ac0231c1112160118c9a8903008c6e8447f804636e214fc023053d0ff60118d28868b008c691431180463362187c02319c90c360118ccc8613008c2a2430380460c42108c4471a9106f61198ec2820309c4070802102021b040de4199803a067c71685870acd065e0f68237033d0656778810303e6175462c419380261bda0a9c1731a8a0346078806184fe044202ec36d0ec5008e1848061032a0664186830900ba015c4ce8f0900c2232c0cc8197134a008c4f487bd131e120405587cf0cce1a1401381af0f69008e184805d00ae26940308543133a3c2418d8537032a0c3c1818317067a31c41e38699004626d4728821113fa234410184df0f423992011c30900ba015c784831700061cb429b8543067a0f1c1a280051196008c2a08199032e280424284590282228c1a8803d0901017602e8153096a0a3c4ea80230a6e0cf42a083f708fe232c2298f09062e19cc3828193032a065c3cf83fd047e235c06889b0896b0174465815308a622ca0a9cef90611017602e8f090612064c0ca84ad0262031c61386730e0a0184099828f068a275438f823e80bb01740a989e8861b006c3304153888e0c341a28152861b36340304153832e01840cc87bd061a0c3c0e5819f003a018202ec1530612064c0ca805d096a015c77b89350a7901760a989e9032e01840cc87bd1df60d14184853d018e1324465848100b914f63a589f682a71dd44f48efb068a065c03081990f7a0c2465480c7119614dc29e89a5090201740a9899d00362b643934153832e01840cc87bd131e232c240802301561f3c44f866708e20d8c34286c70051017618485410a6e06640c981950a86065c0a988bf1142232402e899c914706640ca8197117a227c46388c300ba265a3dfc8d7120512d6030801b00a612d238fc2430f651bd62bb8d86889b170c20644458aea361a184c30906061c7c29b853d09a213342e184451b0e0182222c5370a7a10162ba84d0829f001c0a742a5800e101419d4189802a27ea030c1890a7a150c0308f05075106264f0818900c20e3447d89b0831327fc29e854300c20ea422680550312064c0ca812f06120c0c22282a4889b2eac4ff84458a8614f4030857513c2308c1d488f919b506260cc8195000e1982058c1fd18e6360a030c06113c1018e010809280c31efc37a88a3062a02c430b88cb0a82062429e8063071e0e444c389bf13620d140308791000611144ff874f1c4a109c4fb83f91e1a142c22683f49147016c77b406180c222aa031c0b1068a1e444db40618332064c0ca806111ba017445740618332064c0ca806300c2228a37ac0b1068a1e441a287bf0a8214f42228049033206544d889ff136e04f421386f5114d059e2498166915706640c981951266235402f88aa8f7f06640ca834500fe2672310c54b0b2102c61848303054a275450189bb0ae20a640588f09095a19cc3df862091fb1a4403248f9801a002439348f18aea3542465c02313711ed600e8345033d1e8602e88f88deb018447846c786a20ce2330c3451991196e2df85f68be7319c0d445ef8f6a1bd225ac1f30e4d10fe09286c718e1008e01189d488770d4413942a784b635c2151c7a10dfd09ce18b87aa8047008c062830d03260c0c0cb80f101de11d4133414f8666104a011c2a7029e28242a0830d061214f421f8251136609241518273054e2734061853d029e150421f8193032e17cc0778253004600743e184b50e2d0a9e63582a7087626c21fec74b0ce612b4382897301610a9e0a789fe84e70a9c19e865b11f9053e153833d0cc2030c47e8ca90326065c33080c301de03c42f7844704a60a9c19e8273139a27244c889c506360f344e681970326030c078844701de094c0cc830f0606281c106814f196626a2139c193032e030c07780f1088e094c2dc8273001a32ea153c3fd1196030c66b82a691fb150429b8193032e37fa465ce7513d109ce0c98195025e04c4147827287fb0ff44d788cb0cc1) (q (ReplayFast.packedGroup 6 0x104420a831f18ba032c302842f0b3215141c1856288ab11442108454884715c412d82990bdd0d5621183550651173632e865f0b991d0e25689be85c31d0c17047fd80ea377a05dc3ef01750aae2b982aa8be7013c0fe85f28fe3012c33a47e5862a1b3a3f0c42f08c61032067c0cf01d117c61b485f08fbf06dc72447cb86321f2a28dc51b0302147c1a747db9ac20da408547d78a0a1cdc1ca47d5888e36a23e8c2531ae91f062b88bfe8ee31bfc11e4703927a1c0c35246dd809e325a065c6050bee0ba406546d38bf6375c6a4466f98de3aca326c00b01e518e628884b713da13bc3c14227844e08ac27e45af8ae60c2421e839d0b5e162a1c3c6050d4215a41f883868c63005c6b0836d02d626941a5416b82d6368205ac4f10169137e02784de8c4f17042fb4613884225ea2cdc51d0b35054e061815289ef15cc27b446588ca1eca305c4a119ed175600b89e08b0f10d4481455d8ade23d22adc0c3113d065e00e81968a5714444ba4485818a1212285c3c1069513862e089ba899b13bc4d544b78942189a25ac5211a79123e2b78c5e891714642fb40bf9b6e0e940f981031de2157c65f8464806f0fcc01b80be88cb39f400e833b1c5a17542c985910ae6157a22ac3190cdd00966318025068510660288b6287db012c52543df81f62bb21d7c3511b6d009662886b301d200940d542f989de144426580c712e90b4614b8c6080fb0e8403e42bf8a2e119418442b589360fcc1844275917e09d422a8459174909d66178453175109c60d48c83047d066e0fe8203177906463698274831711fc6d7414d829a1c4a0b3c51915a1052e289862c8203097436e40cd9c7210641f685bb0c6e175c143831f03360334080814a82af14e429f83a8829715d43168513099a14e429d84ef0c26162c3218115846616da080c5bb0c6e10642eb83ed050e0b8c0f740cd88320fb416285bb0c6e175c143863904660c0c168855b0aba16b42c3860b1b26153c006819b063e003c18e85750b8a185c08181570c9a18b46998513057e12d46988d3d014e03dc11c8293022a0ebc06687fd10f621cc437881f10e2124c32e83d311ad033608087f10fca1f7c3e887d70fb61f843ea82b5091e09c407180cd0295040627081670cba0be4295889510ae21b44188813019a04020b3c19103161f04318888110ca215c4368831110e204c245821904e20acc0b3877083170f7c0c582b511010ebe1d7850b10750f7e0c58847096e1ffa0c5c19109160f7a08ac4e1107e220c44c888d11121fa443e88771052062c2868115091e26ba326c3ed0c7218dc20c82c50b76175c143823305c60c0a31cc5bb0c6e10642eb828707da0c6c2ba858b15b607bc081856707d60ea41718638833710641f6819b0c9912d617684b48c9b16ec31b85d708320a1c1f682c50aea19342c5800f001a07bc0818ecd05c60bbc097464d8aea18dc2dd8233053e0c0c316864b0c9a191c26188b90a7e16cc30948b991a216da45bc24f06051916277850f06110fb63c885750c6e16341f685bb0bae191445b8d930b5a182c64584ef061122de31b85bb0bae106414388b71c7200240cf48b78f2215d431b858d07da08dc12785b70c960c0a322c7910aea18dc2c683ed0b76175c3228e39001215d431b858d0b76175c2ae819e8f7f1efc45c80e301c222da322c5330c8927b62778511099927a64ea89e5898e0c224f0c37f0672129401e49dd800e26941a6478d8ada23d4101878d0dd926062e0841492470a146fc442584b2109248ec01d151d065608183a51b6e07cc2af87c30b1e15d40ca4199838e0e040cc49199c92314c4c84341862e0d023c2c36b0f0906f631b83370f2206f42c547a381421e8c05144eb863e2412273c00b000a1d2a271c4e315922cd420f8b4c89c7138c56384271661138e210841d15850f7e1ef871489c3138427384e309ca2472273c4e1123213ac4c044e189c2139c27489228c8b19143248613061616da4edc49b07d611b46c984fb0611276624d849d054122861ab8eb28f1f3a4c23d85c1137632dc1cc88a10f1d275e21a895e93ab105420989d388d610c4184443f809210fa4e8c1f307421e42466c01d1199273e1f283f3014125a61ab89691b011e161a6834b0f0a26923c7cee11db21dd6062877489db13b4184414f886a16f419a814f199d0b0e464878f058605724e6c1af130522f61de88bc81d7352407586bb8d761ec22ecc5bd0bb1257612e895c859f01fc2c88ce3059d11a60b98d4501de11a408849c98382067a4e2c5c3063e32e23d5c31706ae1eaa4a3c051128d270e29f8cc491cf011c05588e70ccd26fe0248317087d26ee00389b988e226de20a89b5882226ce1a78f190a2213b47708308936317042388632891b12a4252853f0a72333c1d4418f831e12322a0c2c10a811dc61ee8770935f19741e98e5a935714441f18308935319542898519081d18462538610934b145c330499f863a1532337c66f07f125ee124897b1c09231611e88c512a9267617e8307041523d602788f48d8f105c36349978bf638f24c8c1ff1c6d263e12d8dbe93130d844b949878532310a4b9c25b135525a62238e1306511afe23386be926b39642e7493392362d242398c1a923711c423a8b3a8d970d3c78c830e8307374c1a7415b85de060a0a5cac1052e033427286cb0295) (ReplayFast.packedGroup 6 0x2a6c5fc82990f1900c603b834b0043017c18a80770ffe11c45fe8473165e11ac15c8447056e00841848371028628ac6868aec8043111c15c807700be0c543ff846b08e62cbc2388bfd056e008407485bd086618fc2eb85db13420ddc01840e9862a1ffc2de80d501d217e40a18309086618fc2eb41438d6e1b7c18a836f06e22fdc5158dbf173100c61ef8a2a804301dc02f83150ffe11cc597847117fa0adc1a3835108d60ae42238bfb004228ac775837117ee254418485fb01d6352426b888b01aa057c3d787a701f21a4c3b585590aaa06bc13b83d70446086c01887ef0076022400280a1153500c618a8a67015200c40a18085012202f443141438a1a0c544ef89e30ffe000418b8a9b0766339c39f873116de1cd40b1839305f6050c033421b862a1ffc0098d1b00762dbc05b81611535008618a805f17f601dc3ff8473165e11c45fe82b7068e11ac4ef89e30572111c00f80210612086c26b87270a7a2bb441582bd01f6200c40087f501aa0f4c1c9850d0bfa1cda010c31517f60d445fe836f07e62fdc4a885fb1a9203543f787a70042238210dc31500be299c00f80770ffe11cc597847117fa0adc15c838b0e4e086c15e82a4856f0c5412e8bc4854b017c18a87ff00ee1c9c5ff834708e62cbc2a38447054a02ac54d80a1014a015c0fa8b6f15da0a7435a8d0c854b17d43ee421b81822bd414a830b1b4d017e15c805f07460e7428c8308823317ec07d880e80bf1f0c03b82b904360cdc1b389d300be146429b405f80be016c03b821b066e0d9c2a18119063230b415282b700b60c5418b889b1116221428283d3072a1ccc39e83b10b2a02fa152c07704360cdc1b583191852345451889f913ea0d9c2a1811905720c542ff85fb185e11ec23b8b410612135c57d8b0d01f6200c400880d07a61f5a02fc07704360cdc1b3854306d6046468a82b906260c6415b85190612135c21884f915f629d45188c29185a0a942fd8c2f08f634945a08b0d08ca03ec79087f300be2002152c3150632226c4458885105a14141e98393027a3b44399421b823201dc198834a82ff0c6453a8a3101562aa208cc077068e38b203bc319062e304c18a831717de01dc08c839d05521f0c18b831517de3ca479382891305046603b8315062e2fbc15c8319088e04642188435061211b4440846f054a2c3208cc317062a2fbc3e18077062a0c5c5f782b90632111c1d1830908da22042378bcf1a3e0a4c41582850bb205fa03bc31715e2046403b8315062e2fbc10d887b068a0e741548587145e102407d8b3b123617d415e80ee868b0c5c18a8bef10f610d415c8309074618fc46e85871b2622ac20489a88437046418a831717de0ae410d834506120e8c3e14345862a0c5c5f7839d0f85086e18b811900ee0c545f782b908620ffc18483d1073a0aa451780fb01fe24cc59d891b04360de415ac5b31b15086e18b8c1913ce27ac15c8315182a17ec306889b110a136c1c987090e6a1e6c38a85070a0a210c4458e350b3612d4431889d0b2a086a154c39d06f6005c19b411980ee0c5418b8bef05720c64223853508da143c440846f1676046421a8af101f628bc152cbcf02ff0c5c5788c1916760c545f7825d01ce066460a4119862a0c5c5f78bcf04ba2bc407d8a2f1b3630540738c190b7a21ec4af8101018e237418b8c1d179e2ddc14d8af1062a2fbc1d28a731ad60aa409e881c81cf1b346b84077862e2bc418a831717de0ae418c844701ce17e403b83a3073a0c24236888108de2cec06a825d179d035607486bb0bc501de18a831717de1f0c40080e70bf20c5c4f389eb062a2fbc15c843101aa200c1a285170b960cdc6db830900ee1fca06ac3d3062a0c6418b8447082e100c21883ff0802203426d850507261ccc39a873d0eba1c541d984bb010a044c08c80d50fe61aa40ac83af092d0466089811702321fd40bf87fa81cf0c5c4f389eb062a2fbc40782a518320ad420b843107fe203424c88010936172c40180e70d621a9c4548bce8b970c5418b8bef05720d1428b8db7061229cc1f4805f80be1f3a24dc80107fe20342188417057203543f986a90d66039c40183450a2e0cdc6db830900ef01dc6b583e70b25039e26d831506320c5c223850507a60e4c39987350e7a1d7438a83b3097617f4499816101cd126640782a5056a0c5c18a8bef06660e7419685190cc10ad618b8c19062a2fbc40285c70b9620443fc87c309f60e943208a731ad638943f9813d16ed0a9618a831717de16f443d84350bae18fc24c83351b760a94400850f09a2354c15a8a731ad61f3c02f87f289330c5418b8bef05720e941ce8a731ad619143f989d7027a254a15cc49b09320ce418a8319057211845fa4881985e11ac60d422b99f2015c1e780a10456391a43dc435019911162e1844490ef170c1d18431097e36ea439c39b10e21dfe1ce877e90e3170c184847f08de10520eec1dd07f521be52e8a0f036e29a221ec4f50879211e73f8d57108d21b614c88e290cb107c4a048578f52393a423c1b70aad20ee4e48302906307f473f482983fe31544c8449d9d6e03ec1a88dd501d10a36146849d01e508c66678231066d207e00a819e90271e546c28eda8fff0c645fa4527883a149c668465d8ae229fa2b1c1ad0756158a108c7a90421166602289148ac707d41e7442f8b82))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec5bb803115462bc40ac813d10421f4c044808b00ee38ac40c40e18042034c018834f01c2050c2778511061a0d320a1c5c107c63d04206832d13b903860698d8d01c1038e09e87be81c3034c07180e10fb60d32070c0d3069e00c407181431522088c1a68d6106d20ff415b860d01c1088e0188ab11556034c299851f0a220adc3068aaf0bf60eba0a1c0d31ac20d3c01880d301c60d341a8832d065e0c44207851b056e254417c814304462d245a18a1d164e25cc58e422385f60ccc2fd822286670e5444b42fb946603ec57e42f98632203c3fa82f902c22e1437d85fb17050be65a48b430bf62d1a111ca3901f62c0a08cc03110061fd41a280910f9e0bec3fb40e180622a2c50a8aab15622a4408c8aae81bf038406f883481c733a40628473069a0cb431c840e81a70c5418b8bef06322fd4010837707c6034c597834d018a0ae41d487b9062a0ddc18c8bf50042034c59780c505720c5c5f786390db2182c20740d3862a2f14010803115362e6412c831506322fd42a3886d17fe17bc70888a680e30d143e7403180420d1c06980c500e20d1c01883e306260ae46ee83a881a701c418a834700620c5c5f783bf01a612dc1e083e301c6104424085c104462ffa071c31500e20d1c018831717de2f145978b9907822fe4063837081a70c5418b8071069a2fba038c34700620f8c189831705f201c420b833309ea0cb42168435071226945788c190a3e2f3c12480e317460df459d80c510e203c400880f901a50df612c8d710dfe1c1462886ad0356236c45440e3862e2bc420b8a2f06c62cec08580fb118a202407187f486c70314030407186c601c41c5837d06710d8e17c803107c6387217cc071043700846c64071868e00c41f183170042086c60a83c1077e0e24038421b80620f8c010834706c633c41e18389071614e410d82f90f060ce41a3832f19cd0be601883470626102c65c82f884370c5c15b840f081a086c60c8af1018a1704253837f09522cec60d8119145d0e2e01883e307860e8c184438989ea231a038c07107650d8e01883b900e200c41f18021068e0ee41968317078a1f145e785330a220e2415b836318320e941c543b980620f8c0108347076613d4216830e87670f8c0b2840f0a2213342f883c4868f0c6418b8c13068e0ec6010834c875f225c407839581be210a1a3c31900620c5c60983150ffe01c61b483a3077500c618c8317006205f4609403186ee01c40be8031074a0c5c5e7843518322bc420b8b3b14e60c5c1a3825917450d1e1248317118a08f4517870506c61ab46428b7680630ddc19c8071062e05f459d802106ee0fac018837d070228bc1d283a314e60c24289840f15e2042c06380fb068e2dda01ac47f089900c60be831706ee00841ca8c19124a031c5bb82b709de2bc4273832f07d601c459d83a5019a29cc0ac803109a204f428a8827102a028406f80350fe50e560be831706ee0cbc1f58bcf00e200841d283a300620dfc673838b862e2ddc53985c515e2056409e82491046206c30a882d0b8e0a5c417881d0c4a1902018c3890a66339c3c1800b006105f6010834e80e300841a780710a6a05f2038c3770042031415c8313073a01c215cc4ef09ea103a038c0c5061210b43c18057079e05cc03880a082fb0ddc0108317018a249460c8bcf0002151c298853302fa21c407880f7183a03e412980d3014e07d473840d3862e2f3c02b805316ee29cc15c8af1027a034a1bbc021062a0c5c1a78bee86e326145b74363802e339a038c3ef002201c41d480171c410d1e0ac813d0fe50d163fa808910050bee1f7863485b30c6418b850908b50af6010834885730ae414b829d17a50ae65b4829916f50ade21a85bd08190ad620a840f0b7a1a2a152c2591189088e30b8654843710b40b6c165081d058e0db8bac829f16f454684fb09e2161a0a1cb47146e03ec58040eb862a1ffc00d801702fd03a618c81ff175903061b380c1066903561438d8881830f8c6d0408786f60c2203bc31716ee2bc45398159027a205202fc36b029d00c63d180c11c420c04705402180be0c5401880e900ee00845fb4077888e01dc02f83150ffe11cc597847117fa021c0188bfb0bf60adc06a40e9862a1c9c3ff403180ee0c5402f87ff08e211ac23980311a3a03341b18c8a80630c5402f87ff0b7a01dc2388bfd08e62cbc2238bc5006210cc31f8100810f017c18a80770ffe11c45fe8473165e111c04380e90b7a10cc31f8101178903a602f83150ffe03a45fb87270043017c18a80770ffe11c423580211b120bfc32b4021862a017c03b87ff08e20084150892a81d30c5402f8bfb010e135c01080770ffe11c45fe8473165e0ae418c84470a9e17ec306887f092603a40a1850b1536058c2008407178a224444d825d01ce03ac215816102da3b443a8416386263942074c08700be0c5403b87ff08e22ff42398b2f088e15d42e184bf0c7618b414788ad1789021e010805f062a01dc3ff847117fa11cc597846b0572111c18480e917f60ad45fb860d0bf621fc1a583bb07ce0fa415b8a9b113a1fbc075886b0aa6021c42a82d910c5050e02f831500ee1ffc238892a81d301dc18a805f0ffe11ac2388473062616f407483631ca2322c49540e9819a00c602f831517fe2f14018831500be1ffc15c807708d60c241d583bb0772) (q (ReplayFast.packedGroup 6 0x2cec08587a3030228bc07d8071154503ae01883791c59034e20b83d1006201dc3618097062e305407483e506f628bc06980eb05aa260a075c097062e00c403b8af10d8630642ee89eb13ce00d45d181b71cfe212442a884f10961b842ff850905b21ab43aa871309d236544c140d3862e305429f8af1183201dc01a8603174639fc36f8c7701a6189a074c0311c59025e010834f00ee00c447d8021006201dc04b830f06ce0d3206fc473018a0252058c111021609fc06840ad80621f0a03bc031062a0c6418b8c130ffe01dc716836d06ce02b4010803715ea33c405f40ad86320c543ff8317182600c40568e2d06da28c41a88c2900ee02a401a80010a8e39f40b181e50056077c3778686815b0c543ff8319062e304c1b580de80ef0c6403b8317182600846788c2b00620c543ff8e2d017e29d405881af0abe02b4070ccbf08c902c618c8077062e304c0108cf1062a1ffc05f8a751b1a30a46158d61146239f40b180ad83ca24645d6407786320c543ff8317182601dc3b98a31155227e401a8031004236346148163108a212442787d901d605fc05680ab066e0cec1cb835106ce1c2439a879b016208b41a789b301d20f2c42886ed0a02136c342818f005902c601a88450b2a0edc2ce885280ef0c6418a87ff062e304c01a80310002151c0d7802101be35846c68351146230a405885a70abe01dc2ab80eb02fe1e1c2b986ef03be079416740b181c20c6401881af1552151c2b9858f03ca02c45d640e186320c543ff8317182600846b08a3101be0d440d78aa9017e05fc6ad80e081d30c6401a80310002151c0f181df03ca32fc6718c31053a2df2070c0350d2a3992051c2e30cb1019e00d8080806b038407480670042028c01a8031012e04541b38117067610c407183bb069d045e36180070662062c6d988f90a96163c2c582cd027d045601880670042025c01a833508620d241dd80e3840607fc54b40a380ce045c002801b002e0a5407183f1022a00d42ca81f5062e2e8c1028aa30146046404f411580ce045c071833107e2001c01a859500620dac1b48ec3022a008407483070d8636cc0c588f9027e1882071c123057a048c0338117002e006c0038005006a165418c83e7024a0c04183830b02863b7c48b83cb02ba147c0ac85330a2e02540988bad15ae297c58e8b630222260413580e282b307fc01a41438246019c01880e9066a025c21883ba824b0f9c03380350b2a086c2db412380ce045c00b801b052a001401a859503ea0c5c5d182051546028c04f83e70233147c1e2411780ce00c419b8067006a1654070836b032e3b0a074c0e90069038601a831703fe2e8a069c2531ae22f3a033c315006a07fc5cc4035862a019c5fc8035153607f45cc4035862a0c5c01a8bee81a30314653406780ce0c5c60b80bb862e2e8c18b83130632304c5a78c1d006215cc2758ea908ca306c53981e5179e096c469406985520c22033c067076201a401883670042025c05d84310d9502ee0188021012e23e46d9854b069e14442b08308812f10b41b4833480d3019c10d8069032e37a204ac0d101ed01a62f88dcf006205f41de88fb0611019e18c8c2b006a0c6455481fd175900d60108cf080630c6418b8035182600c410d80d28063008418c8035062e304c0698d6101a60e9418c8035146230a40108317182600c405d817f00d206bc03385a71c3601de2ab85ab005501a618c803500ed019e01880bb004200d40bf87e701a6038419687e309120cbc1a887ed063229d45188c29155227e44fa831718260e3418a8001035e00ac03486870d12087c34886990f12019c2ac84e505760d3c1d58311012a025c3f5850705b6045c25d87650ec21c643a986010851038601a80df8632008418b834d182501de0b187d8806b008403b803501a60d3405ec0c705720fac196836913ca103a03bc02100ed022e4a6813680ef0c5c0698035018e01dc4eb8c1900622a8c708840f130230745e78af1082e0cb460d8249053208fc37e87010eda1bbc2e78d7d0bf23054150855d182d01de01a80c7004201dc2e0808b082101de18b8c1b01a601dc05e8035025a034c0638313065e004203bc31701a600d406389251832131c0188d2b154601dc06f832f07fa0e6c253837f0952305408c85fb0665037e06980bd8672022e01a84c70116034a03bc31701a600d406384c7167601dc19c808b873a0e2203bc3fd095203c201ac31701c20084069808b00622bc401a80bd18320adc2778d2b09a2145403b40bd862e038401080d3017a0cb45e78b77006a307414d8031154600041248159047e1bfc38286b30d92037c256840f081a03142e08b3b1836058412e89650245037e0698317024a050a01ac0d3017a0cb4045802100620c5c0708aa30b8600d422684c50822270c1bf84a9018a28bc59d818101f6046205ec08b00420c5c0708b7700622a8c069816918322bc405e8bcf02da105c0ac8389183a36bc0628b3b02c2148418b8b3b18322bc45e7824916ee20f44198e0f12461fd406f82970a8220da0acc24901a60c5c14d823f0e0a1ab46428143874a29ca05ec0d30042022c0708313028614540188d2b09de034c03bc3a5062e2bc45bb8031154629cc0ac8077027a208404480910fa602f440c414389de0e240b28cdc8117038418b80d3073e29cc1f783e30a6a) (ReplayFast.packedGroup 6 0x31dc6d6404184ba005448381c70486257411e83510dfe010435980f9118504fe0008b7d063e009400a80c5002201145b58b8516c6039612d86670ce635d46288705047631fa012cb63027e00745108b6b170a02345bb825b02822c4422c80250dfe368c37086b901c905060008b6b170a096c09f801d01aa2df418f80c5124a2e0c56782491aea0114008413f970a2dbc510808d16ee0d645b581411622097409f4141800228845b5808d16ee2df456781410b7a170c5c18b8704922294213861a82832df406280d5063e104420a80610a2a32ec717413f88b204fc0a0419180021c6c452418b863e10bc3148c5c83030c7c0208e310c6504fe09f872881ab111c5be831f16c603545bf818116d606445c180e703162e120c8c1ab16de111c5b180d516fe06045b5808d16ee06445be85bd086a1254011826d018a1ca43968669162106ae5b5818101aa2dfc0468b7716c6111c1ab8d811a961ca40d78c771b5a064600a801d14422dbc1b081b71a9506060d58b6281ab2d8c0c08b6f16d603540008b7d08ea17046c38b1102db15ac48e40d5811a2ddc0b681ab088e03544c187b31de206bc0e281e514ae352c6c4882906a20a845c040d5811a2ddc0b681ab088e090c06a81910ee106ae5be81ab16d506065b1816d17062dac5be831f0302062e23a85c1031506065be8b6b035605b45c18447011a2ddc0ca8b810302288448381c701aa07a20c0c3590302167a0d5c25b04b22e1423a8b10832b0004125419198c631441a18eff0355063e00089348303109c567416d96fa05b45c2818116de10d43e189db067106062238b6b16fa05b45c2847516220964302846d08c602340c781c7032215a42198180832305b45c2808d088e2df42318b6b08ea2c4412c818f031216f418f854d0afe364a0c7c32116ee28841c38359126106061c1830882db00045be85bd063e15342b5808d16ee111c5b5825b0f0231f43bc8cad0f5a318c0d585e3068606bc34f4163960e1b82046cb7d011a058c5b78b6302da2dfc18f8d61144205fc5c18b6b03022e142e0878f03171534588856b01f5060612d898f0dbe31dc6b88ace82ff0adc36185f1099a0d3a0b6c00108e22e142398b1104be111c5bf831f029e2e0c2918d37036e15ac510854d080236920a7c47108d6118421a814f01820c220b1c08d16fa2d8c0b1816c82df000462d416d96fe2dac0b68b8302de2c4412c831f01f615ac4c6817d800238ea0b7c0c502de2e1465b89b31e8105be5b58acf084e25ea0b6c00116d60c7c679856b159e05945888425151e005451041658b7a03144da86d882c72d8c5b58b7d08e62c442388b8504be111c0468b7f02c62e0c073c0e7159d058e000831f19e615ac5478c7d002a1adc0728a2080ff01fc1a541598ae22e1a09fc6b701c902365b5808d16de048600e8784811b2d8c0008b7d02422c4412c808d0b86262a07dc00104b203ea046c99f000215ac5be8121162202345c284e1151d0236000857b144215ac5be8121162209642ee87811cd232b470b8acf04920232090cb6308e61dd42de8b830b822e142428b8702422e04678842315290486000825b0ada03ee7428ace81cb3434567408d970a00045be8b830b7a1dd45888acf01f6267c4de89c116c6097c0d8808f1b2e2dac09f86b90ce63434072812108ae0b6c046870702de38340c8823c827f000467d40a5864209646df8b7f01f6007c5bb81ab035a0d640d780a50e0a35c45c1813f170a050472e88c2827f16f418f8c5d070e14e429984050fc1029600081f506b203ec39586890d7219cc40b802901ca02341d580a902be029454a408f80022c4407d8b630dc21b7c656872b0d121ae43398c77008a04fc0728b6b02be35c45c1812116ee0d6440b80290756023c05480a11529048600085bd0242267a0a1c5f705d23794132413f84b22daa092c5c11371048e2398cf082330a842fc85de822f0eac423408786fe021a08ac20300021b72075c1ab0dc21a2435c849c81d306ac1ab855081a711cc062840e807b088401e40bb97ba21b462140ad800232c204bceed027101fe23083ba80ef108c5a54067867e0ca201ac75f01e100c62b780218cea000618a8031178a0c540188b99006a151c00083150062008464f831717de01dc12d825917fa2cbc499806705ed008618a803100ee0a5c14c8b6f17fe008470840718796245c15a406780ee031418a831700622fbc3c78cb71d263d0478c83750a2213b2018c09700ee0c5c0188727183900c62a38001006a00c40f18097062e0a645e7403181d2079405d80d3012e0c5c03b80ad086a3064578841700e2306c01886f30dd61ab43b680d90ba235f409d862f182a019c03f859319fe014c69640e98176034c04b831700ee02b421a8c19082e01c460d8035006200042a381df0dd61db46be8c15032a03860f982aa817700840698097062e01dc0568af1082e00d4000854714e602ec0f281df0de61bc43568c77190a2ddc7088c1d1a122f3a05dc09701d200c40708e7d0176157a069c097062e01dc056843518322bc41248bce80e3008403b809700620c5c3618c1915e201c40628b3b179e2e8c01a8259035a320c6b8407180ee260403885c1082210b42a2407180ee1704038841101d6034a038c53f0a6a025c18b8af100ee00c400588d5018a031c1f283f306f6))) (q (ReplayFast.packedGroup 6 0x35d2162c00118c10af600089928577000433842b5800225aa157c0011a810a5600085288527000436742918002258213fc001132909b60008b8884d700047a2426580022a3a125c0010a4908f600089208473000426f423380023a12118c0011e3508b60008f1084470004165422180023aba10fc0010791087600086668437000433141e3800231c20efc0011945074e00087808393000463e41b580021dda0d8c0010ef506ae0008548831700043bc40038002000a0c0c0011aa905fe000866a82db000463d416b800231e20b4c001190d017e1b5843500be367c295833482cb12440e482a0829f053c0bf4159800219ca0a1c4ad0dce105c069414188e6059203fc07f069904fe12d8194820311cc1cc80c5136903ee22885a281cf07bc75387b281cb02fc2b98ea88193000446f404188a23572012c0e701ca0104012831b01f625f42b98b8316d60f340008acf049201045c38ea9128e032207dc00100822d8c5c080bf128e199c6288e4881cf0104012831b0ade2e041e6815881cb0094020831b01ca34945c340e596d6010400e8b63035e39f408181e514ae234c14c81a51a5d035622982591a95023600b836d0119026e22982591a01023e00081d2811b0d340b584770cc100960468041004a2d8c5c28b6b010e2ddc1b68dd5011a01040128b63170a2dac0438b771b4a105c12d8d0107f2090c3a3898318a222ea021c01706da369468a823108ce1754252834900de010c078809d043902360128b8516c60104510808d17062dac12d808716ee023c5bf898f0bf61b7c3d685e0810f00743408086811f0484020408d808200745b18a2116d602345bf898f0dbe31dc702824300da3bc44a3408d808200745b18025011a06bc70c86e10e56021c3c28b76811b01045b180251306090c70286ff18c6021c5bb836b119a174c2b44087803a14b43638dea80832d8c01289bd13822dbc0828041010e2b3c20f8b6b011e2ddc04d8b8304923c04588806916fe228457c8723088e1124357808d0d1e22a2034c1050312241c0e382c500d20944223827b123d026e0478b77004a107c00a810501362dfc3ce835715f20ca458884470e3a1c8c3b786af0e0e029c1298df101d1029e2dc80f30bee03e42fc80d71ca6156204dc5b9002a00940c48907038e18146f282c50d4215a4119835106061c946bc8b11088e098c2fb408f8002009400a8105063a0044022800312d901a6034852e811b000420e83571cd208f437f87050dfa318c390874d0eda351c37b83fb1c0e186425e4087970a00945b18b6f0082021c5bb801516d60234296408796d60c7400a8025020a00440228b8500db0004072403f802a071c775806d1bb600fc04d823880d31a7c293404196de2d8c0128a2100822dac0348b83083a029c5bf841b04a60964588808f010e2dda053c001004a10745108105014e2ddc43c83591af22c4473584470e3a1c8c3908c510e0e15242b580e70bd203541298df281cf00042df8b870c36092456740d58bee181c304811101e5029e012841d020a021c06a85bf014d021e012841d020a094c12c8b111d7a24e407c86af11522b3a034c02516d601045b78a2116c6039c5bf808716ee01a420d879904a62c44047c1b706c2009408282251af21c742238685005a03e4079408794422dbc0738b7f036e16e40128105063a31742b5808704a609640478b1081cf00042dc80250c0a01a40738b7706b235e422385f704a60ca438e87230e4231443838549047a09042b585e90475039e03485b901ab00944cf856b0b09023e23d8ebd1db212ac2fb40878002350a034c08d004901065b78a2116c600945c28b6b04b6021c5c1841d00822ddc0348001004a075c4a1408796c62884043808f16ee096c01281050b76029e5c3831d000224fc4908705152a19cc6ee8946810f023c5bb899f0ad6021a047c02508a20d646bc808d883e2b3a043c0010b8a096c01289bd138239a463c8779055e314470c81ad00d20b4c20f81b480d300042c1802480830d64148402596c600045b5802516fa010400a85c1063e01a40478b1080d300045b58b7d159e021c5c182490082005418f80c5002201143e8808d16fa009465b842d0862010406280d5130203dc28a8068810f2dac012808d16fa010400a85c101aa24942738435056e05a436180c519aa0dfc04384cd1622145412c87170b12175c2ed8adb0526090c01d823d0ffa1bfc4b380a6811b2d8c0008b6b011a2c44020801516fa00942e0831f011f35ec547408d811a2ddc5b7808f16fe0d5c020801516fa009418f80c5196e105c00880451b21023e020801516fa00942e080d5038e2d8c0478b1101f62e0c3028142811f17040628981031606041c28632808328845b18041011e2c440008b6b004a2df42e0816d1b0d023e510808f008102966418dbe811f00945be80d5018a32dc4c085c11b0e144c0734041959e2d8c0208b1116de2dac0468b7d011e029207dcb7d063e00942e0854d0ad603ec5b5404180822dba073c6291c5d01060008b7d004a32dc20b808d16ee0d642e0831f06521c846bd8548804b0104012801516d62e140468b7701aa2df45b1825b027e2c4422c871703322dfc0738b830b7a10d43618589020101065b18b85011a2ddc09f8b1108b22dac12e8b6f004a00540208b7f06ae36047558729035e) (q (ReplayFast.packedGroup 6 0x1de12e80ba80e30e0c0388bb5130a133c5c9407184da097403b807116ce1c1c49f4115883201dc4ac8b60820306fc40f40778ade01da068c25d03921eb42f2407f818e01fc01a40b5809629f2058c371004901de14b816a80e31f945b0405f853a0ba201ac0351532103c559872f053200d454c805f156217040808a91055e2a5a02fc0351532017c5488a97068a2acc14c872f02d1017e01a8a9904ba103c201403580e200d402f8b2700be01c401a80d100be01c401a840f00ee2c7202fc071081e0d3c02f8bdd1886013c2b8815901d9017e207841b04ba01c420780b100be02d42b88b051882013c1c540b584ba10aa058c071081e0d3c00e80b1188630ec5ee856d04ca2ed2058c40f02de2e5c20780b1016902ee0be8bb6816b097447b842a816302d40384099863a35ea038c11500e21c9c05d809901a21dd40a080b081a30d3c5a44099822a0d2c393821f08462c9c1fe8ce9009e07f42b882530756074c068869b0131087e08a807106961c9c05d8bdf16960ffc3ba80b18a9602c208ac34b0e4e0dcc14a8bde80e30b54393834b017607f41808071164e2f6410f8ce880e302ec39382d5060201c408a8b44860301c45a542d581761c9c1a588f707ee013c0fe830117be2f64186876905aa0cc45ee43699c22009215cc24b17b102ee05d840f06960fdc15c85c102022d2c02781fd0612249c09242b9881e0ae41a58c43009e07f45ee83098ae20c2205dc369081e0ae41a5831d120a02ea1b4c40f11ee0d2c15c83f701760c040fe8bdf009e0c343b48124860323dc12c830084672d1c1198ac485730d2c2078431085e0ae45ef8b2708e60d340a0857106a22f6c570866f03690ae61a5840f086210bc20583ff06d201dc2398ce9069a25241d580c505723b6429c84a109521e0c07887b902be15c421642b9818a11cc1a6835119d20c7472880150d7e004445e80450572078402c84c101a6105c33241e19de2078408143ff8b8a108c1ff4431978a108c5ff442f8696103c12f808f07fb0ff45ef440b86961c9c2058bd917ae0dd411c81af036e079440f8a26881723dc1b4434b863a0d2c20589051769100611282210e450d2e2078b99172e2edc1a58bb3053215c418881d318de1c1c7068b1d08e60d341a88400869705041a58b1c885b28ec1718a7e885705f4214cc4104662c1220dc37317bd102e207840b1761103e2e189ac88133844264839682df097c0b7840888172e5c08a8bb688130ff461e44078ae20082202c31314c9100e0be8ab288033acc56b43ff9696050462043fd8ae20c0210fc3ab043d0fbe2e0854c879718442b242d584be0b521b9c5710191045614c8114817302e401e405d83fa0a646974035806a0172186c29d05890b3612d8716806b11cc4a4803485570564111c6e10de6123a060c22301820ad2085c1a11646068a037c31d06da34543de801107de01bc719405d80ba03142398f1919d200d42f88edf0a3e042c078418586f23864060c243139902f61358d7f061d017e2de814f00be17c418640b58182053a058cce906e60314239831d0b5a22f415c82ab09ee162c16680b501a500d66748763018a11cc02e85f1017a00d4058818502210d3e2e08471063a15341a78f1907950c366e7830c879714742d083ca83c30a0c779825081db1c14379829903c208fc0f2871e807f03b418e8015007e0042183c0c510e5089e183822680470314011410d89f204321f9c50f11450fc65ed85b917b9095e2b782568217232c08541bd8aea06f2168c05105a10c36063830c80ff16f41f889b708c201fa1c5c24905950cc62e0833107150c364f484c113a902f6239805d0be202f406f851f061901c62398f1919d236340628070851716b414543f1818e130456a430d91f60c32060cd8d1b3e10d423580c10795054e254815287d70184066419584b20652067c72918c61adc06743e988ea32dc079841711610ee626483b91c4908ae4e7822a82472f545938bcf02462f621f3cb03079a2bfa1efc31d1ca1042600980b702110f5e028802487a3015c1b343c9882e10840668bfa878715bc68e8a34877f0f345ee407f88d601fa1dec9c517b10ee646484f9058508ae0b9822a876f3a6c5e443b39c922f621cac39503d10ec62238d5c82cf059c31643af99e224cc5a08977185d0e8e47781d282330d443a387a902310e7e1e68a388737013c18bc3170d890e661ed83f486cf0c6c1b3439782ce3c5a1cac5d3019905be027816e86d728f41e68a3e8047005c2e182a910ee008c216836a871711c47a089b1082214fc48b8e2887131bbc49e43878d462f6a1c2c28f05d10e0e18e8e3886ff3b7410d437d8ade2f220c2c2ff03090dee0af80f486f3096c16543779b8636146f5437583fe15bc056431986320fea1b8c56f06df0144010436b818a21c21b4c25b06010d9e00b8010856f12b415b416b84ba05aa1a5c25d02f90d1e2d6858c868b170c0804337883e089219ac2210e910cce7288b6c86130a64162407f86120dbc03f433188e22362197c31b18b90cb60ac88e48633324c0ef431782b21b8218ac0030e450ba60ff82e880030004632431380021fc2188c0010df10c3e00085f2860300044a742fb8002323a168c00105a10be6000843e85d3000464b42e38002239a16dc001132d0b66000866c85ab00043d042cb8002) (ReplayFast.packedGroup 6 0xd5c02fc41f0dcd01761ad827280b309746bb404392f2008201ac02f00ba2f54069805d172e00540178bd5006a009418e801100ae2a640fe805906da0ce4037808d082e12945ee8579164e017c021405980ba2e5c01a8025063a00540088057153207f4038816f015a0164135407180ba00d4012831d002a004402b8a99178a00bc5ea8e3900e1034e0828631178901c619a8bda80bf0aa4083805f0a6d01763188035004a00bc038805d0106030c030c08f165d017601a802500e200fc00a831d0022011402b80d300ba037c18e806101e22a2c20f89370356349439740f1863a08f411080210e9e1c8c4b6856b0d462c0466d8b0481bf096c18b8a8b1556184c557817d01be347455940df84b60c5c55686bd03fe1f946fd8cad034d018618e8ab103fa000c184874f0e46310c71c86a3187d017601a8025063a0054008805700e200fc5fb8a9b00c22ff46928bff0f820172030c31d04b610c436280611c721b7c3c587b117f631dc6f886d281a700d4012831d002a004402b8045032601c40178aa914ea07f41848c31057a31443628d25185d01c600a8035004a0c74069801100ae2a5c56b8b9900e208844b640d3805e020c5cc40d187922bb2038c02f1759017e17b80c3063a11e40bb834901ee144413382dd021a04ca02cc1e501a100d63188071006a0c741b78d2502dd00d602f807117ba2f140828113063a01445cb8015007e00445eb80d302de15bc5ec8d1d17b6107401a850b19e20d44223813e806b2a6402c803503fa040c12181af1e2606a465687a481a701c47438bc480ff0e3c0a6407180be044c017831d06de15ac03f80d30106046c2b880df0b8a005400880f1127602642a688f7169625dc4a5807081e30c740178083002a004401f805f083a15bc14b811301e204940a1850b19e20d442238e571cd5050e5588059006a07f40818243035e09c2092c1131b8a1bfc3828c510e9a33442238e1919e206bc081805881e330cc61d861315fd037e2b5831d01be026462e807681bf15c402f80f101be310c3be8dc481e3017c61f8dc50e0e25b458040998b7e026206fc56b1a25034e18e87c10ade2fe41e68d1d007e2ff45fd8bf704b624bc6e28a9b0dfe0844678407f86de15ac02f831d17320a5c2a6807f083a31142df803f176a2ebc2fd809d04922b5a04ecd67047d01fe2b5831d0a9a31142dd8bb280ef15c4620405f805e2f5403b8bad00be00fc614802f063a25e414b8d1d079a30b4617892f18fe2aa437f8cf1088e215a02fc02f00be2f5203bc02f185615bc0178c2b17aa2eb41c481b08017002c00a80b703e63bc462b8079074e3382038c0590a7a0782030c7070c3d017e00a827e806b3bc402c402f805e017c012402f805e01c423980350ab6054c1a6405f805e01c4062831d0226017c00e80d3013a004202fc03500e2031418e8ddd081e11cc678805f17be2f145ec8a650ada0e8a02fc03500e20314092847319e200bc2078061063a37743b1835100be00d4038847319e2103c5cc8bb700fe0a6c0a182d880bf23dc0d5807717fa23a453e402f806a01c4062812508e60c740178025006a01c4207847319e2005447b805101be03c45ef805f17b103c647b827e81bf09fc5cb407784b601dc0b4409d80e200d404e8ce881a701c40628473063a03c406f83631c62034a017c17300ae33e42ad8d45020e00bc13382e5013d01862078071018a11cc01a85bd0db210441f98e2f02e60182119cc051b7e28b2038c03500e211c42e0831d0a9a33c42708ce7004a15ac13f82b9172d087e3e08020832b1ed4010415582aa04da091c225175d02ee73d81d280ff2ec42b68bb680ef0a6c214407180e201dc5ee407180ee2c9c03880350e4e02ec1e08cf108d601fa05dc12300ee02ea091c077172d04560b78020817709b45ec4077806a01dc678846b00e20f04393807f91fe0d9203bc07701762d2203bc07100ee02ec683825b022a01fc1194115822a2d1205dc08f00ed02c61eb802080ef2ed458e872700ed01c601a83f7067a01c42ca80bb0162048a0b7c57117bd04fe19488570e3902c605d8bdd00e200d405d80b1172e2f7c2b883c104be07243d68182817701c405d813f02de00d41fb833d075e096c0be8b4a82df023c09f416b8ae2310a09fc0bb163a01dc5da40bb80e202c62e183de80e300d4038813f017602c45ec414f803a0aaa05dc071006a02ec09fc01d19cd02ee05d814f187604fc1488024829f01c405d801d029e04540b58b1715961c0c5ad416b8ade099208ac4b1004902ee0388115018e354c58e80bb0f6a00c208acbb1083200c2038c03500e204545958b19165205ac6738293195a1f7c00a8a1a82d72cac18e8b0f00a20ba414e8c95165904560388bd900e200d408a8ce702d615bc1368be505f61f7c00a8a2882d701c45cb411580e204540b584dd17b905ae1368bca822b01c45ca82f116bd01c601a8071022a2ccc5908b5716a604fc673816b16aa262400a8a1e82d72d5c12d840902fa2d6209fcb13052e341c0b4411580e22d2409f811482cf170c70884c91c4a15d40a0c7110c76059a08ac071163903460d7881e80e301c405dc08f176101c6038808f176a02ec70884470ade0342038c071032a04545df8b6517421f9438386a515b90456136811480e301c420480bb176a133c62140bb84da)))) (q (q (ReplayFast.packedGroup 6 0x91c33d425b8ad60cbc0b5422d96ba2e4c67c8abc80bf056402f40f38d8203ca0c1c04b00620536203802102b21b8438281d50f8223dc1358c4280bf2fbc0768c1c8063017c0a6803105862892018c29b029a017c5178a11142e012c018802112da1c1c1e18099146e0a9c51c4031805e00c4509414d829a299402f829b029a2f3c025802f000600843a78723121e2f5468e8386829b0a6c0a6818304b608b402283d7067e292c20f808f149e08ac19a8584845705cc18e850b078208aa116c31d0c2e05643708705045a00840ea830084b700bc53a4183809600c40ac86e10e0a060c01081d501321ce20c1c04b00061c8c3a7831d1a3a0f34351804b02b21ebc61f825b0736060c1e08aae8063012c01780310096056438286e1005e0c741e6802105730754617414d80be29cc14d805f029906b60ac87050dc20aec12d839b06f2386463f81ad048606bc14781ff033a2cf45bc8aa503e23bba0a6caf10572012c10d86a700061c8c3a78617083e3c341fc8a190a06023c432832913d60e3c1c8835f029a0aec1fa42b985720c4a0abc15708790a6e02f829b14e6292c32e802f0afa29d214dc05f05350d0e23a80ca8537078414d876706250a6e0258003005e0c4c4b6897883c32eec1894071804215ac1f7405f80e22844038829b00be23b44e2834280e30a6c02f807114ca0d640f083590b86000c1398723088e0ca404784171c4e293a0f0c3d7067e292c7088143088e078452740718536017c2068071138a243a206c359011e012c2e183f707e609cc39184470652384420b80250822103414b874312190a6e14d8a11171a23b21fec311084e397a14dc05f07fa197414d865d149606440638a7b0b7a05a21fec05f009623b42b5857102de023c1f78b4b02d60aec1cd825b043a0094215872e83c309640f040cb8b7a032c20a43eb863e2bac5738acd0bda16f47288ae480bf017c0828a7500be0414211800f000e012c0ac842f06431c14370895717aa0f346fa8c2e80bf017c1908a3083ab096c63f81d503590c8602f842306420fac1a18a1101a20fcc3a78dc30c8628e21f5c42d00bf108c1ac805f14ea2bec0258d91082e109c0668c2c80bf108c02f835907fa107c41c8d790652111c3918707090e0fcc0ec8a6512020faa1fec321149603441fe43eb87ae0cfc5278a7b02e60faa211c42312f2108c217c8ed14e9108e190842f0ae2108a217c05f085b23b4508405f86b2017c0388a4a8857318c6288563102d10a6028832c884729fc58282e90096106e20f8d908833012c53343ef863e0fba0bec139025e194c0be441383be078c14c84b2881f190c61743c9805e0c7c5518cf916750dd65ec890f06ea074c0d783c902062992205c04519951016027804b1481100e0f5819e87ff1b141878c35036e28e21c4c3891dcd0ff633f83f38096121a104c20902f6027a1f4c5770c96188c0f7858c87bf012c15540678aea019c65e83cb017a0e6c39c43cb95522ac455783cb0a59019e10783df0522255c35e856f03fa013c61c885d083a121c3a7872300ce33421efc0bd03a62ab41e48a4306e90f2e554841d1535065e10e8c51030903861d281f302063b2465f8197039502fe07080be879319e4656804b091d0ee60258a74876f08dc0e540e1874a03821d7c56f18650e8e55483cd010e2ac21cbc1ef10750e2e13f80bd15250e266528e4c86ff1c3c012437b995a2f021b9cb3b179e30742678c16814b0964052824086e30a6412b418b831607246498c63102502363b78c5118c6307461b808d14750b7637087051b45081661c8c19146e29ec10282dc82ab0c140aa430790ee0c1a065c5b901950a4e061829286df15d45a8433f809e2c22041c02f010501a62e28068834b03141f44117888e094c10d868303c61a640558117067e00ac01481a501f20dec049411784a6011c10d86830156045c17181a502be1b4401343638e9a204a1a7c9150dc20d2c1d583650bce07d470081e8869724241a885e705410d1620f8b04868715bc51a42a388b20a8c706433d8e461cb44b443358ade29e2198c31314c10c5e30281e8862b000c056c72d01590c3618a85ea86133c5c3c8828f03ca02ea180ca7d14f20f3453f42fb8b7239445ec42f7876e2f32138c27101990bc61108793075a15bc101859685d328ec1ac8bfe85bb0eb408b42cf9776008201bc037059d022e256808a85b315c406942d582de1012161c035144d0ade02382b68037006c45942b99226271460942b781560dfa157c2490f750a6e1eb8e60852b05bc730429382e604ba108c56f04210556261829f02a90a462b78bf8829715d42dd80cd0c6e052c29b40d1882e03343e380d0812b025416141cd839a216a138c4170bd500c60188c2a84db15c4189426b8ae60cba133c4ef0995097e05b8013007508462b88be883c32bdc68641a78796159a04ac5310a7211f404a411b818a046a0c9c39107e905f627984ca82ef04fc2fb4117808e045a0b6c36f018e00920b3c40902cd054e1ab815282d30d640a9c18b18c60d0c70a86e6828315d42e18daf08260e5c0a04143863e0ee209fc4471af104961ac805e823711d44c040f185f203c41394117815639b410e410d8d4a0092058cce7016103c622382b681bf0a640b640d39a16074a056c74f06ed02361ad81171a8d01c60258e8680df) (q (ReplayFast.packedGroup 6 0x23c0e38189120e021c75f81e50486022c04c8b5900d23132045cb8b011501b6003806d0096005404c8c3c80db012c003801500da0b3c1f98723013230dc1ab8345065102662b88412811b0cb469c80ba80db012c0038015120e00c4121806d130e0cb2045c08f017a1b6c6e4828f05322cfc5bd8eef154d010e0258042810f00540e389071d7e094414381e88063071c18b4007800e289c04580070062021c5158a110096007443d831f142e28dc124815906f20262043c08b000e00c45158a11009600740608087146228743c2808d142e00945198c89147212c43098c6c811b007418d8cf901cd021e025808d003a0c6c517808702b20266111839f14690236025801d06360af40ac8c51044606141b5408b800e284402584071475017e2b880ec80570d4405a400780be001c015894502b21b84045808d014a00844878a9901320a2c4188bd6814b00740b780bd15310236001874f005e00845ea890f15c202b45ed408b8116017e003802b0062017c052801d011a037c073c01d02b21b840c2802101321e141ff8ab081bf00740468c8902b21b840c2870500061d3c01780210e720ae461f8b03015b1f5467840a580be10640ac86e10e0a008404c81d517f9017e0a6801d011a017c0ac86e1004215c439788310f0a30da046c04b01d5017e06081590dc20614010857111ee05ac4bb8b4a800f023400e800700be25140ac8223077a001c4a2808d003a017c01580a5015a2b7c571831515d102b600e815900060c6c5e780ad17ba11541908020815b2fac0568be2814b251418d83cd003a05641118bd8811b001c045c0311789001e04580310056017c003808d003a0cfc0ac86e1044606140528b02811b022c19f80310056017c003801d0636185c00180c102b21d3c3708705044606140468d7100c60c040528ab11876306c05e8117138a36a419040a5803a0c6c1e68aad07aa02f2046c31b014a023410240a5956e0f3455d408b806200ac02f8007003a0c6c04583ed02b21b84111818507cd022e00e831b01160f5c0ac86e10e0a088c0c2810d187202361e68c3e8117007418d8cf90116012c02e8a7b149e38941248259082e2312045c01d0636056406086e104460614031cb45079a2d22003c08d080a05643828bfb15da1a94012857517f60924196828f000e2fd42e18e2509923844316863b0e21001e1248379043a1a5c10d86a702b21f2c2108007095a22a406c8223027604cc0af808b03fa018c187408b953e190c54e4007800e001410d86a70f961084045408d811a0292067c1590e0a0924352837916e2190c5b940a588322fec57681590e0a0432046c41902b2033c047822315da0564382808d014a190c599408d82b21c140618173011a056438286e1180e37d43218c0c819f2bb420c80cf17f6092415a8b2e819f001c20c81590e0a05cc5fd808d849235c41968253051e35140778eef093e023202fc05f128a017c08a408d860a044202fc02b00be012c32e8a7b1496037c53f405f82ae017c47b801d0636056406080bd044603b462780ce80bf055c01580310ae6087402f80210ae2023202fc1590dc206142b98d8700be2eec1a7816a80bf16b42b98d8702b21b840c280c1003a0c6c07680bd189e08b402f834b07560bd42f380e7038a07a20abc02b0062055c0258a71149229b42b880de82af00c410f40a5966e2cd41538ac280733a64150803903d100ae0158383014903ae20583d714961e140618a77149e06dc12c80ea814b00c401580a5128a00c40158115014b053400e831d02ae091419f83d714fe1e1467c829914ee02945274157803a012c03681590182096c0768223189e02f4116897d1879053620c821e81e712d409940f194b2294467c8a44819f2d6455c8cf91721017600e831b00960cfc1eb8a73149629d467c8a4f04b2114c067836305b900b61478eee805700ac016805d019a10dc21c887b003a03cc53280cd086e10e443d86370aea16ec00e831b00962454111814d062a03c465e8be6829b1bd45f040f3819a18dc531804b02b2088c5e880f18c9216ba02ec02b14ca00b400e831b005601742de874b018e0f5c0ac8e510de6007421a8ccf06a21d2c06385bd06361714111833307d62fa45e880b5853a03c202ec02d003a00ac0258159044601741088e6117a1017602580030e9e1cb400e8573065e2f3c02e837717a901761368bec805b00ac0168617006229840258bc300ba0c7c05a837d066102d62ca82f680bb000c3a780cd082e2f1c6e183fb179612b43218f17070a2f22016c02b00622f3401580310ae20cc2015c031016a23c420c802b02b21b840c1886f1c923864535864314dd00ae2ba804b000605643a78183029a023c036822300560fbc0ab402b80960564370821b0d06301459b823317e206dc1a0805d06b639fc418825300560eac223802d03ea03cc54f4157819a105c0ab8bfd0c860a446008de10611060e0ac80cd0aea053403682231bca060c0ab83ef138a30220c1c79106de07bc2d68647181105362dd85750bd102d60188183016903ce05480f901e502d60fd801d029a29fc14c8257063629cc1eb833f14f233e42b9832f149e02d422c88ac848b056432e87050de6030400e831b09aa02f40768a5b148e33e452a41fb94e229244cc899b0ae20a6420c82c5065a02ec0fb81fb048a) (ReplayFast.packedGroup 6 0x47c0358035088201a42b585910b1a0e842db80d103fa06a436f8c77047e0a5c0e8802512c6216438784e281a3008c00c872f1546190c1e54069817a2a6c5458aaf1346269c55184d900d22aa2035c0b103e63bc47078103035e0a0c12882c70166006412180c11a36009414b823f0dfe314403585710e4e2f0455940c18eb6022c02a802481670c3c54c40b19de2040c141825105920b0416381af1c1e090c0f9801900a602640408de7071a02c4059811f0182022c012829316822d1c08288af1d5903065978293016b022c01240b38116346c01240b195c22f6c5e2842707fa0cac4ad871d0b1a31442d683b280d70c7c00c826504fe02f4012870f152101a6034806a815b03146ee40a5804600de00c810303e6019c07283a51b6e15d462b80368107020c3db409980a6233a005c00b1e1500c61858e0f0215008e003802d006a29940118043005a2f6c0118bc50132001c01a8bcf15c200540528bd700620dd2052c42711422be4391844704620da2011c099005a001c01a8bcf17b62b844a28015063606645eb802317aa0dd422a83be804700d45e78bdb00462c9c48a814f0f5e2f642758bdd0bf6370204cc02d05a9023e00c8402810f074c477802480e33ca4088848d067501be1a8827880d3107c034406d82ea025a035ce87122232643738cfd00a2113c22484db073101a62b883fd0622244464c86e70d4e1db42278449095e0f6c50c85cd1ea1019e00c80e5017e0382031c2df00970c0c0f581008087012c021802d000e2f3c0318bd5121e2f140688031090e2f5c3918eb480c700b44768bce80bb251414a4043805a05bc5e789451cc100b6003803500ba023c2b780690c2e00b418d8007002a007c0218063004a0a5c033808b0576077c0f18243060231dc34886ef0f6609040f2825503b607dc1f382f9027a01ac0bf806507ba02cc33e85070daa05c2031c007005a010c02e808f00d201b403781970ade0c6c011806280df023c016856f0636001c00a819700c633e4037830f035e207c4c18ebf1a6a041c12882a903da0a7c0a5406f86360e8c556406d82260c6c489897f079a0f44038406980d200b4036857107ae1d9c012808b032e092412d8c4080db01a41eb8e6100d20f5c1674069805a001c02e808f008615c418d8007002a2d2c67c81971566096c18781af103e260c75f8d35020e094202ec007005a0084021c01500860172016c007006a00b2033c30f1ca6022a016c06700d20a440338a6700d200b4033804b03be056463b86e103aa190c5fe406980d2019c20c8e6080d32fbc033c02d000e01a4033806d00de023c2b580150132170c1f78043090e077c0ac8c770dc20754541808714a50266047809903ae094c53b83b907da0f5c19f8a4f06ae107c04dc13f1a89026653b8a7514960d5c20d406f80da019c016806f0669022e14b842880db019c034802d000e022c04c806d1cc1026600a80430041022e00380150312241c0f282430db601bc045831f008602f40478159044603c2045c907048600540e38ebf1cc229e41dc83ed07ae0cfc12b841f051e026c7778a4e80df00c4003406780d200b4003806711da15ac037831f05e5021e062833c80df23b41f98723010e255c03783ae810f012c0ef8c77002a05643708df50c860fcc391840f186a01be1ab80d10651019e034804b03be31dc003801502b21b846fa83f30e9e0f7c0168907048608fc147829711da15ac03389c507de059c5c74067800e00540e38ebf011e00b4018806f12ae084c57f8f0d125a019a037c0251dde341a034ca73005a001c034831f0b8635ec037407f9bee0cb2038cc1b07362a8a037c015017a023c03783c9071501be00a80b080d3001c0168069002a012c04783df03be000c649872300de30845798c1f13de27c40d6835d083e3c3443283f90a06136c03f406f8096056437081df18ee00840ea8643183501a6003801507be305c018c907038e0e54043402d806200b4003801500d201c40ef815900de31dc3708223047631fc54384eb151101c60278051148e339c52d406f949a023c0ef82cb06f229543558253034a2a22034c007002a0264021c3d719ce0cfa018c02d000e00c402580150086077c0ac8c770dc237d40388c108087012c00a80988063001c00a804b011e0fdc0f083f307be02640ef81e302b21c8c3c58c770d221b846fa803100860d5c19387ab12120ca41c783910912142422e87590e821e5c1da830f035e06cc40f85a903ca1554795865f0ead010e62384eb189500c60038015009602641ef8c43006230f2016c007002a00b40218a7108320262021c02d000e29cc0218a7f0ae201a4036c3b9149601bc53b4069800e241c12182d88087005404c848702b22a04526874f0e46088c20f8dc3150e2a240188eb5150900b6021804b000e005403484870436056404c874f0f4a1a9c370870518062bbc6fa8c11005a303c1248421125236a42e886a5065a036422782e11a3100b600a809902b2088c605808f16721f0405e8c4f15422dd40368243049e00b4196406d802a068c762865103dd00c6018808680d3012c2038bf28087001c00a83df000e0054025804300da01a40f083f302b202643a787230e0a022c1ab88eb0b920ca2045c04b0f9231245058a0d161636441fd83f906560d543528353089e064a034c007002a))) (q (ReplayFast.packedGroup 6 0x13fc7668ecb0b1616440668e250f8607944b780150c8616b4037800301361c8c09140158f6a01bc35e833501560052054c0c302060c1404b856b026218ac2f481a107c21c32053c3cf1daa35ca04ac103060a0c2c17f80c300de007c2b5820b041a08ac0b98143014e230413083e1001217a404a8eee814f040c0a18173060a030c037801f0ad60a1477781a1001217a41e680958c56025204dc09b172901be0038c8d188a288c05180a700dd018620b841d00c1029e3218c4480df2eb45da806f08a20272037cbb5175a15ac0378d511a3a03345cc8ba3082e09e41a88357175e071c248406f976a2eb45d9806f175e029c5cc8631172e2e8c0548f3115ad02a65da8bad0e8a1db41578ad6814f2ecc2c0809d806a2e8a037c0a717662ed45d68035013a2e8c5cc8cd1083a04143a387a900de0a840b285f90f9a0a32053cbb3176a2eb458e80a7006a02745d18b9911e6046442040a7975a2c745d98bb5175e17ec01a8b9704d22e8c241825d0b0225c45cc82b10c19028e4e28c44813b366c1c082a10946059204dcb9f17422b4c5ce85fb0492027203ec30b04520422035c0c702a62eba030c0cd1765014e1b082b6805b27646984023803202940f58abf0095005647e81e2800f001c5708023002a006401b810315da06bc18780831515008e0038ae115e2014c0168019006e3bc408181f31d922bb412181af038e285c1ac802315f6041464080d5116a0c3c0458253158a2c0c54584690049008e0038af115c200b401b8aed00a6040c0e38a1706b206bc0f9801900460fdc18f85bd1ca22bfc2b781ff1c920b4467686e1004a242c054872b0e42338c6ae838d088e384c1924053800e2b8401180151de203041218b050ece034a00ac007005a2b82003c053002a001c08181af061e3bc4121811f00c21ee405a4061802a001c01b801900c2020c5484053800e040c0d78015006e006401780690f6e02ca015c24d038a0672003c015006a001a00ac023002a006401b8ef1020607cc1218053179e2fbc03580df038e28bc1668c1b0b7218140158c13020a107c045802500aa0a9459d826302ea19442458647014605f2015c02309d61c9c015837280d72f3c77882430046030460e8bbb01a5014e00a8103035e3bc412181f3006e006405382cd00d6014c0e3807d015a2ff46178a39061e022c38b841f06b22ac40128253013502b603e801500a6008c06f806b014e3bc412185b90c0a098c328848b0c8e028c17780b500aa030c0be407d802a00640f980a7059a01f408f8b4880fb00540818053038e008c03580a703e600dc00c85b90c0a047c38b8b41165e2874129841f06b205da029c015003207cc05382cd1de2090c01180c100a605ac0698c4280a7005400c80a703e6008c060871704a6032c08181af1de20934127803700fa012c32888f7017a014c62b80b702f61b5c1d384fd015a028203ec015014e032c01180c1020606bc778824d048607cc01b8019039608a411a82370116009402a807d01b223dc6b980bd81ce0dc405e40d98ae616943278d73078d032e01180cb0183030406c40cb9de2090c08f8b4b1a1e034a035c015003207cc05382cd020606bc011831f0b7a39440658c3b061e0aac55883d700d6102407040cb863e008c2de80cb1ca21c9c01580e1863e008c2de80cb1ca2005408181c7014e06bc01b801901c20a6408f8257168903861748a3b187a2d2c0b18e488197005400c81f3014e0b3408181af006e032c5fe8c35061e2ac4035800b1692109451c40cb814e00540f98019004613ac06c80cb08ea046c062871704a603dc28982ef0cb1032e00a802301b2029c08181af006e032c00580e7023e08f454840cb8046005406c80a7006e03ac00a8037014e040c0d78019061e0dc407040a7802a040c01b8bc5014e032c5ea8451083e35e457c83591b9a2f5a065c037178a040c0d78023063e16f40658bd7038e39445138bd90dc6392459386e100d61cac76b88168197008c2de83f706ae3aac593892700d60cf41bd8a98814f005401b8bc50206008c2e28bdd07e2032c5ea841f014e037c30281c7144e0d643858b2704c605da053c015020606bc01b8bc501962f5420f806917ba00640118bd706ae1e7457c80e906522c9c22382530e3a1c8c3b786af014d032e01185c507e22f7400a8037178a040c0d7801907ee13ac5ec8e4904961b8465687690e560cf45eb81c70e4e289c1d880ca817b005400c80bc81d730cc5fc8a35084a2d1205ec0bd1559039e5ff8c37187a0e2455940e1802a2ffc61b8a3b156610940358b4a81bf00646f281eb011e068c0e088b6816315dc05840c19de20304127824d0c96012a06cc5750c6e3bc408181f301b2163412683b681b315d431b810303e627442c681bf0b6d03460f58101041903062bb86371de2040c0f9858d049a16c40e540b18c6e07cc1a340ad857e351202ec06b0211002e18f801919ce002a021c29f00d900560168bcf005a0052015c0c5068500560158bd914ca001c00a83de805700ac532805d138a010a015c02b005a2f3a015c01d0636008c0168a65128a00ac18a814f05f62f72015cbd50e9610d443d8769199e00ac5ef40a58386378a035c31f015901a65e2810517a9008e011801900b60294778810303e6090c70781af0506094416382c90162267405980c1038e) (q (ReplayFast.packedGroup 6 0x63416b82170cbe06e43728677056602ea000c0310022061c003831f00222a5c18e8031000209d42418023163a003c18d800d002620fc0b080271112024404488610fd20164172886901ba202c087803310fa06840cf892300e601d4446812f11060c8c5b040278062004418e8013138614741e38ee30171004601182ed016e008c0088085063a00c418f8007000209d4241805b003e31d443080570b2a00f2000c0230062003400080b7004e027c0bc802c804f0bb4011c007063e0c6c01181eb00960104013899d088225bc42f81cd10e900c6003831f06360034009801f01b600e40188023011e07ac0258041004e071c0d182ad133a0b1c307844112de01e442f887510b6224c01982d3042a0a044034031800e00e40188a97009e0012018c00f016e05ec00880f70062127c0774039801a000405b80390412009e00981eb0096009c0d140398002015401e82ed01a10006003831d152e0124000831f001a004c32881eb009601040d182c70072144c13380808083004c0f58ebb009500e60008007063e003c00680130ca2008c0f5804b03460b1c01c40018c86000c0038a97063a084c1078041008a217402880011956066a02cc99d00c500e609b803880af0c7c18e848304ea1fa44348219015e0b5c103869c807312e401c403d863a084c05b87c5001a004c04f851f078a14fc1f183e500f635cc01e4055801a004c05b8c7501420bac10682271a7e01f2024c213041e0114024885c80a3080c5d3404981c62ec2022cba3075a2ec2020c31b173100e618f831b12de11044474031863e003c18e800d014203dc28b847c805b003405b815b013d009e16380988023003417282e7013d00260648a96800b0084001c005000e2e5c0018007163a31140378009175a00445d18c89176a016456b40118006001c58e84530022105c0308b9908760ce2008c003000e1e7c58e4009800e028c6464005800e000c037801f172e2c7464687b5009e07640338ef100322a5c5cc8243010608fc02086ff06b20a8c6318795176a13ac5d64003802200140138003004a0144004802d006201040178d1d0072001c021c127176500e60038bac806301bc1ac80390086105c20f8031019a25e2021c06f06b200e41398417084e111c20885bd0b8601da020c007174500e6186806e801300240038b988063199420f845e804f001406285950012000c0128069004e1f045768cd700a22fec0678b98804f002406280690006009406d810512f224340138cd7049230b2016c00715ad009e0458bd480130024008c0071889002618d8445000a38e41e68007000601bc00f8025003a2eb40338bb517662e5c52f8049062a2e8c0908baf15ae1a946b282ae800b001c64640038006004400380c300de007c6228005001207cc0338ef1020600643dc81c1053e009c0a8839702ea04e412884ad099203343c88bad082e0e34058806f05222e8c1ac81dc804f0a4c3ad4009800a001c62280030022002401381ed03e20a7c0164027800e311400880050012067c0e0829f035e068c00180c300de15ac56b802d05fa18f41638041068e0a4c0978307041a2a5c0af8bad004e03f4032402d818601b41cb4009800e001462280030022030c004801d005a349401c8031053e01040368302808315ac0aa863d0b1a16442d983a8806316d40e081a6805b006406181ed03e2010c0f740058006030c0498007000a2a5c6228727175a000c037802d175e2e645da80610ade08945d8871d18c601045d187b9045500b60038c450ade190c5d84005800e31143938bad002201bc0028baf17320184200400580de001c622801f0ad600746a880308007001c622861700aa011400680110186044c56b802d0006086c3a786a7000a349401c8057175a25bc18c83f91432140c038833505221ce44a0844b13960e441c783f480e316b41f48e5080af13244e2814080733114692806f0ad6344c0668e9b082e2e8c0b382910e7203ec5d64005800e2e5c0378c45008a001400880c3003e042c12182cb065a094c1478031019a3c5c793812d01dd00c6085803104a2072c75f402d800a0044037801f005a1e14085824300e100b60038ad7188a0014008806f003e2e5c01682430492068408581a3045e1dfc14f814b176500b60038b9700de3114022800d000a007c165825300ae0f340388307007200b43264071800e2e5c0378055008a0cb414782cb04a6311400280110186007c085807101de04b40ba8f1703de00c40e58e7c80af001c6228045000a2e8c02b8739062a1c9c5d64057800e31140068d2480a706f41ce814a804f01bc19a86bd0156009c34283d8802300440618055000a0f8400a80ef025204ac096815f0c9a015c137830b05fe001c1058a97188a01945d68475138a03ca00ac28505120682008c007018600440d7828304fa07141448015152e3bc4003806f14be2ebc04980531731024e18d8d16802b030c4604011800e31140378007020609bc18580c3003e0254053801502be2a5c0328bad063e00bc7088e25088e105c008801d1746168c5cc406580de1ed44e589c714be2b5c055856f1762000c10e821b05c61c8c34b868d0756024c1b281cf03f208045d7818100ca0f4c0a481470e321cec19b8392802b01bc00f830b0206025405380070f6a0c14061856b012e0a3c054813b02ba) (ReplayFast.packedGroup 5 0xe00440018009175a00bc5d180010b822ed42de8bb30b8600140728103175e2e640d7835705b500065cb8001173200dc0084001800600245d6802f17460004012800500d500060078bb3001a297c0008b9900122eb400a800b152e01340094015801200c45d6400d801e2ecc00681130006021a007c00303a61c1c3528ad680130014004400d802e2e62004c009173200345d78ad700062e5c0d5874d036a1db40e9870704920abc0a28d71084236a40c785d1047e2ed412984470bf2187432d8bb6801b005c5d94009804e000c0108ba3005a041400f4005802202fc5cc800300362ecc0028bad020a00340078008801b006c5d98105172e0064511800d17461edc00e40058046004400c8b97000a2e645db802f17460a6401681c7002a01fa011c011138a2ec40178ba3000a00645cc8de5005606240e381e500ba00ca00dc01b00522eb200dc3f700362e8c5d68023002100a60178ba3005232ac0084023817e32ac0068b98803704845cc803f020a008c00d8042806708e454b401b802e2e640068ba315ae000c00b857d1731005e00880018002019a002c435003500060008003006600145d181ab0b320d9a002c00314be005c019874b175a0db468a8da509ea105c21b84d3088e0d241dd8004806700e404e4001802e00cc5d68b97006a00045d140398006005c0198bad172e09fc0c58442806736f41d280108027000c00940018006000400c81b10dde072463b818b09aa0dfc58e401f803e003c3da4031805e2e8c016c02d001a2eb2016c003144600a45d985bd02da05a2006c00d144500ae00185bb0b8a288c0b480c7004a08c43918271176500a60018a2303222b5a013c003023a1612011c7b5009e006401140158f6a0f5c0278a97001e339c00a40238f6e2a5a002ca97008e001200eca97009e2b5c001801d173208843a7841f07f2008c05d823905322ec45db86431a3a2ed42288ba2804708843a7801d17323c3420f83f90a06111c3918337175e086c34189cb138e0794011801914be02ac0f38027056e0c94014827703760e441c780ff0dd1009e1a88359069a2e8a011c0030056077c3558159189e068c0cf80250486093c0e089550596035c1818b1d04a603e40ba80f4803b000c0ac801d00be02345db828f1b562ec41788ba30f0a014a00fc04f152d00560828bac802700bc7308ba28023000c0ca400f80023c2a006c003024a2b5a000c0030026007c18d831f000e000417f826f0386005476380a51d8a097c01d81e500e611044b7827b050e04d454b882510be219c4268893009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24018 : (runProg 6 (evenMask 217) (s24018,get4 s24018 0) p24018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h74 h82 h83 h85 h89 h101 h114 h115 h118 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s24018 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4087,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u21 Z1162 21),(R (R Z6622 u37 37) u101 101),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2112,Z7750,Z2112,Z2112⟩,Z3067⟩,⟨⟨Z298,Z4584,Z298,Z298⟩,⟨(R u96 Z1446 96),Z7021,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2238,Z3339⟩,⟨⟨Z588,Z5127,Z588,Z588⟩,⟨(R u96 Z1645 96),(R (R (R Z7269 u37 37) u74 74) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2401,Z3557⟩,⟨⟨Z772,Z5800,Z772,Z772⟩,⟨Z1860,(R (R Z7464 u37 37) u101 101),Z1860,Z1860⟩,(R u118 Z2770 118),Z3774⟩⟩,⟨⟨⟨Z158,Z4159,Z158,Z158⟩,⟨(R u32 Z1218 32),(R (R Z6785 u37 37) u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2146,Z7783,Z2146,Z2146⟩,(R (R Z3131 u57 57) u63 63)⟩,⟨⟨(R Z348 u67 67),Z4746,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1508,Z7136,Z1508,Z1508⟩,(R u112 Z2279 112),Z3395⟩,⟨⟨Z638,Z5173,Z638,Z638⟩,⟨Z1712,(R Z7328 u83 83),Z1712,Z1712⟩,(R u127 (R u112 Z2437 112) 127),Z3639⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u114 114),Z6090,(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,⟨(R u118 Z1966 118),(R Z7595 u83 83),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u127 Z2827 127),Z3847⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4236,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6891,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2186 u74 74),(R (R Z7816 u37 37) u101 101),(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R Z3207 u128 128)⟩,⟨⟨Z405,Z4926,Z405,Z405⟩,⟨(R u96 Z1546 96),(R (R Z7177 u74 74) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2328,Z3436⟩,⟨⟨Z678,Z5259,Z678,Z678⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7370 u37 37) u101 101),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u112 Z2483 112),Z3684⟩,⟨⟨(R u82 Z1028 82),(R (R Z6319 u37 37) u101 101),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z2022,(R Z7632 u83 83),Z2022,Z2022⟩,(R u113 Z2933 113),Z3874⟩⟩,⟨⟨⟨Z263,Z4400,Z263,Z263⟩,⟨Z1396,(R Z6982 u89 89),Z1396,Z1396⟩,Z2217,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z522,Z5067,Z522,Z522⟩,⟨(R u96 Z1601 96),(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2359 48),Z3505⟩,⟨⟨Z735,Z5368,Z735,Z735⟩,⟨Z1834,(R Z7413 u83 83),Z1834,Z1834⟩,Z2674,Z3737⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R (R Z6538 u37 37) u101 101),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u48 Z2050 48),(R Z7714 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R (R Z3021 u51 51) u57 57) u63 63),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4099,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1194,Z6642,Z1194,Z1194⟩,⟨Z2122,Z7764,Z2122,Z2122⟩,Z3087⟩,⟨⟨Z309,Z4628,Z309,Z309⟩,⟨(R u96 Z1456 96),Z7036,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2243 48),Z3357⟩,⟨⟨(R Z612 u74 74),Z5139,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1650 96),(R Z7280 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2406 48),Z3564⟩,⟨⟨Z777,Z5943,Z777,Z777⟩,⟨Z1869,Z7471,Z1869,Z1869⟩,(R u118 Z2780 118),Z3799⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4168,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),(R Z6837 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2157,(R (R Z7797 u37 37) u101 101),Z2157,Z2157⟩,(R u127 Z3145 127)⟩,⟨⟨Z353,Z4763,Z353,Z353⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7145 u37 37) u101 101),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u112 Z2286 112),Z3413⟩,⟨⟨Z646,Z5184,Z646,Z646⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z7347 u89 89),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R u48 Z2462 48),Z3647⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6142,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1972 u101 101),(R Z7603 u83 83),(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R Z2864 u54 54),Z3852⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4279,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1317,(R Z6907 u74 74),Z1317,Z1317⟩,⟨Z2191,Z7841,Z2191,Z2191⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4961,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1558 96),(R Z7185 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2340,Z3447⟩,⟨⟨Z689,Z5263,Z689,Z689⟩,⟨(R Z1812 u115 115),(R (R Z7375 u37 37) u101 101),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3701⟩,⟨⟨Z1035,(R (R (R Z6418 u37 37) u83 83) u101 101),Z1035,Z1035⟩,⟨(R Z2026 u101 101),(R Z7693 u89 89),(R Z2026 u101 101),(R Z2026 u101 101)⟩,Z2959,Z3878⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4492,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1410 u83 83) u89 89),Z6995,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,Z2225,Z3320⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5071,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R (R Z7246 u74 74) u89 89),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,(R u48 Z2363 48),Z3515⟩,⟨⟨Z739,Z5601,Z739,Z739⟩,⟨Z1846,(R Z7435 u89 89),Z1846,Z1846⟩,(R (R Z2678 u114 114) u115 115),Z3758⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R (R Z6570 u37 37) u101 101),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u112 Z2065 112),(R Z7729 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3029,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z4115,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R Z1198 u85 85),(R (R Z6723 u37 37) u101 101),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2133,Z7768,Z2133,Z2133⟩,(R Z3101 u128 128)⟩,⟨⟨Z320,Z4663,Z320,Z320⟩,⟨Z1476,(R (R Z7060 u37 37) u101 101),Z1476,Z1476⟩,(R u48 Z2255 48),Z3375⟩,⟨⟨(R Z617 u74 74),Z5144,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z7299 u37 37) u101 101),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u112 Z2429 112),Z3616⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6002,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1942,Z7485,Z1942,Z1942⟩,(R u118 (R Z2785 u114 114) 118),Z3823⟩⟩,⟨⟨⟨Z180,Z4184,Z180,Z180⟩,⟨(R u96 Z1241 96),(R (R Z6856 u37 37) u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2167,(R (R Z7802 u37 37) u101 101),Z2167,Z2167⟩,(R Z3179 u54 54)⟩,⟨⟨Z377,Z4779,Z377,Z377⟩,⟨(R u32 Z1521 32),(R (R Z7150 u37 37) u101 101),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2302,Z3422⟩,⟨⟨Z666,Z5211,Z666,Z666⟩,⟨Z1753,Z7355,Z1753,Z1753⟩,(R u112 Z2472 112),Z3658⟩,⟨⟨Z995,(R (R (R Z6202 u37 37) u74 74) u101 101),Z995,Z995⟩,⟨(R Z1998 u37 37),(R (R (R Z7608 u37 37) u83 83) u101 101),(R Z1998 u37 37),(R Z1998 u37 37)⟩,(R u118 Z2870 118),Z3857⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4295,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6928,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2203,(R u127 Z3255 127)⟩,⟨⟨Z478,Z5030,Z478,Z478⟩,⟨Z1572,(R Z7195 u74 74),Z1572,Z1572⟩,(R Z2345 u101 101),Z3456⟩,⟨⟨Z705,Z5272,Z705,Z705⟩,⟨Z1818,Z7382,Z1818,Z1818⟩,Z2645,Z3707⟩,⟨⟨(R u21 Z1051 21),(R Z6438 u83 83),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2030,(R Z7701 u89 89),Z2030,Z2030⟩,(R (R Z2971 u50 50) u57 57),Z3976⟩⟩,⟨⟨⟨Z286,Z4520,Z286,Z286⟩,⟨(R u32 Z1418 32),Z7000,(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2229,Z3324⟩,⟨⟨(R Z560 u67 67),Z5095,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1631 32),(R (R (R Z7257 u37 37) u74 74) u101 101),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u112 Z2377 112),Z3522⟩,⟨⟨Z749,Z5695,Z749,Z749⟩,⟨Z1851,Z7449,Z1851,Z1851⟩,(R u49 (R u21 Z2699 21) 49),Z3762⟩,⟨⟨(R u118 (R u82 Z1139 82) 118),Z6587,(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,⟨(R u112 Z2073 112),Z7739,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u127 Z3037 127),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4135,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u32 Z1209 32),(R Z6766 u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2138,(R (R Z7773 u37 37) u101 101),Z2138,Z2138⟩,Z3113⟩,⟨⟨(R Z326 u3 3),Z4688,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u21 Z1484 21),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2269 112),Z3385⟩,⟨⟨Z628,Z5158,Z628,Z628⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7321 u83 83) u89 89),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 (R u112 Z2433 112) 127),Z3620⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6061,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R (R Z7589 u37 37) u83 83) u101 101),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,(R u127 Z2815 127),Z3830⟩⟩,⟨⟨⟨Z187,Z4212,Z187,Z187⟩,⟨(R u96 Z1247 96),(R (R Z6861 u37 37) u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2179,(R (R Z7812 u37 37) u101 101),Z2179,Z2179⟩,Z3190⟩,⟨⟨Z392,Z4909,Z392,Z392⟩,⟨(R u32 Z1532 32),Z7169,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2314,Z3428⟩,⟨⟨Z670,Z5230,Z670,Z670⟩,⟨(R Z1762 u114 114),Z7361,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u112 Z2477 112),Z3677⟩,⟨⟨(R Z1010 u18 18),(R (R Z6262 u37 37) u101 101),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z2009,(R Z7615 u83 83),Z2009,Z2009⟩,(R u113 Z2921 113),Z3866⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4316,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1374,Z6942,Z1374,Z1374⟩,Z2209,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5062,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1578 32),(R (R Z7220 u74 74) u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2349 48),Z3467⟩,⟨⟨(R Z719 u74 74),Z5298,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1822,Z7394,Z1822,Z1822⟩,(R (R Z2652 u50 50) u51 51),Z3721⟩,⟨⟨(R u21 Z1062 21),(R Z6510 u89 89),(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u48 Z2039 48),(R (R (R Z7708 u37 37) u89 89) u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2996 u114 114),Z3987⟩⟩,⟨⟨⟨Z294,Z4536,Z294,Z294⟩,⟨(R u32 Z1432 32),(R (R Z7012 u37 37) u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2233,Z3328⟩,⟨⟨Z565,Z5107,Z565,Z565⟩,⟨(R u32 Z1640 32),(R Z7264 u74 74),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2387 112),Z3533⟩,⟨⟨Z764,Z5733,Z764,Z764⟩,⟨Z1856,Z7457,Z1856,Z1856⟩,(R u118 Z2763 118),Z3767⟩,⟨⟨(R u21 Z1151 21),(R (R Z6603 u37 37) u101 101),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7744 u37 37) u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3052,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4091,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 Z1164 21),(R (R Z6626 u37 37) u101 101),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2113,Z7753,Z2113,Z2113⟩,Z3078⟩,⟨⟨Z299,Z4600,Z299,Z299⟩,⟨(R u96 Z1450 96),Z7025,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2239,Z3351⟩,⟨⟨Z590,Z5132,Z590,Z590⟩,⟨(R u96 Z1646 96),(R (R (R Z7270 u37 37) u74 74) u101 101),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2402 48),Z3559⟩,⟨⟨Z773,Z5875,Z773,Z773⟩,⟨Z1863,(R (R Z7465 u37 37) u101 101),Z1863,Z1863⟩,(R u118 Z2774 118),Z3793⟩⟩,⟨⟨⟨Z159,Z4163,Z159,Z159⟩,⟨(R u32 Z1219 32),(R (R (R Z6810 u37 37) u83 83) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2150,Z7793,Z2150,Z2150⟩,(R u127 Z3132 127)⟩,⟨⟨(R Z349 u67 67),Z4751,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7137 u37 37) u101 101),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2280 112),Z3397⟩,⟨⟨(R Z639 u9 9),Z5176,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1723,(R Z7329 u83 83),Z1723,Z1723⟩,(R u48 Z2456 48),Z3641⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R Z6137 u37 37) u101 101),(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,⟨(R u118 Z1967 118),(R (R (R Z7597 u37 37) u83 83) u101 101),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u127 Z2833 127),Z3848⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4243,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1307,(R (R Z6893 u37 37) u101 101),Z1307,Z1307⟩,⟨(R Z2187 u74 74),(R (R Z7817 u37 37) u101 101),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z443 65),Z4931,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1548 96),(R Z7178 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2331,Z3437⟩,⟨⟨Z679,Z5260,Z679,Z679⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7371 u37 37) u101 101),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u112 Z2485 112),Z3686⟩,⟨⟨(R u82 Z1029 82),Z6322,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2023,(R Z7688 u89 89),Z2023,Z2023⟩,(R u113 Z2936 113),Z3875⟩⟩,⟨⟨⟨Z267,Z4411,Z267,Z267⟩,⟨Z1405,(R Z6983 u89 89),Z1405,Z1405⟩,Z2218,Z3317⟩,⟨⟨Z531,Z5068,Z531,Z531⟩,⟨(R u127 (R u96 Z1602 96) 127),(R (R Z7241 u74 74) u89 89),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,(R u48 Z2360 48),Z3506⟩,⟨⟨Z736,Z5424,Z736,Z736⟩,⟨Z1843,(R (R (R Z7415 u37 37) u83 83) u101 101),Z1843,Z1843⟩,(R (R Z2675 u114 114) u115 115),Z3739⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R (R Z6539 u37 37) u101 101),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u112 Z2058 112),(R Z7715 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3023 u51 51) u57 57),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4100,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z6669,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2128,Z7765,Z2128,Z2128⟩,Z3092⟩,⟨⟨Z310,Z4639,Z310,Z310⟩,⟨(R u96 Z1457 96),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2247 48),Z3359⟩,⟨⟨(R Z613 u74 74),Z5140,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1652 96),(R Z7282 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2408 48),Z3613⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5954,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1870,Z7472,Z1870,Z1870⟩,(R u118 (R Z2781 u114 114) 118),Z3800⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4172,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),(R (R Z6840 u37 37) u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2158,(R (R Z7799 u37 37) u101 101),Z2158,Z2158⟩,Z3150⟩,⟨⟨Z354,Z4769,Z354,Z354⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7146 u37 37) u101 101),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2287 112),Z3417⟩,⟨⟨Z658,Z5185,Z658,Z658⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z7349 u89 89),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R u48 Z2466 48),Z3649⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6154,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1977,(R Z7604 u83 83),Z1977,Z1977⟩,(R Z2866 u54 54),Z3854⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4283,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1333 u18 18),(R (R (R Z6909 u37 37) u74 74) u101 101),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2192,Z7842,Z2192,Z2192⟩,(R u127 Z3252 127)⟩,⟨⟨Z471,Z4980,Z471,Z471⟩,⟨(R u96 Z1559 96),(R Z7186 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2342 u101 101),Z3452⟩,⟨⟨Z694,Z5264,Z694,Z694⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7376 u37 37) u101 101),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u113 Z2515 113),Z3703⟩,⟨⟨(R Z1040 u83 83),(R (R (R Z6419 u37 37) u83 83) u101 101),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R Z2027 u101 101),(R Z7695 u89 89),(R Z2027 u101 101),(R Z2027 u101 101)⟩,Z2962,Z3879⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4503,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R Z1411 u83 83),Z6997,(R Z1411 u83 83),(R Z1411 u83 83)⟩,Z2226,Z3321⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5077,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),(R (R Z7247 u74 74) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2364 48),Z3517⟩,⟨⟨Z740,Z5603,Z740,Z740⟩,⟨Z1847,(R (R (R Z7436 u37 37) u89 89) u101 101),Z1847,Z1847⟩,Z2681,Z3759⟩,⟨⟨(R u82 Z1133 82),(R (R Z6571 u37 37) u101 101),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u112 Z2067 112),(R Z7730 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u127 Z3031 127),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4116,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1200 u83 83) u85 85),Z6724,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2134,(R (R Z7769 u37 37) u101 101),Z2134,Z2134⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z321 u3 3),Z4664,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u21 Z1480 21),Z7073,(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u48 Z2260 48),Z3378⟩,⟨⟨Z618,Z5145,Z618,Z618⟩,⟨Z1659,Z7303,Z1659,Z1659⟩,(R u127 (R u112 Z2430 112) 127),Z3617⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6014,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1945 u37 37) u54 54),Z7488,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,(R u118 (R Z2786 u114 114) 118),Z3825⟩⟩,⟨⟨⟨Z184,Z4203,Z184,Z184⟩,⟨(R u96 Z1242 96),(R (R Z6857 u37 37) u101 101),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2168,(R (R Z7804 u37 37) u101 101),Z2168,Z2168⟩,(R Z3182 u54 54)⟩,⟨⟨Z378,Z4831,Z378,Z378⟩,⟨(R u32 Z1522 32),(R (R Z7151 u37 37) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2307,Z3424⟩,⟨⟨Z667,Z5213,Z667,Z667⟩,⟨Z1756,Z7358,Z1756,Z1756⟩,(R u112 Z2473 112),Z3671⟩,⟨⟨Z996,(R Z6206 u74 74),Z996,Z996⟩,⟨(R Z1999 u37 37),(R (R (R Z7609 u37 37) u83 83) u101 101),(R Z1999 u37 37),(R Z1999 u37 37)⟩,(R u118 Z2878 118),Z3859⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4299,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,Z6930,Z1360,Z1360⟩,Z2204,(R u127 Z3256 127)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5057,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1574 32),(R (R Z7217 u74 74) u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z2346 u101 101),Z3460⟩,⟨⟨Z706,Z5280,Z706,Z706⟩,⟨Z1819,Z7384,Z1819,Z1819⟩,Z2647,Z3710⟩,⟨⟨(R u21 Z1056 21),(R Z6442 u83 83),(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u48 Z2032 48),(R Z7704 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2988,Z3979⟩⟩,⟨⟨⟨Z287,Z4524,Z287,Z287⟩,⟨(R u32 Z1419 32),(R (R Z7001 u37 37) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2230,Z3325⟩,⟨⟨(R Z562 u67 67),Z5097,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1632 32),(R Z7261 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2378 112),Z3524⟩,⟨⟨Z761,Z5712,Z761,Z761⟩,⟨Z1852,Z7451,Z1852,Z1852⟩,(R u118 (R u113 Z2708 113) 118),Z3763⟩,⟨⟨(R u118 (R u82 Z1140 82) 118),Z6590,(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,⟨(R u112 Z2074 112),Z7740,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3041,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4139,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1210 32),(R Z6768 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2141,(R (R Z7774 u37 37) u101 101),Z2141,Z2141⟩,Z3114⟩,⟨⟨Z330,Z4699,Z330,Z330⟩,⟨Z1485,(R (R Z7129 u37 37) u101 101),Z1485,Z1485⟩,(R u112 Z2273 112),Z3390⟩,⟨⟨Z632,Z5160,Z632,Z632⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7323 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2434 112),Z3632⟩,⟨⟨(R u82 Z920 82),Z6063,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1950 u54 54),(R Z7590 u83 83),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u127 Z2821 127),Z3831⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4224,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1255,(R (R Z6862 u37 37) u101 101),Z1255,Z1255⟩,⟨Z2183,(R (R Z7813 u37 37) u101 101),Z2183,Z2183⟩,(R u118 Z3192 118)⟩,⟨⟨Z401,Z4910,Z401,Z401⟩,⟨(R u32 Z1533 32),Z7170,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R Z2317 u37 37),Z3430⟩,⟨⟨Z671,Z5247,Z671,Z671⟩,⟨(R Z1763 u114 114),(R (R Z7362 u37 37) u101 101),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u112 Z2478 112),Z3679⟩,⟨⟨(R Z1011 u18 18),Z6266,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z2010,(R Z7616 u83 83),Z2010,Z2010⟩,(R u113 Z2924 113),Z3868⟩⟩,⟨⟨⟨Z247,Z4344,Z247,Z247⟩,⟨Z1375,Z6945,Z1375,Z1375⟩,Z2210,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z512,Z5063,Z512,Z512⟩,⟨(R u32 Z1580 32),(R (R Z7224 u74 74) u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2350 48),Z3498⟩,⟨⟨(R Z720 u74 74),Z5303,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1828,Z7395,Z1828,Z1828⟩,Z2671,Z3726⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z6522 u89 89),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2041 48),(R (R (R Z7709 u37 37) u89 89) u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z2997 u114 114),Z3988⟩⟩,⟨⟨⟨Z295,Z4548,Z295,Z295⟩,⟨(R u96 Z1440 96),(R (R Z7013 u37 37) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2235,Z3331⟩,⟨⟨Z567,Z5110,Z567,Z567⟩,⟨(R u32 Z1642 32),(R (R (R Z7265 u37 37) u74 74) u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2388 112),Z3536⟩,⟨⟨Z767,Z5743,Z767,Z767⟩,⟨Z1857,Z7460,Z1857,Z1857⟩,(R u118 Z2764 118),Z3769⟩,⟨⟨(R u21 Z1159 21),(R (R Z6606 u37 37) u101 101),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7745 u37 37) u101 101),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3054,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4095,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,Z6630,Z1167,Z1167⟩,⟨Z2116,Z7757,Z2116,Z2116⟩,Z3080⟩,⟨⟨Z300,Z4611,Z300,Z300⟩,⟨(R u96 Z1451 96),Z7026,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2240,Z3352⟩,⟨⟨Z591,Z5133,Z591,Z591⟩,⟨(R u96 Z1648 96),(R (R (R Z7271 u37 37) u74 74) u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2403 48),Z3560⟩,⟨⟨Z774,Z5879,Z774,Z774⟩,⟨Z1864,(R (R Z7466 u37 37) u101 101),Z1864,Z1864⟩,(R u118 Z2775 118),Z3794⟩⟩,⟨⟨⟨Z161,Z4164,Z161,Z161⟩,⟨(R u32 Z1221 32),(R Z6830 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2151,Z7795,Z2151,Z2151⟩,(R u127 Z3135 127)⟩,⟨⟨(R Z351 u67 67),Z4757,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z7141,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2281 112),Z3399⟩,⟨⟨(R Z643 u9 9),Z5178,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R Z1734 u2 2),(R Z7330 u83 83),(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u48 Z2458 48),Z3642⟩,⟨⟨Z941,(R (R Z6138 u37 37) u101 101),Z941,Z941⟩,⟨(R u118 Z1969 118),(R Z7598 u83 83),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R Z2836 u115 115),Z3849⟩⟩,⟨⟨⟨Z194,Z4259,Z194,Z194⟩,⟨Z1310,Z6897,Z1310,Z1310⟩,⟨(R Z2188 u74 74),Z7831,(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z447 65),Z4932,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1556 96),(R (R (R Z7180 u37 37) u74 74) u101 101),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2333,Z3439⟩,⟨⟨Z680,Z5261,Z680,Z680⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7373 u37 37) u101 101),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R (R u112 Z2487 112) u128 128),Z3697⟩,⟨⟨(R u82 Z1030 82),(R (R Z6406 u83 83) u89 89),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R Z2024 u101 101),(R (R (R Z7689 u37 37) u89 89) u101 101),(R Z2024 u101 101),(R Z2024 u101 101)⟩,Z2946,Z3876⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4416,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R (R Z6984 u37 37) u89 89) u101 101),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,Z2223,Z3318⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5069,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1603 96),(R (R Z7244 u74 74) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2361 48),Z3512⟩,⟨⟨Z737,Z5459,Z737,Z737⟩,⟨Z1844,(R Z7421 u83 83),Z1844,Z1844⟩,(R (R Z2676 u114 114) u115 115),Z3741⟩,⟨⟨Z1095,Z6542,Z1095,Z1095⟩,⟨(R u112 Z2061 112),(R Z7721 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R (R Z3025 u51 51) u57 57) u63 63),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4103,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1196 u83 83) u85 85),Z6671,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2130,Z7766,Z2130,Z2130⟩,(R Z3099 u128 128)⟩,⟨⟨Z314,Z4652,Z314,Z314⟩,⟨(R u96 Z1458 96),(R Z7046 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2249 48),Z3372⟩,⟨⟨(R Z614 u74 74),Z5141,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1653 96),(R Z7291 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2410 48),Z3614⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5966,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1924,Z7473,Z1924,Z1924⟩,(R u118 (R Z2782 u114 114) 118),Z3820⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4179,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),Z6846,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2164,(R (R Z7800 u37 37) u101 101),Z2164,Z2164⟩,Z3156⟩,⟨⟨Z360,Z4773,Z360,Z360⟩,⟨Z1519,(R (R Z7148 u37 37) u101 101),Z1519,Z1519⟩,Z2295,Z3418⟩,⟨⟨Z659,Z5197,Z659,Z659⟩,⟨Z1749,(R Z7352 u89 89),Z1749,Z1749⟩,(R u48 Z2468 48),Z3651⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6170 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1996,(R (R (R Z7605 u37 37) u83 83) u101 101),Z1996,Z1996⟩,(R u118 Z2867 118),Z3855⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4288,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u82 Z1348 82),(R Z6916 u74 74),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2193,Z7850,Z2193,Z2193⟩,(R u127 Z3253 127)⟩,⟨⟨Z472,Z4984,Z472,Z472⟩,⟨(R u96 Z1560 96),(R (R Z7191 u74 74) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2343 u101 101),Z3454⟩,⟨⟨Z695,Z5265,Z695,Z695⟩,⟨(R (R Z1815 u67 67) u115 115),Z7380,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3704⟩,⟨⟨(R u21 Z1044 21),(R Z6422 u83 83),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2028,(R Z7696 u89 89),Z2028,Z2028⟩,(R (R Z2967 u50 50) u57 57),Z3881⟩⟩,⟨⟨⟨Z276,Z4508,Z276,Z276⟩,⟨(R (R Z1412 u83 83) u89 89),Z6998,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,Z2227,Z3322⟩,⟨⟨Z542,Z5083,Z542,Z542⟩,⟨(R u127 (R u96 Z1607 96) 127),(R (R (R Z7249 u37 37) u74 74) u101 101),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,(R u112 Z2375 112),Z3519⟩,⟨⟨Z742,Z5658,Z742,Z742⟩,⟨Z1848,(R Z7440 u89 89),Z1848,Z1848⟩,(R u49 Z2692 49),Z3760⟩,⟨⟨(R u118 (R u82 Z1134 82) 118),Z6574,(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,⟨(R u112 Z2070 112),(R Z7732 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u127 Z3032 127),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4123,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u32 Z1203 32),(R (R Z6740 u37 37) u101 101),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2135,(R (R Z7770 u37 37) u101 101),Z2135,Z2135⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z322 u3 3),Z4668,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1482,(R (R Z7074 u37 37) u101 101),Z1482,Z1482⟩,(R u48 Z2261 48),Z3382⟩,⟨⟨Z621,Z5146,Z621,Z621⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7304,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u112 Z2431 112),Z3618⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6018,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1946 u37 37),(R (R Z7578 u83 83) u89 89),(R Z1946 u37 37),(R Z1946 u37 37)⟩,Z2787,Z3827⟩⟩,⟨⟨⟨Z185,Z4207,Z185,Z185⟩,⟨(R u96 Z1244 96),(R (R Z6859 u37 37) u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2170,(R (R Z7806 u37 37) u101 101),Z2170,Z2170⟩,(R Z3184 u54 54)⟩,⟨⟨Z379,Z4854,Z379,Z379⟩,⟨(R u32 Z1523 32),Z7155,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2308,Z3425⟩,⟨⟨Z668,Z5217,Z668,Z668⟩,⟨(R Z1759 u114 114),Z7359,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u112 Z2474 112),Z3672⟩,⟨⟨Z997,(R Z6242 u83 83),Z997,Z997⟩,⟨(R Z2001 u37 37),(R (R (R Z7610 u37 37) u83 83) u101 101),(R Z2001 u37 37),(R Z2001 u37 37)⟩,(R u118 Z2879 118),Z3861⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4303,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,Z6931,Z1371,Z1371⟩,Z2205,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5058,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1575 32),(R (R Z7218 u74 74) u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2347 u101 101),Z3464⟩,⟨⟨Z707,Z5287,Z707,Z707⟩,⟨Z1820,Z7392,Z1820,Z1820⟩,(R (R Z2649 u50 50) u51 51),Z3716⟩,⟨⟨(R u21 Z1057 21),(R (R (R Z6502 u37 37) u89 89) u101 101),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u48 Z2035 48),(R (R (R Z7705 u37 37) u89 89) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2991,Z3980⟩⟩,⟨⟨⟨Z289,Z4528,Z289,Z289⟩,⟨(R u32 Z1424 32),(R (R Z7009 u37 37) u101 101),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2231,Z3326⟩,⟨⟨(R Z563 u67 67),Z5100,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1633 32),(R Z7262 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2385 112),Z3525⟩,⟨⟨Z762,Z5720,Z762,Z762⟩,⟨Z1853,Z7452,Z1853,Z1853⟩,(R u118 (R u113 Z2712 113) 118),Z3764⟩,⟨⟨Z1148,(R (R Z6601 u37 37) u101 101),Z1148,Z1148⟩,⟨(R u112 Z2076 112),(R (R Z7741 u37 37) u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u127 Z3044 127),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4147,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u32 Z1215 32),(R (R Z6771 u37 37) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2144,(R (R Z7775 u37 37) u101 101),Z2144,Z2144⟩,Z3115⟩,⟨⟨Z341,Z4711,Z341,Z341⟩,⟨(R u21 Z1486 21),Z7133,(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2274 112),Z3392⟩,⟨⟨Z633,Z5163,Z633,Z633⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7324 u37 37) u83 83) u101 101),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 (R u112 Z2435 112) 127),Z3633⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R Z6070 u37 37) u101 101),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u118 Z1962 118),(R Z7591 u83 83),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u127 Z2822 127),Z3832⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4231,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6865,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2184 u74 74),(R (R Z7814 u37 37) u101 101),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R u118 Z3193 118)⟩,⟨⟨Z403,Z4915,Z403,Z403⟩,⟨(R u32 Z1534 32),Z7172,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R Z2319 u37 37),Z3433⟩,⟨⟨Z676,Z5253,Z676,Z676⟩,⟨Z1765,Z7366,Z1765,Z1765⟩,(R u112 Z2480 112),Z3680⟩,⟨⟨(R Z1015 u18 18),(R (R Z6317 u37 37) u101 101),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z2020,(R Z7619 u83 83),Z2020,Z2020⟩,(R u113 Z2927 113),Z3869⟩⟩,⟨⟨⟨Z261,Z4392,Z261,Z261⟩,⟨Z1376,(R Z6961 u83 83),Z1376,Z1376⟩,Z2212,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z518,Z5064,Z518,Z518⟩,⟨(R u96 Z1599 96),(R (R Z7225 u74 74) u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2351 48),Z3500⟩,⟨⟨(R Z723 u74 74),Z5304,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1832,Z7397,Z1832,Z1832⟩,Z2672,Z3733⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R Z6526 u89 89),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u48 Z2045 48),(R (R (R Z7710 u37 37) u89 89) u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2999,Z4003⟩⟩,⟨⟨⟨Z296,Z4568,Z296,Z296⟩,⟨(R u96 Z1444 96),(R (R Z7014 u37 37) u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2236,Z3335⟩,⟨⟨Z579,Z5116,Z579,Z579⟩,⟨(R u96 Z1643 96),(R (R (R Z7266 u37 37) u74 74) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2389 112),Z3553⟩,⟨⟨Z768,Z5744,Z768,Z768⟩,⟨Z1858,(R (R Z7461 u37 37) u101 101),Z1858,Z1858⟩,(R u118 Z2768 118),Z3771⟩,⟨⟨(R u21 Z1160 21),(R (R Z6614 u37 37) u101 101),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7746 u37 37) u101 101),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3055,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4096,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1173,Z6638,Z1173,Z1173⟩,⟨Z2121,Z7763,Z2121,Z2121⟩,Z3086⟩,⟨⟨Z308,Z4616,Z308,Z308⟩,⟨(R u96 Z1452 96),Z7033,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2241,Z3353⟩,⟨⟨Z599,Z5138,Z599,Z599⟩,⟨(R u96 Z1649 96),(R Z7277 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2405 48),Z3561⟩,⟨⟨Z775,(R (R Z5923 u37 37) u101 101),Z775,Z775⟩,⟨Z1866,(R (R Z7467 u37 37) u101 101),Z1866,Z1866⟩,(R u118 Z2776 118),Z3795⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4167,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1229 96),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2156,Z7796,Z2156,Z2156⟩,Z3137⟩,⟨⟨(R Z352 u67 67),Z4761,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1515 u89 89),Z7144,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2285 112),Z3412⟩,⟨⟨(R Z644 u9 9),Z5183,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R (R Z7345 u37 37) u89 89) u101 101),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R u48 Z2461 48),Z3644⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z6139 u37 37) u101 101),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u118 Z1970 118),(R Z7601 u83 83),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z2840,Z3850⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4276,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1313,Z6900,Z1313,Z1313⟩,⟨Z2189,Z7839,Z2189,Z2189⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z450 65),Z4960,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1557 96),(R Z7181 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2334,Z3445⟩,⟨⟨Z688,Z5262,Z688,Z688⟩,⟨Z1796,(R (R Z7374 u37 37) u101 101),Z1796,Z1796⟩,(R u49 Z2500 49),Z3699⟩,⟨⟨(R u82 Z1031 82),(R (R (R Z6417 u37 37) u83 83) u101 101),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R Z2025 u101 101),(R Z7690 u89 89),(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z2958,Z3877⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4488,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z6993 u37 37) u101 101),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,Z2224,Z3319⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5070,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1604 96),(R (R Z7245 u74 74) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2362 48),Z3514⟩,⟨⟨Z738,Z5537,Z738,Z738⟩,⟨Z1845,(R Z7422 u83 83),Z1845,Z1845⟩,(R (R Z2677 u114 114) u115 115),Z3756⟩,⟨⟨(R u21 Z1098 21),(R (R Z6569 u37 37) u101 101),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u112 Z2064 112),(R Z7728 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u127 Z3026 127),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4111,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1197 u83 83) u85 85),Z6721,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2131,Z7767,Z2131,Z2131⟩,(R Z3100 u128 128)⟩,⟨⟨Z315,Z4656,Z315,Z315⟩,⟨Z1466,(R Z7050 u74 74),Z1466,Z1466⟩,(R u48 Z2253 48),Z3373⟩,⟨⟨Z616,Z5143,Z616,Z616⟩,⟨(R u96 Z1655 96),(R Z7296 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2428 112),Z3615⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z5998 u37 37) u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1937,Z7484,Z1937,Z1937⟩,(R u118 (R Z2783 u114 114) 118),Z3821⟩⟩,⟨⟨⟨Z178,Z4183,Z178,Z178⟩,⟨(R u96 Z1238 96),(R (R Z6848 u37 37) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2165,(R (R Z7801 u37 37) u101 101),Z2165,Z2165⟩,Z3158⟩,⟨⟨Z374,Z4775,Z374,Z374⟩,⟨(R u32 Z1520 32),(R (R Z7149 u37 37) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2301,Z3420⟩,⟨⟨Z665,Z5203,Z665,Z665⟩,⟨Z1751,(R (R Z7354 u37 37) u101 101),Z1751,Z1751⟩,(R u48 Z2471 48),Z3654⟩,⟨⟨Z989,(R Z6198 u74 74),Z989,Z989⟩,⟨Z1997,(R (R (R Z7606 u37 37) u83 83) u101 101),Z1997,Z1997⟩,(R u118 Z2869 118),Z3856⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4291,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u82 Z1351 82),(R (R Z6924 u37 37) u101 101),(R u82 Z1351 82),(R u82 Z1351 82)⟩,Z2200,(R u127 Z3254 127)⟩,⟨⟨Z475,Z5007,Z475,Z475⟩,⟨(R u96 Z1561 96),(R (R (R Z7194 u37 37) u74 74) u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2344,Z3455⟩,⟨⟨Z697,Z5266,Z697,Z697⟩,⟨(R (R Z1817 u67 67) u115 115),Z7381,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2628,Z3706⟩,⟨⟨(R u21 Z1046 21),(R Z6426 u83 83),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z2029 u101 101),(R (R (R Z7697 u37 37) u89 89) u101 101),(R Z2029 u101 101),(R Z2029 u101 101)⟩,(R (R Z2970 u50 50) u57 57),Z3975⟩⟩,⟨⟨⟨Z277,Z4516,Z277,Z277⟩,⟨Z1413,Z6999,Z1413,Z1413⟩,Z2228,Z3323⟩,⟨⟨(R Z559 u67 67),Z5091,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z7256 u74 74),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,(R u112 Z2376 112),Z3521⟩,⟨⟨Z748,Z5687,Z748,Z748⟩,⟨Z1850,(R (R Z7445 u37 37) u101 101),Z1850,Z1850⟩,(R u49 (R u21 Z2694 21) 49),Z3761⟩,⟨⟨(R u82 Z1138 82),Z6585,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u112 Z2071 112),(R (R Z7733 u37 37) u101 101),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3035,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1206 32),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2136,(R (R Z7772 u37 37) u101 101),Z2136,Z2136⟩,Z3105⟩,⟨⟨(R Z323 u3 3),Z4683,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u21 Z1483 21),(R (R (R Z7099 u37 37) u83 83) u101 101),(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z2266,Z3384⟩,⟨⟨Z622,Z5152,Z622,Z622⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7305,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u112 Z2432 112),Z3619⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6030,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1947 u37 37) u54 54),(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),(R (R Z1947 u37 37) u54 54),(R (R Z1947 u37 37) u54 54)⟩,(R (R Z2813 u51 51) u63 63),Z3829⟩⟩,⟨⟨⟨Z186,Z4211,Z186,Z186⟩,⟨(R u96 Z1245 96),(R (R Z6860 u37 37) u101 101),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2176,(R (R Z7807 u37 37) u101 101),Z2176,Z2176⟩,(R u118 Z3189 118)⟩,⟨⟨Z380,Z4904,Z380,Z380⟩,⟨(R u32 Z1531 32),Z7167,(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2311,Z3427⟩,⟨⟨Z669,Z5224,Z669,Z669⟩,⟨(R Z1761 u114 114),Z7360,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u112 Z2476 112),Z3675⟩,⟨⟨Z999,(R Z6250 u89 89),Z999,Z999⟩,⟨Z2002,(R (R (R Z7611 u37 37) u83 83) u101 101),Z2002,Z2002⟩,(R Z2891 u128 128),Z3864⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4308,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1372,(R (R Z6938 u37 37) u101 101),Z1372,Z1372⟩,Z2208,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5061,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1577 32),(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2348,Z3465⟩,⟨⟨(R Z718 u74 74),Z5293,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1821,Z7393,Z1821,Z1821⟩,(R (R Z2651 u50 50) u51 51),Z3719⟩,⟨⟨(R u21 Z1058 21),(R Z6506 u89 89),(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u48 Z2038 48),(R (R (R Z7706 u37 37) u89 89) u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2993 u114 114),Z3984⟩⟩,⟨⟨⟨Z290,Z4532,Z290,Z290⟩,⟨(R u32 Z1430 32),(R (R Z7010 u37 37) u101 101),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2232,Z3327⟩,⟨⟨(R Z564 u67 67),Z5104,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1636 32),(R Z7263 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2386 112),Z3528⟩,⟨⟨Z763,Z5727,Z763,Z763⟩,⟨Z1854,(R (R Z7453 u37 37) u101 101),Z1854,Z1854⟩,(R u113 Z2718 113),Z3765⟩,⟨⟨(R u21 Z1149 21),(R (R Z6602 u37 37) u101 101),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2083,(R (R Z7742 u37 37) u101 101),Z2083,Z2083⟩,(R Z3049 u115 115),Z4067⟩⟩⟩,⟨⟨⟨⟨Z141,Z4148,Z141,Z141⟩,⟨(R u32 Z1216 32),Z6775,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2145,Z7778,Z2145,Z2145⟩,(R (R Z3127 u57 57) u63 63)⟩,⟨⟨(R Z347 u67 67),Z4745,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1502,Z7135,Z1502,Z1502⟩,(R u112 Z2275 112),Z3394⟩,⟨⟨Z634,Z5167,Z634,Z634⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7325 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2436 112),Z3637⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u114 114),Z6074,(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,⟨Z1963,(R Z7594 u83 83),Z1963,Z1963⟩,Z2823,Z3842⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4232,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6867,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2185 u74 74),(R (R Z7815 u37 37) u101 101),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u118 Z3201 118)⟩,⟨⟨Z404,Z4916,Z404,Z404⟩,⟨(R u32 Z1535 32),(R Z7173 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2327,Z3434⟩,⟨⟨Z677,Z5258,Z677,Z677⟩,⟨Z1770,Z7369,Z1770,Z1770⟩,(R u112 Z2481 112),Z3682⟩,⟨⟨(R u82 Z1027 82),(R (R Z6318 u37 37) u101 101),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z2021,(R Z7630 u83 83),Z2021,Z2021⟩,(R u113 Z2930 113),Z3871⟩⟩,⟨⟨⟨Z262,Z4396,Z262,Z262⟩,⟨Z1380,(R (R (R Z6963 u37 37) u83 83) u101 101),Z1380,Z1380⟩,Z2214,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z519,Z5065,Z519,Z519⟩,⟨(R u96 Z1600 96),(R (R Z7239 u74 74) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2352 48),Z3503⟩,⟨⟨Z724,Z5305,Z724,Z724⟩,⟨Z1833,(R (R Z7412 u83 83) u89 89),Z1833,Z1833⟩,Z2673,Z3735⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R (R Z6537 u37 37) u101 101),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u48 Z2048 48),(R (R (R Z7711 u37 37) u89 89) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R (R Z3020 u51 51) u57 57) u63 63),Z4004⟩⟩,⟨⟨⟨Z297,Z4579,Z297,Z297⟩,⟨(R u96 Z1445 96),(R (R Z7015 u37 37) u101 101),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2237,Z3337⟩,⟨⟨Z580,Z5120,Z580,Z580⟩,⟨(R u96 Z1644 96),(R (R (R Z7268 u37 37) u74 74) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2390 112),Z3555⟩,⟨⟨Z771,Z5745,Z771,Z771⟩,⟨Z1859,(R (R Z7462 u37 37) u101 101),Z1859,Z1859⟩,(R u118 Z2769 118),Z3773⟩,⟨⟨(R u21 Z1161 21),(R (R Z6618 u37 37) u101 101),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2110,(R (R Z7747 u37 37) u101 101),Z2110,Z2110⟩,Z3066,Z4084⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24018 ok24018)
