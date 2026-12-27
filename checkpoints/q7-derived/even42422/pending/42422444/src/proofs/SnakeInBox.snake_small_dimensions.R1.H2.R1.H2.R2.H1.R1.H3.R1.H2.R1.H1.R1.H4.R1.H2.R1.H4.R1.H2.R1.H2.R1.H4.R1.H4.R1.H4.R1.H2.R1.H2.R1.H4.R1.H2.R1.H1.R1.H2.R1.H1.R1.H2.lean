import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s16523 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 74770146476040) (lf 1138821) (lf 1138821)) (node (lf 1098981675520925860) (lf 7248363570) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16712081577) (lf 8043492070646436053020)) (node (node (lf 113811198713999) (lf 882783596854001678) (lf 113811198713999) (lf 113811198713999)) (lf 17114325175) (lf 2072701) (lf 9372026947921477763116)) (node (node (lf 102815008776331) (lf 1107994367903711252) (lf 102815008776331) (lf 102815008776331)) (lf 100344827939109294114897932) (lf 3522857) (lf 725164211797442572)) (node (node (lf 11879653543) (lf 1098968476816850980) (lf 11879653543) (lf 11879653543)) (lf 8120901717) (lf 3457393) (lf 1157540564095877158))) (node (node (node (lf 92919001325701) (lf 76969169551372) (lf 92919001325701) (lf 92919001325701)) (node (lf 8120639529) (lf 1107994367904022598) (lf 8120639529) (lf 8120639529)) (lf 17114734799) (lf 9371900838335818137628)) (node (node (lf 82209907429036952849055752) (lf 891797393312530452) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 2105505) (lf 1056889) (lf 9372026953419035902006)) (node (node (lf 103364831715468) (lf 7748371185964799000602) (lf 103364831715468) (lf 103364831715468)) (lf 7583965261) (lf 3359031) (lf 891801246435426318)) (node (node (lf 97318390243469) (lf 91266713206822) (lf 97318390243469) (lf 97318390243469)) (lf 50033349713947) (lf 3309947) (lf 108862456250418))) (node (node (node (lf 42333143965709) (lf 9076545758776975998988) (lf 42333143965709) (lf 42333143965709)) (lf 104466222637210) (lf 66528305913909) (lf 9150422816960100646942)) (node (node (lf 5704458261) (lf 891803990382395412) (lf 5704458261) (lf 5704458261)) (lf 5302198343) (lf 3178765) (lf 8855419052257054507084)) (node (node (lf 270353) (lf 1107970178647670810) (lf 270353) (lf 270353)) (lf 14363033811) (lf 3211591) (lf 141297579278362)) (node (node (lf 12819226791) (lf 108856349179946) (lf 12819226791) (lf 12819226791)) (lf 6376087639) (lf 8043492064049366286352) (lf 108862456676422))) (node (node (node (lf 112711552966797) (lf 78068144308238) (lf 112711552966797) (lf 112711552966797)) (lf 12685058205) (lf 139654621749462) (lf 9372026945722454507560)) (node (node (lf 1253401) (lf 4966465556) (lf 1253401) (lf 1253401)) (lf 14027399365) (lf 3375389) (lf 9298276025712291807322)) (node (node (lf 1368103) (lf 9076689881661633511450) (lf 1368103) (lf 1368103)) (lf 118761551708356) (lf 3539291) (lf 141298250367012)) (node (node (lf 16174686353) (lf 1098993765584617514) (lf 16174686353) (lf 16174686353)) (lf 729169) (lf 9371864802941729341456) (lf 7748263089678137262088)))) (node (node (node (node (lf 13221568645) (lf 891787497708077064) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578662) (lf 1108000964973576242) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16107765928) (lf 9371720694350722990108)) (node (node (lf 113811198828687) (lf 1107963581577969678) (lf 113811198828687) (lf 113811198828687)) (lf 1564857) (lf 114852675792889672658288700) (lf 9372026949020989390894)) (node (node (lf 981871590655615114) (lf 135247849668628) (lf 981871590655615114) (lf 981871590655615114)) (lf 13960323212) (lf 3260715) (lf 1157516373094875148)) (node (node (lf 6789194545579406164104) (lf 90164919943204) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8120901657) (lf 3178869) (lf 17247387690))) (node (node (node (lf 110512261177481) (lf 945832893064839180) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416639129) (lf 1108000964973576266) (lf 12416639129) (lf 12416639129)) (lf 2089135) (lf 9298140883638609985564)) (node (node (lf 6493974569610265067656) (lf 90162772344852) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1459212463857270853) (lf 2105593) (lf 8043699252721969889338)) (node (node (lf 52231030431771) (lf 747682203357724698) (lf 52231030431771) (lf 52231030431771)) (lf 14027448525) (lf 3350935) (lf 10804936724)) (node (node (lf 96768634421388) (lf 945847186716246054) (lf 96768634421388) (lf 96768634421388)) (lf 122610245066907) (lf 3473789) (lf 141303619682354))) (node (node (node (lf 1207006484530069517) (lf 882782497342373900) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 4094124061) (lf 136905641074869) (lf 8043708244528061857822)) (node (node (lf 29139004497941) (lf 1098969576328445972) (lf 29139004497941) (lf 29139004497941)) (lf 14362935495) (lf 3293453) (lf 9298276018015710412876)) (node (node (lf 1319057) (lf 945840589646479386) (lf 1319057) (lf 1319057)) (lf 64327135158341) (lf 3195211) (lf 891801247240732698)) (node (node (lf 3288719377) (lf 134148203626538) (lf 3288719377) (lf 3288719377)) (lf 6375989279) (lf 7527046280379342618640) (lf 141303753916490))) (node (node (node (lf 7527046286980976582794) (lf 78070291791886) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 4228341815) (lf 2039929) (lf 7527109346167288709164)) (node (node (lf 972878685320454280) (lf 135247849472020) (lf 972878685320454280) (lf 972878685320454280)) (lf 50033081294923) (lf 3490077) (lf 9372081032898448162936)) (node (node (lf 11678318759) (lf 945840591391571994) (lf 11678318759) (lf 11678318759)) (lf 119311441748167) (lf 3440993) (lf 1157540563961659428)) (node (node (lf 29140480991253) (lf 945863679390810162) (lf 29140480991253) (lf 29140480991253)) (lf 2105567) (lf 6862891440528599253016) (lf 74770146295816)))) (node (node (node (node (lf 882795696314450053) (lf 1098953083654127624) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 16577388711) (lf 945863679390859332) (lf 16577388711) (lf 16577388711)) (lf 62129722466349) (lf 7600896313666168111132)) (node (node (lf 927837191354310794) (lf 945833994321805326) (lf 927837191354310794) (lf 927837191354310794)) (lf 1548473) (lf 140754468896956) (lf 9372026952319524274228)) (node (node (lf 1286173) (lf 115456908869652) (lf 1286173) (lf 1286173)) (lf 43435743043599) (lf 3391789) (lf 891801246301208588)) (node (node (lf 163831125229611) (lf 90168141168676) (lf 163831125229611) (lf 163831125229611)) (lf 14564368537) (lf 3424633) (lf 17247584298))) (node (node (node (lf 900812294652502148) (lf 738667308058443788) (lf 900812294652502148) (lf 900812294652502148)) (lf 67624059232283) (lf 1974385) (lf 7527046288075924013086)) (node (node (lf 7674638256168252833928) (lf 90164919828500) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 117111747322053) (lf 3416479) (lf 8043735281518988918842)) (node (node (lf 10551960982613844549646) (lf 7748380193164053757978) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 14027432081) (lf 3506497) (lf 141301337702420)) (node (node (lf 1433647) (lf 91267652796454) (lf 1433647) (lf 1433647)) (lf 6241869901) (lf 3539327) (lf 1157540566109143108))) (node (node (node (lf 95118293049483) (lf 76973062111244) (lf 95118293049483) (lf 95118293049483)) (lf 4094009373) (lf 138554908508340) (lf 9298140884738121613342)) (node (node (lf 14429708441) (lf 107756703268884) (lf 14429708441) (lf 14429708441)) (lf 48933166964805) (lf 3375377) (lf 9372081009808703979598)) (node (node (lf 160532187676709) (lf 84670583029786) (lf 160532187676709) (lf 160532187676709)) (lf 64327672045637) (lf 3342667) (lf 945844442769276954)) (node (node (lf 3288670225) (lf 945863679390810154) (lf 3288670225) (lf 3288670225)) (lf 17114587355) (lf 9371765723749927010320) (lf 1108000965712068690))) (node (node (node (lf 25840603766799) (lf 6051225688587089690638) (lf 25840603766799) (lf 25840603766799)) (lf 4228309039) (lf 16712130805) (lf 9150503889449974857772)) (node (node (lf 50029859676187) (lf 945863679390810132) (lf 50029859676187) (lf 50029859676187)) (lf 1679437) (lf 3522847) (lf 141296371138568)) (node (node (lf 22542605918217) (lf 1107970178648211482) (lf 22542605918217) (lf 22542605918217)) (lf 135804653068499) (lf 3178861) (lf 90170759004196)) (node (node (lf 93091568025198314593222676) (lf 107760327360562) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1777825) (lf 9297870665461944008728) (lf 74774038609928)))) (node (node (node (node (lf 1188972293469110281) (lf 1107960283312078856) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 3825639465) (lf 1107994367903744070) (lf 3825639465) (lf 3825639465)) (lf 1639371844329504812) (lf 9297996768450533867548)) (node (node (lf 26939175854089) (lf 738675003700232212) (lf 26939175854089) (lf 26939175854089)) (lf 1515681) (lf 1153061708849987774) (lf 9298077847537477845046)) (node (node (lf 85837127663781805736230924) (lf 135248118464532) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 13893165199) (lf 3277107) (lf 141296640409612)) (node (node (lf 59926403964941) (lf 945846089889234980) (lf 59926403964941) (lf 59926403964941)) (lf 52232909905995) (lf 3539321) (lf 141303619682346))) (node (node (node (lf 10403045515) (lf 747674507313201164) (lf 10403045515) (lf 10403045515)) (lf 67623924949035) (lf 1974449) (lf 9297978755151535980574)) (node (node (lf 417819) (lf 90168141053972) (lf 417819) (lf 417819)) (lf 116561924391109) (lf 3547567) (lf 9371927876426256826426)) (node (node (lf 1318945) (lf 84665751126042) (lf 1318945) (lf 1318945)) (lf 50033618231379) (lf 3195205) (lf 738678859909857306)) (node (node (lf 11142112670088899641358) (lf 945847186716442662) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 6241820701) (lf 7526974222785304559632) (lf 141300398506052))) (node (node (node (lf 112710479126669) (lf 9076689873965052117004) (lf 112710479126669) (lf 112710479126669)) (lf 12685107373) (lf 8523800663) (lf 9298275992726942973982)) (node (node (lf 14362591384) (lf 7248101396) (lf 14362591384) (lf 14362591384)) (lf 110514274869385) (lf 3522833) (lf 9372026971011221946454)) (node (node (lf 98967590600869) (lf 891797393581326362) (lf 98967590600869) (lf 98967590600869)) (lf 119311307530437) (lf 3473749) (lf 1098966830100152346)) (node (node (lf 11879702673) (lf 108859839004714) (lf 11879702673) (lf 11879702673)) (lf 14966972575) (lf 9297996761853464100880) (lf 141303753916524))) (node (node (node (lf 1216014783430656015) (lf 9002758783581515202574) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 12819325111) (lf 68727731871803) (lf 9298086849239174463532)) (node (node (lf 3959676955) (lf 108856617779220) (lf 3959676955) (lf 3959676955)) (lf 42336231399437) (lf 3309861) (lf 141296371859464)) (node (node (lf 97318121824421) (lf 7748380198661611896868) (lf 97318121824421) (lf 97318121824421)) (lf 16577650899) (lf 3285391) (lf 91262820859937)) (node (node (lf 1098981675520925860) (lf 1098987168514752562) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 974919) (lf 9371864807339775852568) (lf 738665109035188232))))) (node (node (node (node (node (lf 1130628) (lf 945830694041763848) (lf 1130628) (lf 1130628)) (node (lf 1499191) (lf 135247849668658) (lf 1499191) (lf 1499191)) (lf 16711753897) (lf 9297870667660967264284)) (node (node (lf 96217938911371) (lf 891790796242960398) (lf 96217938911371) (lf 96217938911371)) (lf 12819226783) (lf 68727732084845) (lf 9372080991117006307372)) (node (node (lf 120407194820747) (lf 108859839004692) (lf 120407194820747) (lf 120407194820747)) (lf 114912724033677) (lf 3162411) (lf 1157509776025010188)) (node (node (lf 12416524455) (lf 1107975676205809700) (lf 12416524455) (lf 12416524455)) (lf 5973385241) (lf 3482023) (lf 141298385125414))) (node (node (node (lf 110512261111941) (lf 882782497342128140) (lf 110512261111941) (lf 110512261111941)) (node (lf 8120639513) (lf 9076897071433748742214) (lf 8120639513) (lf 8120639513)) (lf 17114734767) (lf 8043744272225569259548)) (node (node (lf 79724190736521) (lf 945840589646282772) (lf 79724190736521) (lf 79724190736521)) (lf 9445588753034933305504) (lf 1056881) (lf 9372062982216054931510)) (node (node (lf 1302559) (lf 738675008532152346) (lf 1302559) (lf 1302559)) (lf 5436448785) (lf 3277113) (lf 141296774234126)) (node (node (lf 103915460010125) (lf 882796790993535014) (lf 103915460010125) (lf 103915460010125)) (lf 67626072694811) (lf 3375485) (lf 115459526115378))) (node (node (node (lf 42334217707533) (lf 76969169731596) (lf 42334217707533) (lf 42334217707533)) (lf 12752224443) (lf 1675407239156768852) (lf 9297996769550045495326)) (node (node (lf 3557007381) (lf 91264431472660) (lf 3557007381) (lf 3557007381)) (lf 1468220762757857351) (lf 3195149) (lf 9298140910026889052236)) (node (node (lf 1319071) (lf 882790193923768346) (lf 1319071) (lf 1319071)) (lf 14631469267) (lf 3293511) (lf 88521021210650)) (node (node (lf 11745419407) (lf 4966465578) (lf 11745419407) (lf 11745419407)) (lf 6376087631) (lf 9297870661063897497616) (lf 141300532723782))) (node (node (node (lf 6346382602072256233604) (lf 78068681179150) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 16980091061) (lf 139654621749430) (lf 9372080988917983051816)) (node (node (lf 10330573028833030774804) (lf 115454224252948) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 13490495625) (lf 3391773) (lf 9372081016405773746266)) (node (node (lf 3154452519) (lf 891797396802551834) (lf 3154452519) (lf 3154452519)) (lf 134154915848388) (lf 3318163) (lf 1157532867380150308)) (node (node (lf 3691421747) (lf 1108000964973576234) (lf 3691421747) (lf 3691421747)) (lf 106390194915959185433296928) (lf 9298086833846011674640) (lf 738665108095533064)))) (node (node (node (node (lf 11074117765) (lf 74771757154312) (lf 11074117765) (lf 11074117765)) (node (lf 12416639143) (lf 134148204101682) (lf 12416639143) (lf 12416639143)) (lf 136355549610152) (lf 6715398554930970476572)) (node (node (lf 783713206245908618) (lf 7748515294555805351950) (lf 783713206245908618) (lf 783713206245908618)) (lf 1564849) (lf 114852675792889672121417788) (lf 8043618184630142189620)) (node (node (lf 981886983952629915) (lf 115455969345556) (lf 981886983952629915) (lf 981886983952629915)) (lf 13758922892) (lf 3309867) (lf 141296639754252)) (node (node (lf 32438747504683) (lf 945846087204618276) (lf 32438747504683) (lf 32438747504683)) (lf 14564384981) (lf 3252619) (lf 141300398063658))) (node (node (node (lf 110512261243017) (lf 76973061865484) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622761) (lf 1108000964973789266) (lf 12416622761) (lf 12416622761)) (lf 1695919) (lf 9371927859933582409756)) (node (node (lf 7674566190327676371080) (lf 90163309215764) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 178125984563269) (lf 2105585) (lf 8855355991966666555450)) (node (node (lf 10551960966121102983182) (lf 747682203894595610) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 14027448521) (lf 3408193) (lf 108862456250388)) (node (node (lf 103365905588364) (lf 91266713272358) (lf 103365905588364) (lf 103365905588364)) (lf 14899962066) (lf 3359103) (lf 135250735710258))) (node (node (node (lf 1207006484530167821) (lf 891789696731332620) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 8389107771) (lf 138555110105300) (lf 9298086841542593069086)) (node (node (lf 46731190542357) (lf 1107976775717404692) (lf 46731190542357) (lf 46731190542357)) (lf 14362984647) (lf 3326221) (lf 9372062994310682837068)) (node (node (lf 1351717) (lf 84669643505690) (lf 1351717) (lf 1351717)) (lf 46734814781461) (lf 3244363) (lf 1157533966220705818)) (node (node (lf 7583703087) (lf 135247849472042) (lf 7583703087) (lf 7583703087)) (lf 8523603999) (lf 8043555114444149587984) (lf 17247977546))) (node (node (node (lf 7527046286980775231620) (lf 945833992576466958) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 4228341807) (lf 13872528070710259515480) (lf 8043618180232095678508)) (node (node (lf 1269787) (lf 8187691028) (lf 1269787) (lf 1269787)) (lf 181424653697099) (lf 3522845) (lf 17247862817)) (node (node (lf 12215189671) (lf 9002956948562189631514) (lf 12215189671) (lf 12215189671)) (lf 14564384979) (lf 3490145) (lf 141298250907684)) (node (node (lf 64324987412517) (lf 107759387836466) (lf 64324987412517) (lf 64324987412517)) (lf 1826977) (lf 8043483061248158040088) (lf 891787497707831304)))) (node (node (node (node (lf 1122313) (lf 1107960283043086344) (lf 1122313) (lf 1122313)) (node (lf 1107989974287311014) (lf 945863681135755332) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 68726792233005) (lf 8043618171436002656284)) (node (node (lf 1187857) (lf 9076743918260092289038) (lf 1187857) (lf 1187857)) (lf 1548465) (lf 2089087) (lf 9372080995515052818484)) (node (node (lf 15944730714125) (lf 134148204101652) (lf 15944730714125) (lf 15944730714125)) (lf 14027448519) (lf 3457325) (lf 141296640016396)) (node (node (lf 1417261) (lf 891802893421166628) (lf 1417261) (lf 1417261)) (lf 16711884953) (lf 3449251) (lf 141301337702442))) (node (node (node (lf 900812294652559497) (lf 7305649320498383061004) (lf 900812294652559497) (lf 900812294652559497)) (lf 67624193450035) (lf 1657395039200706608) (lf 6862972508620426952734)) (node (node (lf 221205) (lf 945846087204503572) (lf 221205) (lf 221205)) (lf 112713432342661) (lf 3449251) (lf 8855419042361449857082)) (node (node (lf 10671579279) (lf 747682207786909722) (lf 10671579279) (lf 10671579279)) (lf 14027399313) (lf 3522881) (lf 17247862804)) (node (node (lf 26941189349391) (lf 7748515307749944885286) (lf 26941189349391) (lf 26941189349391)) (lf 8389369947) (lf 6862873421732043227152) (lf 141300398391364))) (node (node (node (lf 112710479093899) (lf 1107962482066341900) (lf 112710479093899) (lf 112710479093899)) (lf 8389107757) (lf 1135043461982617780) (lf 9371927861033094037534)) (node (node (lf 14429905049) (lf 108856349114388) (lf 14429905049) (lf 14429905049)) (lf 40136939708425) (lf 3408145) (lf 9298140914424935563348)) (node (node (lf 99517413531813) (lf 7305793443383040573466) (lf 99517413531813) (lf 99517413531813)) (lf 64327135043605) (lf 3391821) (lf 1157540563290570778)) (node (node (lf 7583703081) (lf 108856617779242) (lf 7583703081) (lf 7583703081)) (lf 14967070879) (lf 7527109330774125920272) (lf 1157560358258262098))) (node (node (node (lf 43432789811215) (lf 738668407570071566) (lf 43432789811215) (lf 43432789811215)) (lf 4228309023) (lf 9445854497302812229816) (lf 9298077842039919706156)) (node (node (lf 3959660571) (lf 107759387836436) (lf 3959660571) (lf 3959660571)) (lf 44535388921925) (lf 3178789) (lf 891801246032773128)) (node (node (lf 10920688686960707141640) (lf 1107970178916728858) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14967038163) (lf 3244397) (lf 141298251022372)) (node (node (lf 134702591025317) (lf 108856617779250) (lf 134702591025317) (lf 134702591025317)) (lf 2105553) (lf 7527046284777389129752) (lf 1098953083653881864)))) (node (node (node (node (lf 1188989886728896521) (lf 738667307118788620) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3825639449) (lf 945864780647383110) (lf 3825639449) (lf 3825639449)) (lf 1639378441399271468) (lf 9371783744745506291740)) (node (node (lf 26939175837705) (lf 747682203089190932) (lf 26939175837705) (lf 26939175837705)) (lf 2105529) (lf 2105473) (lf 9371864823832450269238)) (node (node (lf 103914386186381) (lf 6125057707475405668378) (lf 103914386186381) (lf 103914386186381)) (lf 14966972559) (lf 3309875) (lf 141296773791758)) (node (node (lf 59926403915789) (lf 1107975676206350372) (lf 59926403915789) (lf 59926403915789)) (lf 52232909840411) (lf 3187075) (lf 141303753916458))) (node (node (node (lf 84671925944459) (lf 7305658327697637818380) (lf 84671925944459) (lf 84671925944459)) (lf 67623924949019) (lf 2007157) (lf 7600896314765679738910)) (node (node (lf 679963) (lf 91262283989012) (lf 679963) (lf 679963)) (lf 112163609419908) (lf 3383707) (lf 9372026955618059157562)) (node (node (lf 270367) (lf 891797393312661530) (lf 270367) (lf 270367)) (lf 120410953392339) (lf 3227973) (lf 747686059164614682)) (node (node (lf 97318524477583) (lf 945847189400862758) (lf 97318524477583) (lf 97318524477583)) (lf 8389369933) (lf 8043483056850111528976) (lf 141300532330566))) (node (node (node (lf 112711552868493) (lf 9076743917160580661260) (lf 112711552868493) (lf 112711552868493)) (lf 12685107357) (lf 140204444672215) (lf 9372080983420424912926)) (node (node (lf 117659959279768) (lf 135247849406484) (lf 117659959279768) (lf 117659959279768)) (lf 14027399367) (lf 3408153) (lf 9298276023513268551766)) (node (node (lf 94569275629700) (lf 7748524308352129875994) (lf 94569275629700) (lf 94569275629700)) (lf 134704738771155) (lf 3490133) (lf 88521021800474)) (node (node (lf 11879686313) (lf 115454224449578) (lf 11879686313) (lf 11879686313)) (lf 778333) (lf 9371783738148436525072) (lf 17247977580))) (node (node (node (lf 1216014783430770703) (lf 78068681359374) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 12819325103) (lf 69827243499579) (lf 9371873825534146887724)) (node (node (lf 6107160603) (lf 945864778902454292) (lf 6107160603) (lf 6107160603)) (lf 59928551710733) (lf 3326245) (lf 1157559253780561928)) (node (node (lf 101716168335525) (lf 90163309264932) (lf 101716168335525) (lf 101716168335525)) (lf 16577650887) (lf 3375473) (lf 91268122558502)) (node (node (lf 134153036562613) (lf 1107994367903711282) (lf 134153036562613) (lf 134153036562613)) (lf 974887) (lf 9372026936926361485336) (lf 9002749773083725561864))))) (node (node (node (node (node (lf 9463472261) (lf 1098953083654062088) (lf 9463472261) (lf 9463472261)) (node (lf 65424633258023) (lf 115455969345586) (lf 65424633258023) (lf 65424633258023)) (lf 16644964552) (lf 9371657643955939688476)) (node (node (lf 113810124955787) (lf 78070292037646) (lf 113810124955787) (lf 113810124955787)) (lf 516145) (lf 68727732019293) (lf 8043618181331607306286)) (node (node (lf 120409073868939) (lf 115454224449556) (lf 120409073868939) (lf 120409073868939)) (lf 13960323268) (lf 3195179) (lf 738678858970333196)) (node (node (lf 11342766217) (lf 882795691481907236) (lf 11342766217) (lf 11342766217)) (lf 8120901705) (lf 3506545) (lf 1157559255793827878))) (node (node (node (lf 92919001391241) (lf 891789696731086860) (lf 92919001391241) (lf 92919001391241)) (node (lf 94300641405253634983526424) (lf 1107994368172539974) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 16174932143) (lf 8855419025868775440412)) (node (node (lf 114908697059469) (lf 1107970178647539732) (lf 114908697059469) (lf 114908697059469)) (lf 1613893) (lf 2105599) (lf 9372080996614564446262)) (node (node (lf 34636696870927) (lf 9076536759274302636058) (lf 34636696870927) (lf 34636696870927)) (lf 5436416017) (lf 3309881) (lf 141296774512654)) (node (node (lf 846773498580074636) (lf 891803990382493734) (lf 846773498580074636) (lf 846773498580074636)) (lf 67626072629275) (lf 3391869) (lf 141301337702450))) (node (node (node (lf 42334217805837) (lf 891789696731267084) (lf 42334217805837) (lf 42334217805837)) (lf 104466222637210) (lf 139104933028053) (lf 9371783745845017919518)) (node (node (lf 5704491029) (lf 945847186716147732) (lf 5704491029) (lf 5704491029)) (lf 118211393167559) (lf 3244301) (lf 9298239989218691383372)) (node (node (lf 1319069) (lf 891797393312727066) (lf 1319069) (lf 1319069)) (lf 14631485651) (lf 3539273) (lf 141297579343898)) (node (node (lf 855780697969049742) (lf 115454224252970) (lf 855780697969049742) (lf 855780697969049742)) (lf 6376087583) (lf 6641602564839673528336) (lf 17247862858))) (node (node (node (lf 7526974222789667537028) (lf 882783596853755918) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12684992669) (lf 136356019486902) (lf 7822230229749414133804)) (node (node (lf 10330573028833030774792) (lf 7248166932) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 14027399305) (lf 3440925) (lf 9372063014101892137072)) (node (node (lf 1324087980348211239) (lf 945840589646675994) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 1761367) (lf 3375457) (lf 1157533966891794468)) (node (node (lf 1378133375436881971) (lf 891820483057057842) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 1827033) (lf 9372026932528314974224) (lf 747672307484491784)))) (node (node (node (node (lf 13221601413) (lf 945830694041829384) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669479) (lf 135247849947186) (lf 135802102669479) (lf 135802102669479)) (lf 68727060930637) (lf 9371765730346996776988)) (node (node (lf 927828394321764490) (lf 945833992576909326) (lf 927828394321764490) (lf 927828394321764490)) (lf 1564833) (lf 114852675792886373586534460) (lf 9371864822732938641460)) (node (node (lf 981886983818403978) (lf 1098993765584617492) (lf 981886983818403978) (lf 981886983818403978)) (lf 114362968211596) (lf 3326251) (lf 882794047046451212)) (node (node (lf 163830319906859) (lf 90167201644580) (lf 163830319906859) (lf 163830319906859)) (lf 14564384969) (lf 3375481) (lf 108862456250410))) (node (node (node (lf 756688309946753156) (lf 1107962482066096140) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16711622809) (lf 135248118464620) (lf 16711622809) (lf 16711622809)) (lf 17114456239) (lf 9372026939125384740892)) (node (node (lf 7674638256168252850316) (lf 882795691481792532) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 178126521434181) (lf 3187075) (lf 9298077849736501100602)) (node (node (lf 10551960982613844549658) (lf 7231871359099246788634) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 14027448465) (lf 3440961) (lf 17247584276)) (node (node (lf 103365704188044) (lf 1098969576328544294) (lf 103365704188044) (lf 103365704188044)) (lf 122060489244826) (lf 3383707) (lf 17247977522))) (node (node (node (lf 95117487743115) (lf 76970780409868) (lf 95117487743115) (lf 95117487743115)) (lf 4094074909) (lf 138555110105268) (lf 8855419026968287068190)) (node (node (lf 46732801155093) (lf 91267652698132) (lf 46732801155093) (lf 46732801155093)) (lf 1646665) (lf 3211535) (lf 9372081008709192351820)) (node (node (lf 160531650773029) (lf 1098962979258777626) (lf 160531650773029) (lf 160531650773029)) (lf 64327135158293) (lf 3260747) (lf 88521021407258)) (node (node (lf 3288702993) (lf 8187691050) (lf 3288702993) (lf 3288702993)) (lf 14967070935) (lf 9297933711458680799248) (lf 141301337915474))) (node (node (node (lf 7527046286980976582788) (lf 78072573493262) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 4228341791) (lf 13872528070710259286072) (lf 8043699245025388494892)) (node (node (lf 2080612379) (lf 891820483057057812) (lf 2080612379) (lf 2080612379)) (lf 181425459003467) (lf 3359007) (lf 10805583994)) (node (node (lf 12215238823) (lf 9076743924857162055706) (lf 12215238823) (lf 12215238823)) (lf 14564384967) (lf 3514795) (lf 1157559255659610148)) (node (node (lf 64324987412501) (lf 1098986069003108402) (lf 64324987412501) (lf 64324987412501)) (lf 1777873) (lf 6862900447727854010392) (lf 74771756908552)))) (node (node (node (node (lf 22541666230281) (lf 945830694042025992) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655833) (lf 9076743947946906239044) (lf 3825655833) (lf 3825655833)) (lf 1639378441600868428) (lf 8855274910680699322396)) (node (node (lf 9346855575561) (lf 1107963581578444814) (lf 9346855575561) (lf 9346855575561)) (lf 1548449) (lf 115457138711704186634616894) (lf 8043618185729653817398)) (node (node (lf 85837127663781805736280084) (lf 135247849947156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 14027448463) (lf 3506477) (lf 1157540562351046668)) (node (node (lf 24741897609229) (lf 9002902910864219226148) (lf 24741897609229) (lf 24741897609229)) (lf 1794139) (lf 3473785) (lf 10805411882))) (node (node (node (lf 9597722763) (lf 9076536751577721241612) (lf 9597722763) (lf 9597722763)) (lf 67624193450011) (lf 1657395039200477232) (lf 8043564129339985739806)) (node (node (lf 417813) (lf 90167201529876) (lf 417813) (lf 417813)) (lf 117111478853765) (lf 3482023) (lf 9150566947541339553850)) (node (node (lf 14966579343) (lf 9076545766473557393434) (lf 14966579343) (lf 14966579343)) (lf 16174948497) (lf 3547567) (lf 141303619682324)) (node (node (lf 25841409253391) (lf 891803992932794406) (lf 25841409253391) (lf 25841409253391)) (lf 6241869853) (lf 6346382602065745772560) (lf 1157559257807093828))) (node (node (node (lf 86321394720901) (lf 7748524300655548481548) (lf 86321394720901) (lf 86321394720901)) (lf 8389107741) (lf 2023543) (lf 9298239963929923944478)) (node (node (lf 14429905055) (lf 4966400020) (lf 14429905055) (lf 14429905055)) (lf 12101460473106039078920) (lf 3440913) (lf 9372026969911710318676)) (node (node (lf 99517145063557) (lf 7748515301152875118618) (lf 99517145063557) (lf 99517145063557)) (lf 102762974726248130400632852) (lf 3490125) (lf 88521021685786)) (node (node (lf 7583703057) (lf 108858899480618) (lf 7583703057) (lf 7583703057)) (lf 14967038159) (lf 7822257235954015617040) (lf 141301338030162))) (node (node (node (lf 43433863553039) (lf 7748371179367729233934) (lf 43433863553039) (lf 43433863553039)) (lf 4228243487) (lf 69827377979483) (lf 9371864818334892130348)) (node (node (lf 6107144219) (lf 1107993268392067092) (lf 6107144219) (lf 6107144219)) (lf 51132458688581) (lf 3195173) (lf 141296371580936)) (node (node (lf 10920724719606218145800) (lf 747687700915863588) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 135804116164807) (lf 3309933) (lf 91270269976614)) (node (node (lf 134702859460773) (lf 945864778902454322) (lf 134702859460773) (lf 134702859460773)) (lf 1712289) (lf 9371765728147973521432) (lf 1107960283042840584)))) (node (node (node (node (lf 1188989886728962057) (lf 747674506507747340) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8120639541) (lf 9002956972751445442630) (lf 8120639541) (lf 8120639541)) (lf 2089201) (lf 9371864809538799108124)) (node (node (lf 82209907429036952849072140) (lf 84665750994964) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1450145) (lf 1056895) (lf 9371900852629469298742)) (node (node (lf 103364831715482) (lf 738675004639838234) (lf 103364831715482) (lf 103364831715482)) (lf 999913480378695822) (lf 3391797) (lf 725164211931660302)) (node (node (lf 90671650296583557193433100) (lf 91262820892710) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 67626341195803) (lf 3219847) (lf 17247977514))) (node (node (node (lf 1155085) (lf 7748380185467472363532) (lf 1155085) (lf 1155085)) (lf 67623924883483) (lf 68727597867093) (lf 8043618172535514284062)) (node (node (lf 679987) (lf 91262820859924) (lf 679987) (lf 679987)) (lf 116561655931012) (lf 3211529) (lf 9372026963314640552008)) (node (node (lf 270365) (lf 945840589646413850) (lf 270365) (lf 270365)) (lf 119861130461395) (lf 3293509) (lf 1157516374034399258)) (node (node (lf 11879702695) (lf 1107976775986495526) (lf 11879702695) (lf 11879702695)) (lf 6241755165) (lf 9371648630159615164432) (lf 141300532609094))) (node (node (node (lf 95118293049477) (lf 738668406630416398) (lf 95118293049477) (lf 95118293049477)) (lf 16980091067) (lf 140204444672183) (lf 9371765736944066543656)) (node (node (lf 14362787992) (lf 107756703334420) (lf 14362787992) (lf 14362787992)) (lf 14564270279) (lf 3424537) (lf 9298239996915272777818)) (node (node (lf 98967322140804) (lf 891797395863027738) (lf 98967322140804) (lf 98967322140804)) (lf 134704470319301) (lf 3539285) (lf 141297579933722)) (node (node (lf 11879686289) (lf 134148203823146) (lf 11879686289) (lf 11879686289)) (lf 778329) (lf 7600977371862391160848) (lf 141303753949302))) (node (node (node (lf 96216999387275) (lf 945833992576647182) (lf 96216999387275) (lf 96216999387275)) (lf 12819325087) (lf 1702429936701104218) (lf 9371900847131911159852)) (node (node (lf 50031738740763) (lf 108858899480596) (lf 50031738740763) (lf 50031738740763)) (lf 59928551661581) (lf 3211559) (lf 1157560353292206088)) (node (node (lf 92919941079177) (lf 891802890870800420) (lf 92919941079177) (lf 92919941079177)) (lf 5973401685) (lf 3408241) (lf 1157532867514368038)) (node (node (lf 134152768102564) (lf 108859839004722) (lf 134152768102564) (lf 134152768102564)) (lf 581671) (lf 9372080980121890029592) (lf 9076536749378697986056))))) (node (node (node (node (node (lf 11074084997) (lf 882780298319118344) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544570728498) (lf 1098993765584617522) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 16644964520) (lf 7527046286976412385308)) (node (node (lf 113811198697611) (lf 945833992576712718) (lf 113811198697611) (lf 113811198697611)) (lf 96718788214909369626001440) (lf 68727329366077) (lf 9298077843139431333934)) (node (node (lf 837756402579759242) (lf 7248363540) (lf 837756402579759242) (lf 837756402579759242)) (lf 114362968211596) (lf 3244331) (lf 1157515273583230988)) (node (node (lf 11342749833) (lf 891802890870865956) (lf 11342749833) (lf 11342749833)) (lf 5973286937) (lf 3539313) (lf 141298385240102))) (node (node (node (lf 110511187435657) (lf 76970780164108) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639157) (lf 115455969345610) (lf 12416639157) (lf 12416639157)) (lf 2089167) (lf 9150566931048665137180)) (node (node (lf 114908697059465) (lf 747687700647411732) (lf 114908697059465) (lf 114908697059465)) (lf 46734412161093) (lf 2105597) (lf 8043681238323460374586)) (node (node (lf 52228882915343) (lf 738675009471676442) (lf 52228882915343) (lf 52228882915343)) (lf 7583965201) (lf 3359035) (lf 141296774627342)) (node (node (lf 103365905588388) (lf 91264431570982) (lf 103365905588388) (lf 103365905588388)) (lf 104576584825608357357961242) (lf 3416479) (lf 17247862834))) (node (node (node (lf 1206988891270283277) (lf 945832893065019404) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 4094124085) (lf 139104933028021) (lf 9371864810638310735902)) (node (node (lf 5704687637) (lf 91266713174036) (lf 5704687637) (lf 5704687637)) (lf 13826064583) (lf 3260685) (lf 9372026965513663807564)) (node (node (lf 1319065) (lf 84667361804314) (lf 1319065) (lf 1319065)) (lf 1744981) (lf 3162443) (lf 882794047985975322)) (node (node (lf 3288719405) (lf 7248166954) (lf 3288719405) (lf 3288719405)) (lf 6376054815) (lf 6862963493724590800912) (lf 141303619682378))) (node (node (node (lf 7527046280383705464964) (lf 891790796242714638) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 16980091053) (lf 139654554370230) (lf 9371765739143089799212)) (node (node (lf 84628054252200188107194376) (lf 134148203626516) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 7969930299079227113608) (lf 3473693) (lf 9372081028500401651824)) (node (node (lf 100617059377319) (lf 1107970178647932954) (lf 100617059377319) (lf 100617059377319)) (lf 12618104422856315822162) (lf 3408225) (lf 141298250629156)) (node (node (lf 1482805) (lf 107757106135090) (lf 1482805) (lf 1482805)) (lf 1827025) (lf 9372080975723843518480) (lf 74769609424904)))) (node (node (node (node (lf 13221798021) (lf 74774038855688) (lf 13221798021) (lf 13221798021)) (node (lf 12819292327) (lf 135248118464562) (lf 12819292327) (lf 12819292327)) (lf 68727060930605) (lf 7527109337371195686940)) (node (node (lf 927837191354318991) (lf 1107963581578166286) (lf 927837191354318991) (lf 927837191354318991)) (lf 2105535) (lf 17181941948) (lf 9298140896832749518900)) (node (node (lf 981886983952621706) (lf 1108000964973576212) (lf 981886983952621706) (lf 981886983952621706)) (lf 1695823) (lf 3375405) (lf 1157532865769537548)) (node (node (lf 163831125213227) (lf 1107975676205875236) (lf 163831125213227) (lf 163831125213227)) (lf 14564368585) (lf 3408249) (lf 141300532297770))) (node (node (node (lf 900812294115631236) (lf 6125057699778824273932) (lf 900812294115631236) (lf 900812294115631236)) (lf 1531963) (lf 139654084542638) (lf 9372080982320913285148)) (node (node (lf 7674638256168252850312) (lf 891802890870751252) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 178126521466949) (lf 3350935) (lf 8043708259921224646714)) (node (node (lf 86441664369572614550798350) (lf 747682205505208346) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 14027432137) (lf 3473729) (lf 115459526115348)) (node (node (lf 846773498580074636) (lf 1107976775717503014) (lf 846773498580074636) (lf 846773498580074636)) (lf 14899962010) (lf 3506559) (lf 141300398112836))) (node (node (node (lf 112709673787531) (lf 945832893065084940) (lf 112709673787531) (lf 112709673787531)) (lf 8389107765) (lf 136355885252788) (lf 9150566932148176764958)) (node (node (lf 12282224793) (lf 3355787284) (lf 12282224793) (lf 12282224793)) (lf 44535120453701) (lf 3293455) (lf 9372026966613175435342)) (node (node (lf 160532187643941) (lf 1107970178647736346) (lf 160532187643941) (lf 160532187643941)) (lf 64327403610181) (lf 3293515) (lf 141297579540506)) (node (node (lf 7583703085) (lf 891820483057057834) (lf 7583703085) (lf 7583703085)) (lf 14967070927) (lf 9371720687753653223440) (lf 1108000964973576225))) (node (node (node (lf 1171471) (lf 1107963581577723918) (lf 1171471) (lf 1171471)) (lf 8523341883) (lf 13872528070710125068344) (lf 8855355984270085161004)) (node (node (lf 32437673631771) (lf 107757106135060) (lf 32437673631771) (lf 32437673631771)) (lf 181425459019851) (lf 3408159) (lf 1157502079175065608)) (node (node (lf 1384489) (lf 945840592331096090) (lf 1384489) (lf 1384489)) (lf 122609976631495) (lf 3539297) (lf 1157560355171254308)) (node (node (lf 64324987297813) (lf 1107993268392067122) (lf 64324987297813) (lf 64324987297813)) (lf 2105561) (lf 8043492068447412797464) (lf 945830694041583624)))) (node (node (node (node (lf 40133852274697) (lf 945830696726446088) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639543) (lf 945864778902487110) (lf 8120639543) (lf 8120639543)) (lf 1639378441600868396) (lf 9150422815860589019164)) (node (node (lf 26939175854093) (lf 9076897040647423164430) (lf 26939175854093) (lf 26939175854093)) (lf 2105533) (lf 14093889002893577273406) (lf 9297996782744185028662)) (node (node (lf 85837127663781805736280076) (lf 1108019656671526932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 14966972615) (lf 3359023) (lf 141296640294924)) (node (node (lf 59926403964965) (lf 1107975676206071844) (lf 59926403964965) (lf 59926403964965)) (lf 67626206978075) (lf 3506553) (lf 17247862826))) (node (node (node (lf 10403029131) (lf 747674506776330252) (lf 10403029131) (lf 10403029131)) (lf 32439015923739) (lf 13577380161132188794928) (lf 9297942726354516951070)) (node (node (lf 679957) (lf 1107975676205760532) (lf 679957) (lf 679957)) (lf 117111747289221) (lf 3514795) (lf 9298140900131284402234)) (node (node (lf 8191210140627843104910) (lf 747682208726433818) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1728595) (lf 3178821) (lf 135250735710228)) (node (node (lf 34637770743823) (lf 891803993872318502) (lf 34637770743823) (lf 34637770743823)) (lf 8389369941) (lf 6862891436130552741904) (lf 1157560357318737988))) (node (node (node (lf 95118293082253) (lf 891789699281633292) (lf 95118293082253) (lf 95118293082253)) (lf 12685107381) (lf 8523817079) (lf 9372026940224896368670)) (node (node (lf 12215107736) (lf 115454224187412) (lf 12215107736) (lf 12215107736)) (lf 13490512069) (lf 3490065) (lf 9372081013107238862932)) (node (node (lf 99517413499013) (lf 9076680874462378754074) (lf 99517413499013) (lf 99517413499013)) (lf 102762974726248130400518164) (lf 3391829) (lf 141297579819034)) (node (node (lf 11879702701) (lf 1107994367903711274) (lf 11879702701) (lf 11879702701)) (lf 17114587351) (lf 8043618164838932889616) (lf 141303619682412))) (node (node (node (lf 1216014782356914191) (lf 747675606824828942) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 8523341855) (lf 69827377979451) (lf 8855364991469339918380)) (node (node (lf 50031738724379) (lf 107760327360532) (lf 50031738724379) (lf 50031738724379)) (lf 59928551710789) (lf 3227941) (lf 1157540562082611208)) (node (node (lf 10920724719606218129416) (lf 747687701452734500) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 14430134471) (lf 3342701) (lf 141298384584742)) (node (node (lf 103366442524836) (lf 108858899480626) (lf 103366442524836) (lf 103366442524836)) (lf 1153043564894748832) (lf 8043618169236979400728) (lf 693629112224530440)))) (node (node (node (node (lf 84122371432581) (lf 76968632680460) (lf 84122371432581) (lf 84122371432581)) (node (lf 3825541145) (lf 945864781586907206) (lf 3825541145) (lf 3825541145)) (lf 1974447) (lf 8043708243428550230044)) (node (node (lf 82209907429036952849072136) (lf 882790193923571732) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 2105521) (lf 1056893) (lf 9298140897932261146678)) (node (node (lf 846764701413228684) (lf 7305649328194964455450) (lf 846764701413228684) (lf 846764701413228684)) (lf 5436465169) (lf 3424565) (lf 1157515273717448718)) (node (node (lf 90673421238059478307602444) (lf 945847186716180518) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 67626072694859) (lf 3277179) (lf 141300398063666))) (node (node (node (lf 24740957921293) (lf 747674511205515276) (lf 24740957921293) (lf 24740957921293)) (lf 94905178124558541550665754) (lf 68727597867061) (lf 8855274911780210950174)) (node (node (lf 1946361877) (lf 882796790993436692) (lf 1946361877) (lf 1946361877)) (lf 116561924366468) (lf 3293449) (lf 9372081006510169096264)) (node (node (lf 270361) (lf 1098962979258712090) (lf 270361) (lf 270361)) (lf 119861130461395) (lf 3342661) (lf 88521021145114)) (node (node (lf 105015105872015) (lf 107756703334442) (lf 105015105872015) (lf 105015105872015)) (lf 8389369885) (lf 6862900443329807499280) (lf 1157559257941311558))) (node (node (node (lf 112710479093893) (lf 747675606019375118) (lf 112710479093893) (lf 112710479093893)) (lf 12685058221) (lf 140204310192311) (lf 8043618178033072422952)) (node (node (lf 14362787998) (lf 108856349179924) (lf 14362787998) (lf 14362787998)) (lf 13490512009) (lf 3490073) (lf 9372026973210245202010)) (node (node (lf 98967590576260) (lf 9002902905366661087258) (lf 98967590576260) (lf 98967590576260)) (lf 1098997070630109380) (lf 3359063) (lf 1157516374705487908)) (node (node (lf 11879653521) (lf 135247849668650) (lf 11879653521) (lf 11879653521)) (lf 761937) (lf 8043699229632225706000) (lf 630578717978099720))) (node (node (node (lf 113809185431691) (lf 1107963581577904142) (lf 113809185431691) (lf 113809185431691)) (lf 12819292335) (lf 1702428837122097210) (lf 9298140892434703007788)) (node (node (lf 6107389979) (lf 1098987168514752532) (lf 6107389979) (lf 6107389979)) (lf 100344237589254090412032012) (lf 3424553) (lf 141296639574028)) (node (node (lf 11342766245) (lf 90164919877668) (lf 11342766245) (lf 11342766245)) (lf 8120901719) (lf 3441009) (lf 141298384846886)) (node (node (lf 134153036538020) (lf 115454224449586) (lf 134153036538020) (lf 134153036538020)) (lf 16712081609) (lf 6862900449926877265948) (lf 747672308289945608))))))
set_option maxRecDepth 524288 in
private def p16523 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbdc3e4451d88221a0a209c4ab094a104a272c4ab0952102a209c40d08261a0221bc4ab09520fcc1f782e70809015e02b84a509561b1c25386cd09ca103c21b86748a2710fc525450f82de2a32272c7a700ae1dac25284e50d1a07a439944e585360a5c0fb44b585c60aea1edc4ab0952061420341f1897213620e7c29f00ae129425386cd09561b1c14b81af0cea103c5414057951a12a425580570809067e25484a70899015e2fa803d0296129425386cd09561b1c02b8013005217840a081d5064e028426984b10a22073c34681530cea103c129819e839f129402b802b0bf200a42f084a90d96129c366843f03e1015e2fa800b094a12a436584a70d9a0a8414b8057087e1a340a9824f00d70fcc150829f00da01ac01a80ae80af17d4005803d029612a425286cb094e1b341f983ef05420a7c14d851d0bc202bc01a80570c3a01ac1df825502a61a3410e81cf0192199a0e7c13d09c9015e1f9829f054202bc03785f5007a052c25284a70d9a12ac363849b052e015c33a81cf081e094c375819f0a1e144c25d84b509da16a408e848d01d60f6c09581330c8d14762fa800b05420a5c049851d02a601b4033860d806e047228ec4a507de0a8414d868d0cce07c625285f500160a8414b81f101921874127c70f023907c625484a50d960e2410e84a70d9a093c0a0814b03e21474258860c8d370fcc150829f005202c22fac4a5095212ac1508297024218742fa84068ccf03a42fc45f5894a17d434684a70d9a12ac36383f305420a7c0a98155030e19d405881110bc1197625584a902fe101a2fac4a9094a1b2c25386cd03ce10fc2fa844d0fad17d614b829f094a12ac36384a70d9a103c0d586748ba30aac544814c8a03138c2d384da89ab12d42c044b3809a000a21bc29f052e069a088c1110326103c01f806d0e2d10ce25584a9080e00ac202430189721402030ca85094a12a435184ab0d42129c35280610d361034180869d087a112c3eb43bb8952129c14d829708a60afc00781f686030fcc219801309aa0a9425284ab0d42018434d8321094e1a9420683bb09360a8414f84b3007a0c042a984b10afa10dc0ea85d10a1a02ba259c4a500c21a6c219801307e60a8414f80b10966174226ac43300260fbc1f982e705420a6c074836106ee0372030c06109aa1f5c2fa84a9094e112a2fac3f305620c1226ac4a509521a8c25386a507de10ec21e869d05620d8a030c3f3060a129425586a1094e1a94207866709aa10cc00984a90d46126c1f782a105360a5c15282b10d3a10f41c083b708de163c258855706ae03a42fa80cb00c112ce25284ab0d42129c352840d053e0a5c38b8043150110ce25284ab0d42129c35283f30866103434d84d509662a5c18244d5894a12a435183ef05420a6c1118a9f01d217d2259c4a509521a8c34e8381094e1a9421e84ab0d4210cc206869b081e199c24d829f052e11bc2c884b309aa1be454886fb0ba20754229865d150e06ba37cc4a509521a8c34e8381094e1a9421e849b08de164425984d509561a84219840d0d36103c33383f315321974171830c8cbb00f402d85d102822a52219c4a509521a8c25586a1094e1a9424d86f9153210cc2bf84b30b222a7c32e869d087a0e04237465d894a12a435186f9153e0b7c25586a1153210cc2bf84b309fe1ef454e83890bea00ac32e83fd02e92a7e11082230cba00ac2fa4a9d8df20b8c25284ab0d422a64219857f0966164425486a309360fbc54dc46f08760d8a219c4a509561a8424d84329533074c0ea865d0052174254bc4a509561a8425386a505621a6c20682e30df12a5619380a08c1b136c07140618c1a01840904a938b4e1692548c3f305420a7c02d80b0951f2a2c1574a8d895212ac2034a8b8a7e13ec0a84a8989f214f62b1853c950f054c2034a85895212ac20247a98eda1ea439a4a838f2e1c5c0ca876a8f5307a43d44a818356199a53fc039021d29f63e680bd0f4d29ee0998108948f0be45234a798072000a13ec1ef02a1040613e8101026d076e0ed8153031129de250837f07820f8a536c32f14d929d61f4831c94e70a3c1f481368b5700dc033449587c612542d5856494e3051412d8279054529be0eb81aa94db0ac4173470f806e000a386c70d0e1e0a8a535c2b1060d29a6295828694cf05b40c44a65897215ba2b5c4b30b21155625b856b07c514561dd8413033e0c0428a856d0aa916ae2d685aa8eef076c12f81530e0b1c1c38282a28ee3076c12f81530349147e3b887730545139608c81f109ca164c28f47758eea1ddc1514a4385d6290c0c745a18ac61682293c5ad0a4d298e2d384e294c3128c21a82870b02160c2974417893e128c20b455f8b5a157a52fc5030ae3166c2b84a5d94860bb2256c503095a15c420d45438ac6150a52dc1b50321143601a8a4c895f12bc2864a598a1a0aac257853e94af0bbc52aca43032113362ce84cc8a97162c2a544fb895e13ea529c19714a30544527c4f30a05293600680029497033439a44f38b3613ca260c59b098114662bc8518949329041774a4785da291651d82aa9487142c520c5630a9d28fe17b8a3d85da0abc51dc5470a6f166c29b4a39895212941ba8460946f044c0254a35806a000a519c2f7055d15062ce85408a0f162c2834a3183320bec3364a2f86ee0d1227ec59d09f9) (q (ReplayFast.packedGroup 6 0x6ac080c1010b7a01142e741018082010c304404d87e6000425584a9009a29ac202404d87e60c1c16b82bc804b12ac25282a1052e013401281210c5903462098716819f1d3c17d8702812f01cc3924083852e0a7c0d2805708262a0a012c025009a12ac252829f05360a5c14781af0d02020c04b8705032e1c2a04bc083094a12ac0268297053e00940d786810332066c3b04083894a12ac0268297053e00940d78a830d01009604b8083000e00942588557094e129425586e7077e013425486e507e60a7c14b80cf061a0a9415886d5087a0e041ab80cb0bf600ac0d5815a819f12ac25284a70dce12a4372829b052e1a7401284b100ae169425384a509561b9c12a83bf009a126c14f8297091a06ac209409987e60a7c14b81ab0612104c02b40978106061c27240838956129401284b1012e1b5427180cf0106129425582a105360fbc07485fb01921a441f9829f009a02c42f286bd09ca02640a9803f0d01033e25284ab07e60a7c150804d0162179425386e7077e04f408c8041039e0c3415886bd094a12ac1f9829f0542013405885e507de0a6c07486f1002e17ea04bc4a509560fcc14f82a1009a02c42f2855709c6129c37383bf027a12a4372843d0702025c08c835700820a9418681ce812f12ac25283ef05420a6c06580968133129425583f3053e0a8402680b10bca0fbc14d86ef002e025e07485fa8107129425583f3053e0a8402680b10bca0094258855309c6129c3738255077e04f41f48083054a0ac402b80410646045c17f80eb0e320ebc27640838cba0fcc1f782e707de0a8414d80e906c20ddc2f080dc804b129c25284ab0dce095409e804d09521b9424d83f307de0a8414f84db0b1e025c34880250bf60e2411180e501c6004c06580b10daa179400a80170cc21af4041814b02a61a0401f8a9b039a0a94158805706461452041c49b05360a5c0674025809a129425484ab07e60a8414f80830bca02c401280270815020e25284a909561b9404c86d9012e1a440988083044203443304083894a12ac04b869101321b64295813d094e129425586e704aa126c2c784a90dca0dfc09882870ace0fbc150829b052e03a40688083000e033e100843b08dd020e150829b07de03a4049802f0006129425484ab0dca0dfc25386e7077e04f4026849b07e60fa40418657078e09d41f1868906460c7c0e786cf0cea021c16c831c810712ac25283e90542033c030826904e21aec344808302010346150829b07de03a400984a5095212ac372837f0ace134c25386e7077e04f424d802b00421af419283e314ee027c1e386df00de195c0818a7281331294255852b094e1b9c12a813d09521b9424d80d101a6195c030821704e60a1c25284ab012e1a4425483ef05420a6c074809902621794012840a8263013425584a503a2073433087710d01026625584a5004e00ac2f281d10cc1025e29584ef09b6129c25284ab0dce095409e804d09521b9424d83f305420a7c10e84bb0bf610fc1ee837f0db20344069865700c209cc143813100de02b42f280990956129414280970262034432b4099894a12ac25486e5087e0e1435e837f0db20f7426d84bb0bf6087429584ef094e1b9c12a813d009a126c06880d30cae018413982870262074404c866100561bba21fc4a5095612a4372821d094e1b9c21f858f093611ba25dc21d027a0e2406480e2809b129c25284ab0dce12a4372803d097617ec09f838904460134348850105420a5c08e85130e1d013625584a9009a101a129c13f0bf1013625284ab0d1a12ec14d829703ee052c0a98681009a035a0e3c4a9094a118a0cec4a9094e0d74225404d894e129425586e704a6144c3468657009a12a437284bb0bf6088c09f803d09360a5c14781670d1209d40e382870a5612c4288819d03161aec38782408a27129425584bb0bf60a6c14b800b001a144c0fb819e8a27129c25284ab0dce12a437283ef05360a5c289468d8bea12ac25284a70dce12a4372829b052e000c00581f70d2210fc0cf87a88ac315843df45018c5a0efc06481190a02038a306c52d050d17d615080350be90136350800309561294150829f051e00d401b868d038a29cc344865700e21794027804d00ae104c3cb860d0f051a8625584a9053e0a6c00580050312101a289c36304021b5428986908d1b129c25284ab0dce0fa414b828f006a00dc12283af0e4e1aec23c86de8c1b12ac252829f051e01bc0da81c50d11156e25584a507e629d421744ed874a1b7a25bc4b70ab512ee346803d095612941508297051e000c01a80370c1a29cc31686570d4a018406986d9078e1a8c25384a509561b9c12a83bf027a0a5c147811709c212ec276812d04da1a82352c4a7094a12ac3738255077e04f41f482730d4a045c27084bb09da04b41e283af0dbd1a9625284ab052e0a3c35145218b5a1482351c0ef0d43090435d469d887610fc0fd86908d1b0fbc150829b000a03a2306c2a1052e183233ac3f3060d199e2cb86478ada137a2b0c6fb05a61ed208cc2550231137626e85930ad112e625c85608c3b16b427641038206000a153c4a7094a1b5c1f983ef0f660a9c35f82e70f7a0f6c1fe87828bf3039c28081188a3b12a4252851c8beb00dc53945e18952129414d828f042614761bd8460882712ac25384a50826147437345a98f6e) (ReplayFast.packedGroup 6 0x10d2041c3330159017e0a2812080bb07740d5405b84aa122a028c009096901161f38308808704b41d384b909e101060f581ef11bd009e111838907c61374071401f8086007c51a8026803f007c002800b0081010e1f9801f060e009c02184a7094a0a8414f82970d9a06ac34180d101060114003862f14f2047a021c4a7094a0a841f9829f052e02c42f380510356129425386cd0d06010c068405187e60c1c00fc027095612a415083f3053e0a5c00f8003006a00e408f8051016201661f9829f052e06ac184810280a30b8c202401f803e129c25284a90dd20a841f983ef053e0a6c14b8009001a003c09080b1040203a431785e70d2617f406487350de2110400b86d7056a1afa015c00f0005009e0158027150a0b7c16b8041803e129c25282a107de0a6c14b820101d206741b186930bfa1cd406686d6807f0b5c542402b804e129c25284a909560a841f9829f0056179c05782df080900ae013802b05be00ac0038093030e00ba015c027003e129c25284a90dd20fbc14d8297005600f4005803f0d7e010439a82d706c61b5c22081fb0d25010625384a5007a00fc35f82a105360fbc07485fd004e007c02d862f01961b5c16b8362807f129425382a105360fbc07485fd003e12a43748025002e017437d81cd0de100ae25284a705420a6c1f780e90bfa052c00f82970242014431780cb01921b5c3498363005600fc3418153151900ae15284a7094a12a4374802505360a3c377805d002a1afc33182b10eee0342013c4a7094a0a841f983ef053e0a6c14b8027015e179c01580e9024217f4317805101961b5c5428a6d0d9a01040688a6f0ab5014e0e2855a80a31bfc37880950e3500ae01384a7094a0a841f4828f0056196c09b80530e1d00ae25384a500a218bc01e83f3053e0a8401380af0bce12a4374802507de0fa414d80e90bfa014c02c82a500ba1afc02f80150cc600ac38d8073063a1b4202fc027094a129c1f9829f054202bc2f380510c5e01641f7802509521ba401e829b01d217f4152805d0d7e014c25586f10056101a02ec389064e07540a0801701420b5426c85350a89016625284a705420a6c1f780e90bfa007c1f982e706c61afc36b801701961bc2029c01f094e12941f983ef001a002c173819d0ac21afa028c01f094e12941f780590cb60144029800280b3007c25384a505420fbc1f4828f026e1c3c029c00d00be01741b180590d05014625284a707e60a7c1508027015e179c01283e900a2014c18e86830d9a1b44208809680b70a8414b824e8057007c25384a505360a5c31780cb01921b5c34982b10402054c0364027894e129425486e9150a04c454281cf05c6009c25284a700b616042c1859509521ba424d850f0cc600ac0c385fd07120674237405b804a126c21a4059894a129c366802508220a9a013c013003e129c25284a90dd2009415083f307de0a7c1f083df064e0c842f386cd015a00a4013805b00b200f433185fd0d0618bc110825104a6032c08041cf804a129c25281d303aa198c01485e6839b007c25384a507de0a941a98100833b007c25384a509521ba41f7829b052e08041b1869308821b5a080c3630dad03962c2804d8ada135a01dc1d5064e027200fc43b094e129425486e909360a8414b801f002600ec090862f027a03942fe822307120132072c433003d00ee00f8a850026129c2528025093600f407285fd004e179c0a081d5064e028401d84d681cb129c25284a90dd20e24111801f002604fc21d8100803f10ec25384a509521ba424d82a107e60fbc14d829701d217f454281cd01ca067c173801f033a002c0fb419d894a129c2fe82a107de0a5c387811d0c5e032c36b836106ee000c2fa80d881cb129c25284a90dd20a8414d83ef01d217f41c482230876126c23785970ada137c09f80e5150a16442c985690b1e169c2a983f3053e0a5c152819d034a073c15886cd042e0484058862f0bce12ec00a80410d26198c3b880d0842f009419084a7094a126c15083e9052e00f4387811d0c5e0ef41f182ff075a1b8c1cc839b0ea5073e25384a5150a069424d843b05420a6c1f780e90bfa12a437481cd052e1b5c15f80cb0c5e048402981ce834b0acc15a83ba826308841118663005617f2080c49b009b11bc2cb856d09be039201dc56d0b0a10d200fc131009a00ec25283f305420a7c14b8121042e015c0688101015a02c40998003094a0404004801f034a08761bb80d8842f073c33a40d181a2015a0e7c4a9094e0a6c14b8003056e003c0fb8452834b104c3e68733094a0fbc1b087b306961884022867c826300ec14f8297026206920e6c13f04460e24071866708dd055e2b684e88263000c0ab819e809b013408cc297051e090204cc0990c56186c07e86048133026432280f10d7101361f483af094a013435c82970542047c09881190eba1d3c1cf8a2f0ea5046625286b9145e04643ea83a10f9504661d1871502261cc2026c04d023208ec11e87888263129c252862f0c56186c23c804d02331e7411b87ac80770a7c14b81ab007501363a0875d04721d1201dc03b052e0a84026811f07e60a8414f830900ae040c20980b100fe1f1438b82c705f20b643d9410380ae104c081409981ee03bc329403b807601361f982a1053e0a5c04c8039015a048402680570207129414f82970e2e))) (q (q (ReplayFast.packedGroup 6 0x65c0a684f50736006c037806b0e260254391800300721d3c059872c80d7183c1ed86f50cba1d9c25584a9080a0b34203816f0f8a1e440cb814d09ea0e6c00d8093052e0a7c0d385ab023a01aa037c01f0c1e0f6c37a865d0ece12ac2548405059a101c0b787c50f22065c0a684f50736006c27b83a30a0e0fcc1788309083200f419381d5012e1614026809d00de125c2ad401f8c1e1f1425584a9094e12943c8862f02d210bc0b787cb080a197401f82cd058a1d9c3d78461032e1f242e8814d003e13dc283818f08ae116423b86da8c5f1e443e2860f095612a4203865d02ce1d9c316c197091d183e3bf860f07f614743e442d580720b52315c3f307de00a434d86218a1a0b9a30dc6b701de18a2307c7bb07fa1dfa304c297051e090a302c3a5047a295a096c12d0fb504c625380570d8611dc09840cd8956129c06645fd853e0a6c14b828f0bfa0bec38682f70bfb1ecc17c87168bf70bdc2e84067800a019a2fcc14d05d6290427c41cf839e1f6a2e7c5cf0fad0d8e2b583628beb0fe43cd45e58fb2065c3b745cf832e1e62012c3a30831007e012840d003d13ae12784f880f70644275807a8a3f0a7c14d8297051e1f6c28f81970f39169e54185a70ec2066438345a7832e066c3854031800e05f40184217800e169a096c7cb05ee1ee208bc11709c21874096415382a612ac252818d042e0bba2dec239032116b652a82ea8b4f05f40ad45a5859a2a122d0c5370a05167e1f4833b0755136626c82ea8a130904284448d891a063a2c8c14d09f2164427b459d94820bb21b0ca9306c1166e26a84e680ab00e408380550115164e524850a8b23290428382ef02a7054c0c7458f86f60b2a2c5c37b059116260be81688b07015c23a82ec811302242c0c283026d15e60ec80b08ae7152c175456f87761542291c2f70a45075e12f81d7054515b647d80b513e915a60cc818c8acf1d4c3a882a28acb02f42b1c0b711bd158617d82f71091155e18882ea8aa7002c51a454f86a628ca2a2c0bd0a6b02dc45e453383320122298c18705be1022297c17f02d1137e0cc84b089b3137c2a8406d85c61362034c06d000201a2189c37709a50b6e18982db058d14b605a88f08a57213c294c0b5105114964c380b5115d148e1768515872a145228bc0b5114d14561a18347055d010e1e280428a27142c248c53d14820aac24882ea8a230d741a0450f830605a2280c0bd123913fe0cc883089e3060c105816a837b06f40c0c18102d113b605b88dc89d7093c28544e9817a2512272c3bb0a7d138e18782cd08e5137e257818c89bb0b5c16344db82e2053226cc00905790a9e15381b889af02dc41044d385ae0b22267c00d057a0e2c1fb44cb83d60542264c1b503191316101816f02d512fe0a3814301b112f601c8133011512ee26a809683e707cc0bd815c897306f40bc8168896b0bec258c0950091128e05b88aa893b0eb42854499838605a2247c16d02d606c40b7848e892f06c40c64491859a0c3c163448f831a1236527814c887f13e4285843e891711ac177448985ee11ce52282ea88df065c17b846b05d511b629d83a3083511ae2a3855109e6114e257843f829a10f60c6843782de06c40b44435806e293220ac48108621052209c00f057d102e0cc82fb08350f9e17d82ea827f002c38740438276010a013c13f004d03261c180c880b7127c02d43e3894211b21f0c4a108d5045e09e8116822b04f408a43df893a125a050c141014102760a0809c81cf04fc07340e3827e038a1eec49f09110ef629a84ea877714a426543ad8ac613221d3c563097d08962bc82248747162c2b943a18b1613121cdc59d09790e662cd8588870315bc1f143638ad20f8a1b0c56707c50d5e2b283e2850f14c414343338a5e0a1a112c523044909662928224825704ec095412d827604b2097c13b025d027e0a0809e81070524041422b84b229ba01dc1410075076e11581da8163052405840ab829202aa054c149015104760a2811c815b0524056411f828a047a074c14701d10cbe2538490864712a42394137828604da190c4a509310c36253848e82eb05d4143852d060f164c27f42ff850e0f8c532853285b30a1c29a853285ab04cc04640a386320b2a033c0350146019a0e6c03903990ace17b82aa85630f6c21b42a78af60a862d68516850b16842a7427187fa1f0a134c13314fd094e002870e84a30d24156424f8ac6133a120c5790b3d062e0cb818e8043008406e40618316054c2538061031611dc34f42218956129c01286dd08ee1aca10bc30f03bb06c421741d38266037a0e7c47708ea295a0e6c133012107163c082050f49062e25380610d2a11d434b415388f611e400f4131894e015c35684750d51044638481990f05016614b82a1023e01641f983090956129c1f4828f048a0ebc0e681530262033c2e9860f0d56044435640cf819e0e9408041318956129c0984153839a0fcc18484a703160714343847702a507361f483af094e07340678101074a04820e6c3e9075e0fcc184819d02a50716067823d02010676334847b0cd9054e1f483af07e60c2438c875d0fb628c40cc866901fa18c2098c6b30c261adc08885d6819f033c3ab41218cd611dc33f41018e320bec3ed40d194ba063a066c6c30d82103c33640c9827a032c10f80e6815f0cbc1fb40978946) (ReplayFast.packedGroup 6 0x6760d48293035906260ea8327012d060e1c7838b059105f60d081a300ad0276165809d085d059e107816c806312e4054401b800e05f410b8589097205740e08031003505560be80070a5e057410b808382d609fc113801a8063001c018822902d500c601680830061054e0aa816880cf0f34033413186c20f72096c3bb0aed04860e1816c823f056c12f815c823b05fc0b5411985a60aaa088c3af0689040e0c2816880cf0e3403341018292051c003817d0059033e1218106819b0bdc17540af86f20d0204ec3d70502117c1904087872608b40744085833214cc24e818c80df060c106816a8037006c0eb406b8036133a033c01b015d018600d8a7080b3006c1fb405780360a8a029c1ff052207f201fc61b0ca1008e07886188037008c00d8053007e04b2029c05300361e1c01183fb0a3a1f72029c5a50036014c3dc865d0a3e006c25584a9080e19740b785d10ee5014e01f802280530f2c13b8494803f01cc03884d88037007c02c805705ee00a400d83f3004600fc18284a707d20a7c14b81a700a619cc03381970bca28e41d580610ed1019e02b8053003e016417b802907e6008c01f8305094e0fa43cd8a39075601843c9405780520a7c011801b00b200fc00f83e9052e0a3c3db876314720eac3d8879f0486069c3c5839f0472065c3354029895212ac203829f080a008c16f829b0036062402c816f007e007c01487630f16065c0a684f708d6141c0a940298952008c02c83f3007e0c1400f84a705ee015c0148053803612a4255829f080a008c00f805905ee120c02983f3007e0c1402b8475059a129c14b81a7019a112c1a3859f05520b2c29d830f0ae5014e25584a9080a0b34203816f0eda173c2e8401b80b21974029801b00ce01ac24183fb0f0901ae1f98023007e0c1400f82f700ae12a4253802880cf008c01f83fb0ef9006e029865d00b20fcc011803f060a12ac254840505be101c00f84a707de0fa400d87b70f6a28e424183ab06be1ec41cf86c30dba1b843698411088219fc0ed868e8037007c011803f095612a4202840702de0b341f9830500b2014c17b801b07e6008c01f8305095612a420282df003e129c1f486fd0df628e424183ab0dee01861cf86c280370bdc15985390a760e6c2a5801d0036160c25584a9094e1b14364822307120c9c0ea83e3012e13542ca405380b2008c32e85e1095612a420282df0536129c1f78053089603a4517859f01b9014e011865d0bc2071c1f9803f060a007c25383e9075601841cf80530fa6015c0e284750d310186011865d0bc2071c1f9803f060a007c304813100c20bdc2d4877d040a1e7a02cca7d004600fc3d984ab09521014166840702de129c51c87d907f61e0c32e876b00b2079c0a784f90a7a0ab41a3844b05360a5c0fc40598046067c51c87d907f61e0c32e876b004600fc25584a9080a1ecc166840702de1f5c02c814f09f214f415683530e6501663eb876b03d61e9a029c7cd05ee1ec2014c4570d91008e014802300a6007c1f4805902320ebc03381b107fa129c3de878f0f861d2c11e83a50d6e0644110850b081a1672033c4ab094a019c187842e80cf014c035806707fa1ef2035c27100a5019e00f80530052008c02c806b07d20ebc08c84a707fa1d2c11e83a50d6e0884207840d148500a602981610239008e029801f004612ac254840707fa05bc3de878f0eca1f0c0cb85908047014c0b084ab09520fa414f829b080e10140c4802314f204641d78297053e069c0298161003e12ac25484a709360fcc14d8407080a00a40c4843305c60c1403385fd0b4e17242f9866d00ae19a433886730cde050418f81d50712088c1e183b304de092c17f4029895612a414f829b080e1014014818880b300e425584a907e60fbc2038405030e00ac173405380b201bc25484ab080e05bc1f983e900a60c74187801f0f0e197415887730a1a04042fc405980de12ac2548405080e0fcc1f48053063a0a7c14b80590cba0ac40e1862b034e143425e83f30612007c25383e9052e0a3c12283af023e040c0ce80cf0241016625584a9080a101c1f983e900a60c7400f83ef053e0a6c14b828f0eea02740c3862b05ce1434007800303560214043803900b101be1f983e900a60c7400f829f05360a5c147806f0eea04442a9809c80df1974158850d0b4d014e00f84ab09520fcc1f7829f05360a5c1478407080a01bc3ba809d030e0b9c02981110a1a0472029c06f051e0a7c029806f003e1e0c0b382fb0e1212a42558407051e0a6c14b829f0eea02740c383f3080a0fbc310416780de12a42558407003e0a3c14d8297053e1dd404e818707e610141f782e7001e129408e81dd003e06342858a4105da1e1c1d28a790e790476147829f00a502763c184ab09521014166840702de0a7c14d875f0312065c17185fb0ef901be25584a9080e129432e842f0362070c0b3846300de17d43c7406f80de179404e819707f21ef204ec3f90ec901be14b829f034e007c03784ab094e129426c86770cf619e420681ce80df007c247876506221c7a035c3fd0f1d007e03584a90956007c203816f0c1e0f6c37a865d0ece101416687c50f22065c0a684f50736007414b829f034e0ac414d82b5034a1cb410087c703de0304332406b8c1e0f6c37a865d0ece12ac2548405059a101c0b787c50f22)) (q (ReplayFast.packedGroup 6 0x16c00a8143028a042c3ad8295061a007c00a8143028a042c39f87550292018c3ac8483004e1762031c299052a0fd414e828d0e9a0c141cf856706ba112c076833c80b700540a1814502161d6c00f873f0292175c013c2390e85005e00b826d078a008c01e8015004d00ee011803d003e00540a280170292171c2e585b504da0f14013c3b50492045a011c01f002a050c0a2810b0e7e1d540a4829507ea0a7438081ab03320c240fc85c8803f00540a181450216005c00f874d05e21d5439f8149028a0bdc0fc874700d200340c98065006a0aec38e8071031a14142a080350e3a01cc16682d70e920b0c1b284be803f050c0a2810b002a1d5439f80170292007c0c9819703321ce4380800b00c600d438e874d00e201cc0ad82eb0a9213f40bf816f0286051c0d0873a803f00540a1814502161cfc00b875507ea016c3a68309003e00f438e80350e7e007c38e81490286008c1768551095e009c0c640238e7e008c00f83c500761062011c5750aee290425782eb0046063201dc03b09a21874095408f830e056a02dc01502860514085873f002e0a5414e814700b606ac30385f30cda19a41da83c504da09243a6801f025e13bc53180bf0229016e39f8149028a0a5414e8069034e071401a871d003e1d32026c471080900fe23884068053166c08a40178286051408580150eb6005c014803f0c7a18cc23a84290c8900fe0a1847908ee18d421486528053050c0a2810b002a1d6c00b8149005211e423b85c10ca6008c21386488053050c0a2810b002a1d6c00b81490c7a16fc23a80230c8a109c31d40178286051408580150eb60a541868029002e1944321847b0492196c01f804d04661d0a026c1430292170c19381d50272298201fc147028617c410a82230c72036c32c4023836205240a1830f004500a600a8143028a042c0a48295061a1d6c01f804d0ca2190c2e1847b0cb6108c2108029004618da026c143052a0c3400a814502161d6c01f804d0c7a11d420e8644809b050c23c8477083a194a01fc63f0c9a11e432a402982861084014864a8047023c01140278362022a00bc1450286005c0148602804701d438e40178286051430085ff0216005423c875a802b005c07f8014802f00540a18145002e03d42ff401781f600560a18145007e18f401386b3002a09dc13a809908461a1200ac145007e184c0a1863d004e1acc014861b04aa0efc0a385f7002a1ad41c48223002e05242eb80230272013404c83cb07be16bc2d8855505b20c7c0e486af084a1a12026c1490bae050c31e81390846108434286af03920f2418f82fe80530a541864027828e00fc2fb80150d6a005c0a286130292175c0a1863d02720a54013830d0c35009e0ea8389044609540138129024e0a1c026864701c5009e12a83bf064e07541c4822305fe0e0409281f10076044c0134015802e00fc0a385f7028a184c0a485d7028618f401183f1053204e414a80e7002a087c10a821b0cbe1a54345840101b61acc04c83270796016c19783230806186c22a86a7077e0e1c014405b828e17dc0a28613028618f409c843b0892111c358861b07720e0c098401780461bb200ac03f01f2039c07781470bee051430981490bae050c31e802302720a5414e828714d218340268647002e2a4c18386a701ee197c00a80c90d6203c4197861b07fe0efc02d81770d66052c193840f014219ac01e81ae81ef00fc07c80e701de03da07cc1430c7a051413b82730132036c34a40e7828a00fc30981430c7a0a5412682550d16039c30d40f7828e17dc0a286130292175c09c8287002e100c35340178c8e01341c3801681e310ec222861b077e0f72077c1490bae07440ea865f08021aca076c3eb051a116c19040e7888e0cba06dc3eb051a11741904017802e0c940738113014100fe0798143028a03e4300402387d6050c146814700460c8401f845d08b6036a01fc023052a0c340a18145007e03b407e80f708f2180a076c3eb051a0c8422a8149028a07fc07681fd01e216dc193831f0c2a108430840ed81da03ba0ffc143028a1904078861683fb05240a185bf064e0c7c31f84210c7503be0a18145028e17a407885ec81db0e741cb813901d9038e01d811301c500fe1f5828d00460c8422a8295061a050c0a2803f047608c411a81ff03fa189c077864e83fb07f422a814902720514250822307120f8c2c685950b32148426a82d9040203b410280ef07920f1c2dd861f0c46081c0e4842d08be182a102c149028617040c481c90c9a108c31a42018292050c10080ef0b82062418f864d08421922100c149028a16ec0c4831f0c4a108430f41ff847a0a541868143028a07fc31484850f2907fe07783bf0ca107f60a18145028e17bc07785ea81db1284111838906c60f8a01fc149028604e40a281470c7a175c35b86130bee1ad424f83bf04460e241f185950b2e13540c486b308421abc1e4831f0aa9008e0a1814501320a54186803f0046050c31e814501da184a01fc143028a11ec23b803e8047050c0a284750046190a0fcc74d0e020bec3aa413d832a0532023c13d0282011a0eec2110241076e164832b0595075e0008a7a839f001451a41c782fe10220e2c149028a002c03241ad8286051c10e41a988e211320d2c25507b906860d0816483470de410941a18406035a0cfc2df058d) (ReplayFast.packedGroup 6 0xff41fd885885cb28cc17b846c83470d041a281f108e20d6c20e81a305ca1012195c34f05a20ab2092c4f90a1604920c5c437058904f617c818b02790ca601c809086470bdc51982ab068e0b340264045808a0eba190c21101bd071621d81c4863f0f3c1d7425d84ba0c3218ec4710896098c0fc43198336136a042c09505fa0212046c08d06360c620e2c2c9069a0d4c4f44041838a27e4020898685030a040ca8197105507160e281e903d623fa0e2c1c5115d0c6618a8058862f02f405b889c86130f3402c404d84021054026430787ce0bec04a8547098214ca182c0bd10f9074e16b81d285ff000411842e9833612d2173c0b511490b2647188e70692237215ec00f010501ae006806a83a70b240e982c6848b0d7415c824505790b2e16982c305de0d941ca82ad068e0cfa02fc1d700be09a2043c0dd010e11920d5c11f0355076e1e683ae809f0614027418387a61602056c375068a0d0416581db079e060c02c406d879e0ca402c403b801201cc036819f07160f5401d805880fb0b5c1ba82c8809f05a4171800900a200bc198800300fa013c05642dd85fa066420d405f84b6017a08cc2fd02310b661968058858b06540c642bf812a0bec04242bb85f211ca141c58b09c6163a0b3c3f91149035e0b3820f0506035a15bc1a51279078e0f1814e856b0ff448f42b387f22422034c19500d1076629e81d885630e5451e42a987f2260a067c341072a033a07cc53d148203e415541d99482148a056c1d901590a8e05988bc853f0fec4fd42978332054427c84f71482141c1d1829705d903961c68058813f0624072809e83af075c53c409f864e027a14ec29f053a27540cd8844853f264c419819912f90a760cb819510ad0a6e05e80bb12990a6616d80f100b20dbc0bb42978332102c23c818e81630cb40584295817202cc4554293935e0fe44d2429186761142147c3fd13f50a361fe89d6850f128c4c54281916a066440d427f817a278213ec0bd11ad09de05a890c825709dc0f4812a84ef23940f5891284eb065441f427386720df41b3427193d60be450041078266041a04fc1d5013d050e06c80df0722050a137c195099509b646380b5135509360ca8150846b042412d824283db08d43fc87fb03da1f8a11ac235102207bc3f4423583d607a43f9423385c20aea0e9c3d505760ca40e9423186ba0052114c005011e061c259821e80d70aec181806a843f0b7c0174217925a0fec4ab4215817a24e203dc1b500f5084e05e8942802b0d0400a821683a7005410a41ad802a084a0d1c015043d057600a815c81070054041417d802a05f2033c01500cd01ae00a806a80b3005402c4057802a015a0a4c3491479051e09981d3028b03640a1c22901d104161b983a9068903ee0a684b0811f001c04740cf868e28f2065c55105d500de24180fa805b06545214015802a050c0a380d9006e00540d68379005a1e8201bc7a3016e1ca2016c3f90f55005600a8231000200b200ac235046606b40a1814701b2068c00a87c104721e3200ac0b90e921bcc14a828d019e00dc38880950196090c00a40cb829205140a3833b020a17542db85b301961caa0d1c721034600e406741a381721d22016c233053205240a1828d028e035c01680d9030a068a11ac233028e050c06c8379016a08d2122c2b7068508d61fc8736846702f405a872e8463033c1f58295051a08c2067c143028a0a5414680ce846309141d78014845b164c0c6422382f605aa0efc2f9147902c60ef80b083c30cd40f041c18382059a110c17f01e9087e1e8805883c30784056421d855e066c5454217842e0af210dc2f905d9085e15f80670685085615e821387160162106c0b51175081e0cd815082bb002c0ae4205830a05aa0afc185081105760ae815f02f605f2100c471089507fe17c819501a107f61cf823914ad00c60f580308227079c08941f988e2113a0f8c47108c1074618c819e810714bc0bf815d0106056a0e2c1ed132906be1bd80a2834b069408541a7832e06320d2c2f7092106861de855c8317124427c4177862e0b2a0b6c025055d058e11d89d882ab11a42498460829b0eb427c41398332063a098c4e5009504be17e819b009504ae0f78a0a825308442474127833609f2092c195087a04f208bc9a1033620da089c48101f5042e0cb843e820307a40184025804a14ea07fc2110c5903f6241847e81f7054420d83a309ed03e616082ea81ef09e413d816c81eb08440b540f186d20b7416440ef8a7e0aba073c0e710e503b61fc888881cf02d442e40e3816e218a06dc2d30559032616e836d05910076070801c81430dac1a04099831a058c0a6407385be0b22038c39f147d00c611c803080d308e40c74031832e29440c5401b8062040400d403b865200ea032c3bf0349018e080815480b707d40ac403b86560aea013c21102d9008e1bc8344803f0dd41a2401786ba0d0a00ac143028a042c0a48295002a007c01180170326009c034401780b6005c1788295053a00ec0d380150286051408587550e9a0bdc3a38413003e0a640a4828d05d201941cf830d0ace018c1ae87590906109c2f14065802a050c0a2810b0eb5005e00f8145029201942e985df002e16e2032c295003e00540a1814502160524013c30d0eb6016c013806380c611e423a85da80c7176423d85e6804f)))) (q (q (q (ReplayFast.packedGroup 6 0xc05d8073003e00cc129813d02860b7c0a481b307f6162c4294149833e0c3c0b08985109206544f8839f045a07440bd414380e600cc05d801f027a050c4df82f9029106ce14c80b711d60e7c0ef83fb038a063e0f888e8829327341cf814907f627240f889ca82eb02dc475414384a6210a09ec253053227a44c5884f05f227140ca84910a1613240e88886806700ec001813d028600cc2a2413d83c202ec00f825300e6004c08989a30ef61de443b89771072065409e82f9092213e42858151058a063c10c81b3036e091c0ba41e180e6044c4ce414380e60a644d489e900c601cc05d82991292050c129884e82870a64039898b03162712039c099028602f414c807306f607820a1c0bd01320a6408989b8813300ec05e800307660a641028143076a07f417c8099133208e40cf830f0b5a06d40e8887483fb0a64039837b03f90ed605d8253003d0ece05e829902860b7c1fd858b13c5081605e82990a59050e08981430766081405e829904a620f417c89bb0472000c0cf8979061e00b21d9c113017a0a644cf439d816a2312102c113053202ec05e89308287044c14c80bd136504960928a4107cd00ce03982df033e00cc10240bb817202ec14c834e814702e405140d3875e020609981428067061408180d3010200ca1cbc9a7016a230a1c9c5a105590e4605a886485770c3c16682ba865f120c197407f934602d445f4003800e01fc00141c5854a071214bc2fb052d062e17c813d0a26062a1c6c0b9003d0df605988dc86c30ff41a5c0bd016a23ea164c0bd06c1071616481c50696281a165c2cb13fd0dde05a88f886c302d4482435f816e1fa204cc2f9032a124427c850b01310d061a08905016a27fa1a6c8ef016a279a1a0c0b7017a238218cc35f003d0c5e00681d2862702ec00f42ff87fa23e2173c3fd11050b961fe89c085af158c4fa41a794a6069a165c0b711c10ade05a8866853f0bdc14dc0cf053d09461fd8a18842f050c1a040ef85f203ba10ac0b311bd07f61fd885a83c30fec51440fb833603ec18c4135816a235a088c4eb00f1040605b88ce81bf02ec1a740a3816a227a044c1350221007e080801f014607dc06f8089017a0b5a044c089042218b44a540898112009c0d889271242247c48e838d03f9037e00f810103ee085449e4089804e08442c780df07b20222080c10105ce253a080c10107f2085a080c31702020784128829b062625bc4a4896b006225a214dc313127909460808313124107860f082d71291040618b8100830306ec0c04113830a040c16f819f084a1022080c10104a2255449081130145094608081f7003d08a617b80f90215087e52082ca83ef0de40fb421383b2042a080c229043e084c4b989711282253c08088a4848b13e428d814f098a0792109c3f9042508a610f801f01460a644aa82b712d1087e492892105320fe448f401f803e087a09bc50901f9037617f807d8012000a00fc01f01ba01f41fe813709d101f600f80dd07fa01f409b895a80fb01f448f821392c622844ae893b0202251200fc01f0426007c06e80a3048a0b94114839f0b1e162c18782cd05de151c29b82510535091628080a3069a07c62c7837b084e07c2038c34900e102b61a58070803f037400f8955015a091200fc0a301ba007c490811392de25a449e8197022625ac0188948803f0374051801f015a0d361fe896312ba24ec4a281970062044c4af401f803e028a18fc19702250b961fe84e8856b0bdc06741a9832e06d418f401f9246007c15a411385ee044c1a382e5151e12040f381a8863f069c52784da842f085c4a241a386f2068a122c3fd12a5037606e892b016a226a06ec0dd07f6253c1be83fd0626258210bc0b51141076e12281db0a2107861b0831f09b9037610b81e1069a03740f04229817a25420f0c229124a24d44b681e11282028c4b9897105ee065c4a7823901a20e54517436385ee155a16bc0b5114508a61fd821f923624dc49489331256040444d41e187fa258206ec3fb017a24aa00ec0dd02de007201fc17f02d2107c01f413785ae162a078c00f03a501fe0038187033e08a4298821f00fe0782051c0a3017a251a051c0a301e2259409b81f784220d1423383d1075d05de18e81f703f1028e4b380a307f2256209bc965014625641bc83f912cd03c649780a307fa2562051c96506ee259405180ad12cd028e4b283fb125e05dc05180f100e6070409b8362871f0844102438d86220774438401f85ee007a139c3c104e50e2e1888a5684ef02f413b438987f2245a072c3cd01c90e1e05a88a887070ff44804381816e23a211ac235021d0df605e896c86eb0ff44f2436f832e0654428436d816623821b4c3fd13390d9e1fc8a0e86c70ddc0a240df86f6037a11dc373026a050a0a2c14501bd08de47e8903090623fa0b1c2371382058c49d4237847608dc11e89fc8477251411c8962846f08ec11b89d886c30b5c12242b1902a025444641a183420452067c0af06f20d1c1588344803f0dd4067801e86bf02e41a7c0b311c50cee17e833a804b0bf401282aa826304c4155434d816e229219fc0b7017a02ec44e433d816e239219dca590ad105ee4df8881036a268a0bcc17902f6015a19cc17902f605740fa8056866b065427d8452822707e40898200865f0bdc20d432d865a21041fc883a865b) (ReplayFast.packedGroup 6 0x200407f881281ef281406b8435109d03ae00e80eb01df0cf450240eb803a0224037c9c3032e009e0948204803b009c075801d011201bc07b830507f202f44458893063e2242037c0eb003a03bc1ae808907f202d4037886e81df03bc075c01d011203ac0138111029e02d41fc816302de03a4043891482df021c3fa4163810e23d20a7c3110162005c1ca82ef016a0a042354111822202d446887e701d22362088c311016202d446c87e701ae207a013c0eb004e0222084c47108960c7418640eb8112048405a80bd07f2244411c810901d61232084c197121503d651380ff0431007607a801d011203de05a83f9010e21ba07ac08901ea007407b8109022207ac18880b507f2021c48c87f511ea08e412285430a7a087a088c089016607ac05a83f9010e10d448c80e11059042600e80b50212022207bc089003a02d404380f681eb022400e8027816a021c159401d81de022401380b5017a0b24188827703d623c43f782d307f211cc17a82f3003a13e40a780eb82de03d4487401d85a6150c1d3853d14820b0c19580db05de0d941e08273003a157c3e787d106ad010e2478211041d009e04480b301d6009c05a80bd04ee241421a831103d6058c02184f907f205440a7819502de03d442d4043849e290417582ef076220a404a80e100f201dc0db8042804f02cc21a827f03d6022405e89db0622211c401809507f2278c07a802702de06c4088814e82eb0fe444b41638fc2038440b4121816a09f208dc087016a0fe448c4109810e0e22077c0b5017a21aa059c08901660e3419f894907f2060c4a740e986220b4c24440df830607f2059c08901be0e3405981830389037e1c680de81ab0fe44f740ab87f2214a044c0890a4a044c044c0890156270406a88df01662514074843513ca04244f940e98156022444189c1109603a440489f313ee0ba41d6810a81d302ac04489c101aa27cc02789e5066a03bc2a8834702f6086a06ac08905ae02ae04482b701aa02ac04480b50172007c12988f91206234c4128069032a142c281853d148213cc26588ff01ba23b429188fc8157022406a80b511f2240c05587ea81c301a40ca8a508157234c05588fd11fe065c085846b075a14f429182e911da02c441240d787ce15bc17440d581120d2a055c8fd0062234a044c2990066038c0448033053202ac18b80d501ae27fc0d28a0481af00cc04480ab062e035405b88e1034a239206ac299019313b44f440ab811200cc06480ab0316069442840ab854a0354001884d032a025416d80ab109a0a94185819d14020bf42e440d58006038440540c98066000c0448299023627fc427822d09a601cc26e88e3061e02cc00f80c909e203a406b8195091e11ac06a82ef072a08d208dc175016e046c4f38849073e065423582ed0ac209c208dc4dd11c22084187839f032a122a044c0330111044e14c81348213084c4fb4101842a2512071c0e3110d0386001880703161f7a058c00d0461024605a882481130a64030c101138900ce14c80b5017a00cc482402183ee008453c405583ba006600c8081053201844c389c103861264081816f13ee065c246822f02c629e4099805503a1018611980190102070c090849902de02c4030801f06ce0e94070803501b20c3c04880d5011103860ef823d06de1232030c121038602c428781810466006401c813300c20ca41ca830f01b30bbc1fc8a4103ae272a058c0190225022e05a890280330e340408233021212640b781210406070c2878103030200e453c81330122022c058806100aa0c3c18a831b01260e54117805906d6036407082ef0a9215341cd851903ca00640f64109871a070c28781030242060453c81090266015412e827900ae02040e780350266067c08d8107042e095c148424793a6090e1fc89de8467020414c823301020a6405a890907f223e2119c20513e508b6508803313d108661fc8a28841f0fe450a40cb866a0be406540ef866a03ba102c3f9140507f61fc8a0c83c30dbc24741df87f2272a0ebc10b141907460e18109826602c601c8329011602c40b440818212020418c410981020c4a07bc3f911b5020604081c3020502060998039010209a402f8109023603da0e2c3f911d106ce46980b5138106b605a80b9114505de14088d90336207a0a3c5650ad9051605e8380821f07d422840f781ee090a030c10f00c20422040c17707560f940a3407b80f60732035c1cf06f202040574015801a00541ac806b068a0ea402c8303046501ae1b8814500d505de1e683aa80df01bc0bb402186f2084407a8021010d02861ad80a0833f09a40eb825b04860a24145820f04f6299c0b5418386f2009c0118183064105ee1ca834281770a5405d891c803b084400e80f482930cc403682d4828b0b840d6408784220de4043414387f222da09ec3f9132d04d61438123816a02f4459411387f2263a05dc0b50172226204cc483033202542e6407b8af20b52039c00103a500ee2c582bb0b1d00ce0198299016a22ca019c03b006602d4039809905320fec487891106f6163c0d780c904720c3c4358145024601ea039c299118900ee019803b0532074c26e800d061e02d44858125105100ee019829900760694296403b853202d44854033853204d2001c03300e6000c16f83fb0b16280a019c0730006044c4d340038076)) (q (ReplayFast.packedGroup 6 0xdd41fe89f700820ff40138009001a013c0da81a70076079c0fc835d05ad01061fe80270012003402781b50082069c4fb404f85ce002600480ee806b073c01a8133042e0dcc1b58059014a0232021c03900be04cc1d480a100b2029c04640098076010c1ba8009008b02bc1bc80230476034a021ca3506ea02bc0118a79075e0114028823a80770fec1474027809e009c470803b009e009c17f403b85320b22013c03b053201c4027802707f602f40f8890e8077013c01d807106c2010c02783fd11da0bdc0678110812307642ba404380e2010c1b04071809e0ff446f83fb031e009a027c0910532013c04880a3012203c405a807081470a64044409181220ff40514091816a0ff404882d713ee009c0058231053e2792048c3fd0122028e05a89f2812302441fe80b5109627944fe89f7014602b44fa40a385f20a6a048c0b7016a003c01383fd046227d2021c00f0462009a01dc3fd11f9009e01d802701cd00ee013803b016a042a01dc2e5004f009c01d829900860b2447040438532013a01dc3fd0145009e01d8091004e010c044c13f00dd010e044829907fa02d408888ff10ce240c11c804311f9028e1bb89f28077009c051803b0016074a051c3fd004e0a6405980a3022102ce01383fb07fa02d414c89fb0147005405940918aa6009a044c3fd07f60a644fd89e5056a27da038c29901b20fec05b80df13d1013e05a82ca80770ff40a34027809e009c03882c900e20ff40a380bd07f603ac05a890f007623c2038c3fd028e0b2c1fd8089016e23ac46e88e700e22392044ca0513d228242b08282804f0ff40278299004e02244e7402785320ff405180d706ee024405a82371206009c47e40d7853227cc42580d713c9013e027833707fa03c40a3404f809e03c41fe81b2809f00bc1fe804f01e2287c50e8a1b10aa27d407f8a16809f0a641fe804f0167040405a80f681470ff41fd816113f62894051832d0166288c07fc483004d013e14c800f023e02d407f88fd11f21fac0278824823f003c4f98809109627dc53c804f110502ee00580ba82230fec1c1410b87fa234a079c0f3027103fe05c80b510ce29e4450405d800e061c0d5808e805f001c0c3808f05c6047c02e802e81ef02e445040f5817a14b2077c3fd05ad03b6007823081d702f429440e78532018203dc07b06620b52037c33f035a01ba030c12100c1009e013809281130ff414c808913a5010e021802281130ff414c808901ae2112021c3950085038e17b80fd050a0bb206fc03b1411035e17c80ce81970be428a821a817705f40ad40b387fa0942051c3fb07fa2882049c239027102261fd828c8103028c059407987da052200dc01b0009015602a800480330064002405381020012006c00d0269013e0da82be808704dc52d402794be102a00ec1b50b79003614c8525000a00341fe8516801b0ff44bb8005800a00344c4801d10e602244c8897b0622009c3fc81030362263430282f7123a136412984fe804f03a44c6401d800a00344398089130a013c4c487f9062202ec4bd843510620c1c4c6400d800a039c002801d001a022405c801f004e014c1c380cb071e094c0028089012601e411c83f9132e010c08140cb810e02d40a14093862204f203cc3f9132e0be441a4053816a22b2013c0b5117100360278027001a1c3c1c64043836216b2013c01d01120014043804306220aa41fc8835004e266a021c0b51161009e18387fc803b048c002c005004e00741c78089000a014c1c883f9111e21fc1148894804f0074044838f01d90016029801d0112009c021800513d6271c50083110196214412980de800b014c021801d0112038c002810b075a14f4520836300f22134129836d003d01e617e812f055e0314470400593860c4417b836308e615242a3818502060b3426684c10a6e06c45198079012600bc00288cf01ae210a071c9bf13ce0c44092884904a602ca06bc0c5025d02ce1be894280870224029801d008602cc05c80b5003e094c483831111b2032c41540b3808602e405a801f04a605dc059831108de0fe41c788da81672354413810b0a7a035a021c043017202d400f825311a223bc059882281af0bf419a82ab0aee0b3420c843102bd010e05a88f2804f010c029801d0112035c01383f9071e2832013c0e3032e042c5208363004d038e1c781de80870224029801d017a038c188804307f203ac237838f145503ae1c789e28087284c4e881970085038e07a89da81b3135c42740b386220492037c34f1291014e027801d803a014c044806f07f2021c444406f803a038c029c0530112007403780b301b20fe408840d980a60074044806f01660364074808701a903661fc80fe8167036407780e901650366403880f101a0bdc1fc85571026151c29b857114660c8c1a4881080df0074044806f140102ce05989be81af26fc4f580b387f2065c09489ee81530d7c4064053811203dc1888053003a03ac1ae8017072a042406c40538112007407580f70622053c0598053010e10d40ce81bd015202ac04a80d70256271c1b785c4829f02cc400880f086a04943ef4111810e283207fc087102503de00e80eb0112021c10240eb803a03ac07f880d01120c4407b80b281ff0224075801d01660c441fc80ff0222084421a81e1138e035c4214111941e0e7c06c40ff901e) (ReplayFast.packedGroup 6 0x29842bd85850b0e15fc04f852102ae0c042b58075022a030c05f8209049a05cc12c83e106fe0e14161406584aa01942d1805b8a4e001411f404f87f2013a02bc0051355013e02d802100ae013c516819905fa019c40c811905a614ec098850701e5019e02d806300a9016e02b80b1009e01ea02bc04f000a2732027c337009e08f402b819905fa04e42858503075a14f42b88049009628dc15582af05ba106419283b905a2120c0ea83550976156202bc04f000a000c4d58051804207f2027c005009e01541b4404f804e010e4ce81df00430084048403b80c6200201cc005133900b600280ea803b0e5c0028013807625da007c0050005001e0dd81bf00ad001600280b505320074016800f11da001c47c8013027e209417c88d3000223fc021807911f900b60028027016a0a6400e8083118100760028027016a00b400e88ba805b00b40028001072a009c01c804f015201ec056823901c609b2027c0b5003a001201cc0b5002600b40028001072a00e400ec063010e007201cc027016a02a403d80ad117e08e40078a79011a0c44177854d048203f4136402d800a02d4011801d804e0fe446588db12120704278817f00c614bc05d84990fea06c44168915057e21ba009c013000a009c05a80b91136018c0438166802702d405c82991141001605c801f016a0a64009800500320362002c299002602d4457802d120608e401c800510ce230400e81b50a06013c0d184f304a623fc14e84ca80730a6401188f9072a00e40358045104a07fc03e402d802602d414c88d280270ff400980550419004e009805507fa06c405a88a700b602341cb8311005a0144034802300cd01a61ca82ef00f61544257806880a3023405a87e500a222fc1fc881d002a035a028c311016a0202016c05507fa004c0d880b5114e016c1cb808b00f6023404a8311047200b4178805100fd025618882f9005a033c1fc82391379022e12983fd00aa02d440e405b816a073402d8397061e02b40f5807b01c202cc45f80810fca073c40e408185a60374239405b8142073425e810505b1004e1fe8012807f004400640138026015405a88a7117602d43f280b504a62074162850b0a0614f452084f304de02b400b88bf01960e5a009c3fd00aa02d445d83fd0026015405a88a7009e015401f81910a1614f405a805b117e036c1a383f9015e035a02dc05b002e02b4018826c809f013c01f81910a0613cc28284fd016a0a643f580b505320204457817103c60592040c2991181016e05a82991206010c02a83fd00f5010e0138042807f08e401f804380f602d414c811b120500fe11c808a8003005c14c808100b200fc021817f00c614bc185849900b606c4215841f0036064c13381c7021e0b341a3800101d202d407689070fe220ac47e886d012a0be418885dc81db0a64156853b0a0e152c0c6886111a60d8c01a40e981d20e4c0c640e9853221ec4e38801138203a401ac299048d000600b834d002e020402c817f00b6099402184990a5e08ac0d880830002018c14c8035021a0e5407688d111ba23b447b886504720e2a076c01701da02d44f540ed802e02d44038881137e0afc4244081804e005c03f802701520a6407682f70102033c03388c081db009c1364081804e0bdc0678299016a0a4a01ac0170101004600b8a79006a0042075c29901a6270203ec29900fa23b2072c2991105037e0cd80c7018a05440a6812e81bb0bdc4634037833600da06bc0b511950346151892a803b007400140b18172000a048c0910009016602c80548153009c1cb405d830e102421c805c80f726c405a88cc80f3120c0cc84ad012501c6105822280db00e4083406787f2232a01dc017015a26c414c89a507f226bc057802306f20d1c1ca89ab090600ec046831105de151c2a683990482110c0aa847c8077154c0178044802f03b403680eb002e037c4d3401781ca14441ae801703b6019c1a1401781d601b407282f10a220d7405880dd002e0e541768547098202bc1b5830900f2003401d88390ffe21dc05484b0807701b414c803a80db037407680b100e203ac07282f10a220dcc1b5801700da0ebc03d800d016a22ec43088d90fce03ec40f407181d60394178851101ae08e41b9836b002e01b41ca83af00f6003405a828101a20e5c03887ed120e03ec41340eb86ba02bc00c40e58a220d7415c801705c20392073c0551179037e00189c281b3044446040d781ae0d7405780ed0031035e06b835d053226dc05783f91379035e14c83fd13fa022e14c83fd0115034e00189a481930fe44d740b38a1a2072056c8c9016a26b2054c117032e09d204dc19902da0abc29d83a10a0e14cc258818d0272026c0c4826b054d029e1ce89a8814b03d406440438382010a038c07110d1028e0ba83fd10f20884002409180c6021a046c85f016a21da038c0b51109016625c81c100ae082c0e0817902d5013e02980870031010e00581f3067202ea004c5351351000e1fd80090532000c1c08a08800700240218003009e06bc05b886303522392027c0430006002414c81af110e06a450240038012000c14c80a880870024013800d07f606bc4c7400987fa158c1fe89f300860024027803b063e27da027c3fd13ea27cc02189fd001227e44fb819701220cba021c3fd004e261a020c1a106a9004602180108013))) (q (q (ReplayFast.packedGroup 5 0x3944f282fd0906137c09682dc8037002c00d8023000a0352011c2bd0031006e00280ab054a0fe4506801113dd002e0e0801902ba006408e8019057a006404180190002018c11381fb04c6097c14c800b02a606c40e1801b000a202442589e501ca270404289f68037001400d80190002018c0118051002202aa011c9bf100e27ac42489ed110202644f8401f800a268a008c01f0022013c01a835106a600a42b48023027100a60cc82fd0a16140c1d685710a66012c16e84190312121c0144023803e066400882fd009e09ac01d83a1075a14ec2ba82ab05ba10641678483090e072c0118096807709ac0d88011006a0d4c1a883fd003e066417e804f0a66012c0e48249022a138427382a109aa06e40c484df083215d400280f91016040c1cb4035803e066400882fd009e0abc0b6853b0742141c1d18533009615a409c82dd0312095413584830047016c2bd401f803e0e540118035000a270a01ac055148e0b4c002803a80470ff401c401f8686004417e8347055e0fe429f84fb0046236c0938983004e00140214011808200444ee804105fa00d41a382af0a76152c008804f127e019c01e855700be028a008c2fd006a0d1c157853b0a960104027803d008e086c2ab8395068a000400f805500220de401f83fb10fd011e01a82fd068e010446a8001138625fc0f4821c807f24a402f808c806b0bf401a82ab008214ec2a5805d06860e545238109048500d602082fd05a6011c2408035100a019420d81930336023c4c04035808e0b4c166804105fa120401a841b0336013c01e803f009900d61a183950aea290410d81090069011e0208299008e15d4520806506860e5410d8201048d01962ba8a4100bb019c1a1404780820174520804700c9019e1ca821b13b9011e16682fd06860e5410d83f9008d0176020805d00cb00144e4405d807a013c16682d3009a13e422881e7040e00fe000803e809b1fdc02e801e808f01344ef404185fa0cdc0cc8047008204c402582d305a20b3c26184c7075a133428585750ad204e416e8419082e092c13583b70396025c2bd85850b0e15f42bf84d50542148425b8301152615ac1aa83dd01260fe400183e103720b0406380df018205cc1048225066604ec0a080768083011c17e804f066e019416e85750aee14f425782ab02720b44124804080cb09540cc82fd00d214cc0328067004901a612a82fd074214ec155806785a2010606283b90081019612a83b9031216140ab80c50229011e0cc82fd009e0abc0b685390a7614fc29e85410742141c1d184fb0a66011c025856902720b740ea832704aa0efc13583f900ca024c00181890136) (ReplayFast.packedGroup 4 0x242a005c001000a0d2c005802700650026000834b000b00141fe8009001702f4000839c8013000400283fd001100160008053044200041fc8005121e02d4504400587f20512000c01b000a0084005805700160e5c15a800b003e002c01c800b00f6005c0568001001a003c01888bc801f002c463400d801609b40058017015a00040f7800d07f20e5c03d8031052e26bc068801510710036005807b002e02b40008299136a00c44d240018032003c006800b004e007c007800d004e002c00080ad072e004c0468005117a00444d540138016003c00680270532230400980b501a50066007800d004e002c00e4013804e002c01c401186c628ec2a7400f80220ff40078299000a2702007c00f0023002c02b800b072e002c011801312ea006441b8011002e02b417d807b006e07bc45d4013801600440118019005200b403d800b105e005c05680ff002500b600583968053002c1cb801100460064005807b0016005c056803110720a5c0f780e68023006400280108047001400589ab00460064017801180160042011c0450043002c06480ea8023268c0058839002203aa00cc01900360084002800b01910086005802c8037002c1fe802c8033073c022400b80420064000817f00c6126400d800b0046001414c89fd1096270440489f913ee)) (q (ReplayFast.packedGroup 3 0x10c4155853b0742152c024809d061e0334158402180260664012401f803e04fc00d401f801614bc16681b1002602f405b88210676239200ec015023a005a003c017002a001c00e81f500b10076003807103f6095c130806d003700040374007800205fc0ac80710a5e001c1328553045601b403740198002029200bc015002e00540138544802f000401380a6802b000409a401380020182008c5450002029a007c005001b00040a3400b8002014c0bf8169058e10940e34009816a000409080010016002402980f100020d04000800b00a602f40068089105100360008009017a002c478805305f2144c29781b10ad2) (ReplayFast.packedGroup 2 0x90002000c0094001802201540a58005001a044c000802b00020014039800c8003003c00b801d000e005400c80010016007c48580b51409002e00d82cd0015006e031801f0042000400d813f0a5500860098001067600840cc82fd0362)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16523 : (runProg 6 (evenMask 217) (s16523,get4 s16523 0) p16523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h74 h75 h85 h89 h110 h114 h116 h117 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u52 := (R u116 Z2628 116)
  have u118 := (R u119 (R u117 (R u113 Z2708 113) 117) 119)
  have u125 := (R u119 (R u117 (R u113 Z2718 113) 117) 119)
  have u101 := (R u119 (R u117 (R u113 Z2719 113) 117) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s16523 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6818 u85 85) u89 89),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1359 u74 74),(R (R (R Z7707 u89 89) u101 101) u118 118),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u116 Z2672 116),Z5068⟩,⟨⟨Z336,(R Z7118 u89 89),Z336,Z336⟩,(R u96 Z1605 96),Z3158,Z5505⟩,⟨⟨Z658,(R Z7263 u74 74),Z658,Z658⟩,Z1950,Z3515,Z6042⟩,⟨⟨(R u116 Z1022 116),(R Z7509 u85 85),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u48 Z2254 48),Z3829,Z6424⟩⟩,⟨⟨⟨Z181,(R (R Z6906 u74 74) u89 89),Z181,Z181⟩,⟨(R u32 Z1431 32),(R Z7789 u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u119 Z2821 119),Z5177⟩,⟨⟨Z379,(R Z7193 u74 74),Z379,Z379⟩,(R u96 Z1657 96),(R u48 (R u32 Z3283 32) 48),Z5704⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z7404,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,(R u48 Z2044 48),Z3572,Z6134⟩,⟨⟨Z1133,(R (R Z7573 u85 85) u118 118),Z1133,Z1133⟩,Z2313,Z3871,(R Z6498 u89 89)⟩⟩,⟨⟨⟨Z262,Z6969,Z262,Z262⟩,(R (R Z1513 u85 85) u89 89),Z2962,Z5265⟩,⟨⟨(R u9 Z463 9),(R Z7218 u74 74),(R u9 Z463 9),(R u9 Z463 9)⟩,(R u51 Z1771 51),Z3372,Z5807⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7432 u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3644,(R Z6304 u85 85)⟩,⟨⟨(R u119 Z1192 119),(R (R Z7634 u85 85) u89 89),(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R u48 Z2402 48),Z4779,(R Z6598 u125 125)⟩⟩,⟨⟨⟨Z293,(R (R Z7041 u74 74) u85 85),Z293,Z293⟩,(R u96 Z1557 96),(R (R Z3046 u115 115) u121 121),Z5414⟩,⟨⟨Z565,(R (R (R Z7240 u74 74) u89 89) u101 101),Z565,Z565⟩,(R u116 Z1856 116),Z3451,Z5866⟩,⟨⟨Z936,Z7459,Z936,Z936⟩,(R (R Z2184 u74 74) u110 110),Z3741,(R Z6356 u85 85)⟩,⟨⟨(R u96 Z1247 96),(R Z7670 u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2465 48),Z4875,Z6724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6830 u89 89),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1386 u11 11),(R Z7716 u89 89),(R Z1386 u11 11),(R Z1386 u11 11)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z5101⟩,⟨⟨Z346,(R Z7126 u89 89),Z346,Z346⟩,(R u96 Z1644 96),Z3181,Z5583⟩,⟨⟨(R Z666 u73 73),(R (R Z7270 u74 74) u101 101),(R Z666 u73 73),(R Z666 u73 73)⟩,(R (R (R Z1974 u101 101) u110 110) u118 118),Z3522,Z6052⟩,⟨⟨Z1036,(R (R Z7514 u89 89) u101 101),Z1036,Z1036⟩,(R u48 Z2261 48),Z3842,(R (R Z6452 u85 85) u89 89)⟩⟩,⟨⟨⟨Z186,(R Z6910 u74 74),Z186,Z186⟩,⟨(R u96 Z1445 96),(R Z7801 u101 101),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u119 (R u117 Z2828 117) 119),Z5185⟩,⟨⟨Z400,(R (R Z7203 u74 74) u85 85),Z400,Z400⟩,(R (R Z1734 u2 2) u33 33),(R u112 (R u96 Z3309 96) 112),Z5720⟩,⟨⟨Z740,(R Z7411 u85 85),Z740,Z740⟩,(R u112 Z2058 112),Z3613,(R (R Z6190 u74 74) u89 89)⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z7581 u89 89),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,Z2334,Z3877,(R Z6524 u89 89)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6982 u89 89),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u32 Z1522 32),Z2988,Z5287⟩,⟨⟨Z471,(R Z7224 u74 74),Z471,Z471⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3378,Z5814⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7437 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2144,Z3663,Z6314⟩,⟨⟨(R u32 Z1209 32),(R (R Z7640 u85 85) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2410 48),Z4804,(R Z6624 u101 101)⟩⟩,⟨⟨⟨Z297,(R (R Z7045 u74 74) u101 101),Z297,Z297⟩,(R u32 Z1573 32),Z3052,Z5455⟩,⟨⟨(R Z617 u74 74),(R (R Z7246 u74 74) u89 89),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1873,Z3456,Z5872⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z7469 u118 118),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2217,Z3760,Z6376⟩,⟨⟨Z1315,(R Z7690 u89 89),Z1315,Z1315⟩,(R u112 Z2475 112),Z4910,(R (R Z6753 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R Z6836 u89 89),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u75 Z1406 75),(R Z7741 u101 101),(R u75 Z1406 75),(R u75 Z1406 75)⟩,Z2750,Z5140⟩,⟨⟨(R Z352 u67 67),(R Z7153 u118 118),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1648 96),(R (R Z3210 u110 110) u118 118),Z5649⟩,⟨⟨Z671,(R (R Z7277 u74 74) u125 125),Z671,Z671⟩,Z1990,Z3528,Z6066⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z7521 u89 89) u125 125),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,(R u112 Z2281 112),Z3860,(R (R Z6464 u85 85) u101 101)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6948 u89 89),(R Z191 u67 67),(R Z191 u67 67)⟩,Z1476,Z2840,Z5213⟩,⟨⟨Z405,(R (R Z7207 u74 74) u101 101),Z405,Z405⟩,Z1749,Z3331,Z5733⟩,⟨⟨(R Z749 u11 11),Z7416,(R Z749 u11 11),(R Z749 u11 11)⟩,(R u112 Z2071 112),Z3618,(R Z6208 u74 74)⟩,⟨⟨Z1148,(R (R Z7587 u89 89) u125 125),Z1148,Z1148⟩,(R u48 Z2350 48),Z3886,Z6544⟩⟩,⟨⟨⟨Z281,(R (R Z6987 u89 89) u118 118),Z281,Z281⟩,(R u32 Z1533 32),(R (R Z2997 u114 114) u121 121),Z5305⟩,⟨⟨(R u75 Z545 75),(R (R Z7228 u74 74) u85 85),(R u75 Z545 75),(R u75 Z545 75)⟩,Z1820,Z3392,Z5837⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7443 u89 89) u125 125),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2153,Z3670,Z6322⟩,⟨⟨(R u32 Z1218 32),(R Z7645 u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2430 112),Z4848,Z6647⟩⟩,⟨⟨⟨Z308,Z7068,Z308,Z308⟩,(R u32 Z1577 32),(R u116 Z3080 116),Z5478⟩,⟨⟨Z622,(R Z7250 u74 74),Z622,Z622⟩,Z1924,Z3467,(R Z5964 u74 74)⟩,⟨⟨Z992,(R Z7481 u118 118),Z992,Z992⟩,Z2227,Z3810,(R Z6398 u125 125)⟩,⟨⟨Z1333,(R (R Z7696 u89 89) u125 125),Z1333,Z1333⟩,(R u112 Z2483 112),Z4935,(R (R Z6759 u74 74) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z6883 u125 125),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1424 32),(R Z7774 u101 101),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R (R Z2757 u50 50) u53 53),Z5146⟩,⟨⟨Z359,(R Z7188 u74 74),Z359,Z359⟩,(R u96 Z1653 96),(R Z3260 u125 125),Z5678⟩,⟨⟨Z697,(R (R Z7292 u74 74) u125 125),Z697,Z697⟩,(R u119 Z2022 119),Z3559,(R Z6100 u125 125)⟩,⟨⟨Z1105,(R Z7551 u125 125),Z1105,Z1105⟩,Z2306,Z3864,(R Z6484 u85 85)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6960 u89 89),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1484,(R u119 (R u116 Z2873 116) 119),Z5256⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R (R Z7214 u74 74) u125 125),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,(R (R Z1759 u97 97) u114 114),Z3339,Z5746⟩,⟨⟨Z777,(R (R Z7423 u85 85) u89 89),Z777,Z777⟩,Z2084,Z3633,Z6294⟩,⟨⟨(R Z1173 u55 55),(R Z7605 u101 101),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u48 Z2361 48),Z4759,(R Z6568 u125 125)⟩⟩,⟨⟨⟨Z288,Z7007,Z288,Z288⟩,(R u96 Z1547 96),(R u51 Z3016 51),Z5310⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R (R (R Z7233 u74 74) u85 85) u118 118),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,Z1848,Z3399,Z5859⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z7453 u101 101),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2164,Z3712,Z6338⟩,⟨⟨(R u96 Z1235 96),(R (R Z7659 u85 85) u125 125),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2436 112),Z4857,(R Z6684 u118 118)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z7104,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u96 Z1599 96),Z3115,Z5486⟩,⟨⟨(R u9 Z630 9),(R (R Z7257 u74 74) u101 101),(R u9 Z630 9),(R u9 Z630 9)⟩,Z1931,Z3495,(R Z6012 u118 118)⟩,⟨⟨Z1016,Z7494,Z1016,Z1016⟩,(R u75 Z2231 75),Z3823,(R Z6405 u89 89)⟩,⟨⟨(R Z1355 u89 89),(R Z7702 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u51 (R u49 Z2589 49) 51),Z5028,(R Z6795 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R Z6822 u85 85),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1360,(R (R Z7710 u89 89) u101 101),Z1360,Z1360⟩,(R u116 Z2674 116),Z5071⟩,⟨⟨Z340,(R Z7119 u89 89),Z340,Z340⟩,(R u96 Z1606 96),Z3163,Z5508⟩,⟨⟨Z659,(R (R Z7264 u74 74) u125 125),Z659,Z659⟩,Z1963,Z3517,Z6044⟩,⟨⟨(R u116 Z1024 116),(R Z7510 u85 85),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u48 Z2255 48),Z3830,(R Z6432 u118 118)⟩⟩,⟨⟨⟨Z183,(R Z6907 u74 74),Z183,Z183⟩,⟨(R u32 Z1432 32),Z7794,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u119 Z2822 119),Z5178⟩,⟨⟨Z380,(R Z7195 u74 74),Z380,Z380⟩,(R u96 Z1658 96),(R u48 (R u32 Z3284 32) 48),Z5706⟩,⟨⟨Z724,(R Z7406 u118 118),Z724,Z724⟩,(R u48 Z2045 48),Z3585,(R Z6140 u101 101)⟩,⟨⟨Z1138,(R Z7578 u89 89),Z1138,Z1138⟩,Z2314,Z3873,(R Z6506 u89 89)⟩⟩,⟨⟨⟨Z263,(R (R Z6971 u85 85) u89 89),Z263,Z263⟩,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R Z2967 u50 50) u57 57),Z5266⟩,⟨⟨(R u9 Z465 9),(R (R Z7219 u74 74) u101 101),(R u9 Z465 9),(R u9 Z465 9)⟩,(R (R Z1787 u3 3) u33 33),Z3373,Z5809⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7434 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3649,(R Z6306 u89 89)⟩,⟨⟨(R u119 Z1193 119),(R (R (R Z7635 u85 85) u89 89) u101 101),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u48 Z2403 48),Z4782,(R Z6600 u125 125)⟩⟩,⟨⟨⟨Z294,(R (R Z7042 u74 74) u89 89),Z294,Z294⟩,(R u96 Z1558 96),(R (R Z3047 u115 115) u121 121),Z5417⟩,⟨⟨(R Z588 u11 11),(R (R Z7241 u74 74) u89 89),(R Z588 u11 11),(R Z588 u11 11)⟩,(R u116 Z1860 116),Z3452,Z5868⟩,⟨⟨(R u51 Z943 51),(R Z7460 u125 125),(R u51 Z943 51),(R u51 Z943 51)⟩,(R (R Z2188 u74 74) u110 110),Z3756,Z6364⟩,⟨⟨(R u9 Z1257 9),(R Z7671 u85 85),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u48 Z2471 48),Z4881,(R Z6750 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z6831 u89 89) u101 101),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u75 Z1394 75),(R (R Z7724 u89 89) u118 118),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u116 (R Z2679 u115 115) 116),Z5103⟩,⟨⟨(R Z347 u67 67),Z7130,(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1645 96),Z3182,Z5603⟩,⟨⟨(R Z667 u73 73),(R (R Z7273 u74 74) u118 118),(R Z667 u73 73),(R Z667 u73 73)⟩,(R (R (R Z1975 u101 101) u110 110) u118 118),Z3524,(R Z6056 u85 85)⟩,⟨⟨Z1044,(R Z7515 u89 89),Z1044,Z1044⟩,(R u112 Z2269 112),Z3854,(R Z6456 u85 85)⟩⟩,⟨⟨⟨Z187,(R (R Z6912 u74 74) u118 118),Z187,Z187⟩,⟨(R u96 Z1450 96),(R Z7825 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u119 (R u117 Z2829 117) 119),Z5186⟩,⟨⟨Z401,(R (R Z7204 u74 74) u89 89),Z401,Z401⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u112 (R u96 Z3310 96) 112),Z5721⟩,⟨⟨(R Z746 u11 11),(R Z7412 u89 89),(R Z746 u11 11),(R Z746 u11 11)⟩,(R u112 Z2061 112),Z3615,(R Z6198 u74 74)⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R Z7583 u89 89) u118 118),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R (R (R Z2342 u101 101) u110 110) u125 125),Z3880,(R Z6526 u89 89)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6983 u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u32 Z1523 32),(R (R Z2993 u114 114) u121 121),Z5290⟩,⟨⟨Z472,(R Z7225 u74 74),Z472,Z472⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3380,Z5815⟩,⟨⟨Z883,(R (R Z7439 u89 89) u118 118),Z883,Z883⟩,Z2145,Z3665,Z6316⟩,⟨⟨(R u32 Z1210 32),(R (R Z7641 u85 85) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2411 48),Z4808,(R (R Z6628 u101 101) u125 125)⟩⟩,⟨⟨⟨Z298,(R Z7046 u74 74),Z298,Z298⟩,(R u32 Z1574 32),(R Z3073 u52 52),Z5459⟩,⟨⟨Z618,(R (R (R Z7247 u74 74) u89 89) u125 125),Z618,Z618⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3458,(R Z5934 u118 118)⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z7471,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u75 Z2219 75),Z3762,(R Z6384 u118 118)⟩,⟨⟨Z1316,(R (R Z7692 u89 89) u118 118),Z1316,Z1316⟩,(R u112 Z2476 112),Z4916,(R Z6755 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6837 u89 89),Z141,Z141⟩,⟨(R Z1408 u89 89),(R Z7749 u118 118),(R Z1408 u89 89),(R Z1408 u89 89)⟩,Z2754,Z5143⟩,⟨⟨Z353,Z7156,Z353,Z353⟩,(R u96 Z1649 96),Z3211,Z5652⟩,⟨⟨Z676,(R (R Z7284 u74 74) u118 118),Z676,Z676⟩,(R u119 Z2009 119),Z3531,(R Z6072 u101 101)⟩,⟨⟨Z1095,(R Z7534 u118 118),Z1095,Z1095⟩,(R u112 Z2287 112),Z3861,(R Z6468 u85 85)⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6950,(R Z192 u67 67),(R Z192 u67 67)⟩,Z1479,(R (R Z2862 u52 52) u55 55),Z5224⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z7208 u74 74),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,Z1751,Z3333,Z5743⟩,⟨⟨(R u75 Z761 75),(R Z7418 u118 118),(R u75 Z761 75),(R u75 Z761 75)⟩,(R u112 Z2074 112),Z3619,(R (R Z6216 u74 74) u118 118)⟩,⟨⟨Z1151,Z7590,Z1151,Z1151⟩,(R u48 Z2351 48),Z4740,(R Z6552 u118 118)⟩⟩,⟨⟨⟨Z282,(R Z6990 u89 89),Z282,Z282⟩,(R u32 Z1534 32),(R Z2998 u114 114),Z5306⟩,⟨⟨(R u75 Z548 75),(R (R Z7229 u74 74) u85 85),(R u75 Z548 75),(R u75 Z548 75)⟩,Z1822,Z3393,Z5845⟩,⟨⟨Z920,Z7444,Z920,Z920⟩,Z2156,Z3672,Z6324⟩,⟨⟨(R u32 Z1219 32),(R (R Z7652 u85 85) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2431 112),Z4850,Z6648⟩⟩,⟨⟨⟨Z309,(R Z7084 u89 89),Z309,Z309⟩,(R u32 Z1578 32),Z3101,Z5479⟩,⟨⟨(R u9 Z624 9),(R (R Z7252 u74 74) u118 118),(R u9 Z624 9),(R u9 Z624 9)⟩,Z1925,Z3488,Z5994⟩,⟨⟨(R Z1012 u52 52),(R Z7488 u125 125),(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u75 Z2228 75),Z3813,(R Z6400 u125 125)⟩,⟨⟨Z1348,(R (R Z7697 u89 89) u101 101),Z1348,Z1348⟩,(R u112 Z2484 112),Z4957,(R Z6761 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6903 u74 74),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1425 32),(R Z7777 u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R (R Z2759 u50 50) u53 53),Z5147⟩,⟨⟨Z365,(R Z7189 u74 74),Z365,Z365⟩,(R u96 Z1654 96),Z3264,Z5679⟩,⟨⟨Z705,Z7398,Z705,Z705⟩,(R u119 Z2023 119),Z3560,(R Z6104 u74 74)⟩,⟨⟨Z1114,(R Z7559 u118 118),Z1114,Z1114⟩,Z2310,Z3866,(R Z6488 u85 85)⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z6962,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,Z1485,Z2946,Z5260⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z7215 u74 74) u85 85),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,(R (R Z1761 u97 97) u114 114),Z3341,Z5749⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7425 u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2110,Z3635,Z6298⟩,⟨⟨Z1180,(R Z7617 u125 125),Z1180,Z1180⟩,(R u48 Z2362 48),Z4763,(R Z6572 u101 101)⟩⟩,⟨⟨⟨Z289,Z7020,Z289,Z289⟩,(R u96 Z1548 96),Z3031,Z5312⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R (R Z7236 u74 74) u85 85),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,(R u116 Z1850 116),Z3433,Z5860⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z7454,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z2165,Z3713,(R Z6346 u125 125)⟩,⟨⟨(R u96 Z1238 96),(R (R Z7660 u85 85) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2456 48),Z4858,(R (R Z6688 u118 118) u125 125)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z7107 u85 85) u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1600 96),Z3121,Z5487⟩,⟨⟨(R u9 Z631 9),(R Z7258 u74 74),(R u9 Z631 9),(R u9 Z631 9)⟩,Z1934,Z3496,Z6020⟩,⟨⟨Z1017,(R (R Z7501 u85 85) u89 89),Z1017,Z1017⟩,(R u75 Z2235 75),Z3826,(R Z6407 u89 89)⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z7703 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u51 (R u49 Z2590 49) 51),Z5053,Z6803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),(R Z6826 u85 85),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1375,(R (R Z7713 u89 89) u118 118),Z1375,Z1375⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z5072⟩,⟨⟨Z341,(R (R Z7120 u89 89) u101 101),Z341,Z341⟩,(R u32 Z1629 32),Z3166,Z5537⟩,⟨⟨Z664,(R (R Z7265 u74 74) u101 101),Z664,Z664⟩,(R (R (R Z1971 u101 101) u110 110) u118 118),Z3519,Z6046⟩,⟨⟨(R u116 Z1025 116),(R Z7512 u89 89),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u48 Z2259 48),Z3831,Z6440⟩⟩,⟨⟨⟨Z184,(R Z6908 u74 74),Z184,Z184⟩,⟨Z1437,(R Z7796 u125 125),Z1437,Z1437⟩,(R u119 Z2823 119),Z5183⟩,⟨⟨Z383,(R Z7200 u74 74),Z383,Z383⟩,Z1712,(R u112 (R u96 Z3300 96) 112),Z5707⟩,⟨⟨Z738,Z7409,Z738,Z738⟩,(R u48 Z2048 48),Z3586,(R Z6152 u118 118)⟩,⟨⟨(R Z1142 u85 85),(R Z7579 u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2315,Z3874,(R Z6508 u89 89)⟩⟩,⟨⟨⟨Z267,(R Z6973 u85 85),Z267,Z267⟩,(R (R Z1516 u85 85) u125 125),Z2984,Z5267⟩,⟨⟨(R u9 Z466 9),(R Z7220 u74 74),(R u9 Z466 9),(R u9 Z466 9)⟩,Z1796,Z3375,Z5812⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7435 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3660,(R Z6308 u89 89)⟩,⟨⟨(R Z1195 u85 85),(R (R Z7636 u85 85) u89 89),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u48 Z2405 48),Z4800,(R (R Z6612 u101 101) u118 118)⟩⟩,⟨⟨⟨Z295,(R Z7043 u74 74),Z295,Z295⟩,(R u96 Z1559 96),(R (R Z3049 u115 115) u121 121),Z5436⟩,⟨⟨(R Z590 u11 11),(R (R (R Z7243 u74 74) u89 89) u118 118),(R Z590 u11 11),(R Z590 u11 11)⟩,(R u116 Z1863 116),Z3454,Z5870⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z7461 u101 101),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,Z2189,Z3758,Z6368⟩,⟨⟨(R (R Z1276 u17 17) u57 57),(R Z7688 u89 89),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,(R u112 Z2473 112),Z4900,(R Z6751 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z6832 u89 89),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1395,(R (R Z7725 u89 89) u118 118),Z1395,Z1395⟩,Z2748,Z5137⟩,⟨⟨(R Z348 u67 67),(R Z7145 u101 101),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1646 96),Z3184,Z5624⟩,⟨⟨(R Z669 u73 73),(R Z7275 u74 74),(R Z669 u73 73),(R Z669 u73 73)⟩,(R (R Z1976 u110 110) u118 118),Z3525,Z6062⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z7517 u89 89) u118 118),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R u112 Z2273 112),Z3858,(R Z6458 u85 85)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6915 u74 74),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1458 96),(R (R Z7848 u118 118) u125 125),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u119 Z2833 119),Z5189⟩,⟨⟨Z403,(R Z7205 u74 74),Z403,Z403⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3318,Z5723⟩,⟨⟨(R Z747 u11 11),Z7413,(R Z747 u11 11),(R Z747 u11 11)⟩,(R u112 Z2065 112),Z3616,(R (R Z6204 u74 74) u101 101)⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z7585 u89 89),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R (R Z2343 u101 101) u110 110),Z3881,(R (R Z6532 u89 89) u125 125)⟩⟩,⟨⟨⟨Z276,(R (R Z6984 u89 89) u101 101),Z276,Z276⟩,(R u32 Z1531 32),(R (R Z2994 u114 114) u121 121),Z5303⟩,⟨⟨Z475,(R (R Z7226 u74 74) u125 125),Z475,Z475⟩,Z1818,Z3384,Z5816⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7441 u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2146,Z3666,(R Z6318 u101 101)⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7642 u85 85) u89 89) u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2428 112),Z4811,(R Z6636 u118 118)⟩⟩,⟨⟨⟨Z299,(R (R Z7048 u74 74) u118 118),Z299,Z299⟩,(R u32 Z1575 32),(R Z3077 u52 52),Z5476⟩,⟨⟨(R u9 Z619 9),(R Z7248 u74 74),(R u9 Z619 9),(R u9 Z619 9)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3460,(R Z5951 u125 125)⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z7472,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u75 Z2224 75),Z3763,Z6392⟩,⟨⟨Z1317,(R Z7694 u89 89),Z1317,Z1317⟩,(R u112 Z2481 112),Z4926,(R (R Z6756 u74 74) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6856 u101 101),Z158,Z158⟩,⟨(R u32 Z1419 32),Z7752,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R (R Z2755 u50 50) u53 53),Z5144⟩,⟨⟨Z354,(R Z7165 u118 118),Z354,Z354⟩,(R u96 Z1650 96),Z3234,Z5658⟩,⟨⟨Z694,(R (R Z7285 u74 74) u118 118),Z694,Z694⟩,(R u119 Z2013 119),Z3533,Z6076⟩,⟨⟨Z1101,Z7536,Z1101,Z1101⟩,Z2295,Z3862,(R (R Z6474 u85 85) u118 118)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6957,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1482,(R (R Z2865 u52 52) u55 55),Z5230⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R (R Z7210 u74 74) u118 118),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,Z1753,Z3335,Z5744⟩,⟨⟨(R u75 Z768 75),Z7421,(R u75 Z768 75),(R u75 Z768 75)⟩,(R u112 Z2076 112),Z3620,(R Z6224 u74 74)⟩,⟨⟨Z1160,(R Z7600 u118 118),Z1160,Z1160⟩,(R u48 Z2352 48),Z4753,Z6560⟩⟩,⟨⟨⟨Z284,Z7002,Z284,Z284⟩,(R u32 Z1535 32),Z2999,Z5308⟩,⟨⟨(R u75 Z557 75),(R (R (R Z7230 u74 74) u85 85) u101 101),(R u75 Z557 75),(R u75 Z557 75)⟩,(R Z1844 u52 52),Z3394,Z5849⟩,⟨⟨Z923,Z7446,Z923,Z923⟩,Z2159,Z3677,(R Z6330 u118 118)⟩,⟨⟨(R u32 Z1221 32),(R (R Z7655 u85 85) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2432 112),Z4852,(R Z6652 u125 125)⟩⟩,⟨⟨⟨Z310,Z7088,Z310,Z310⟩,(R u32 Z1580 32),Z3108,Z5480⟩,⟨⟨(R u9 Z625 9),(R Z7255 u74 74),(R u9 Z625 9),(R u9 Z625 9)⟩,Z1929,Z3489,(R Z6000 u101 101)⟩,⟨⟨(R Z1014 u52 52),(R Z7489 u85 85),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z2229,Z3816,(R Z6402 u85 85)⟩,⟨⟨Z1351,(R Z7698 u89 89),Z1351,Z1351⟩,(R u112 Z2485 112),Z5001,(R Z6762 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6904 u74 74),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1426 32),Z7779,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u119 (R u117 Z2815 117) 119),Z5164⟩,⟨⟨Z377,(R (R Z7191 u74 74) u89 89),Z377,Z377⟩,(R u96 Z1655 96),(R u48 (R u32 Z3274 32) 48),Z5692⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z7400 u89 89),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,(R Z2025 u101 101),Z3564,Z6110⟩,⟨⟨Z1116,(R (R Z7567 u85 85) u89 89),Z1116,Z1116⟩,Z2311,Z3868,(R (R Z6492 u85 85) u125 125)⟩⟩,⟨⟨⟨Z247,Z6964,Z247,Z247⟩,Z1486,Z2958,Z5263⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R (R Z7216 u74 74) u89 89),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,(R (R Z1762 u97 97) u114 114),Z3352,Z5785⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7427 u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z2130 u97 97) u121 121),Z3639,Z6300⟩,⟨⟨(R u119 Z1181 119),(R Z7632 u125 125),(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u48 Z2363 48),Z4767,(R Z6584 u118 118)⟩⟩,⟨⟨⟨Z290,(R Z7039 u74 74),Z290,Z290⟩,(R u96 Z1549 96),Z3032,Z5362⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R Z7238 u74 74) u89 89),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,(R u116 Z1852 116),Z3434,Z5864⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z7456 u118 118),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z2170,Z3715,(R Z6348 u125 125)⟩,⟨⟨(R u96 Z1241 96),(R (R Z7664 u85 85) u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2457 48),Z4868,(R Z6712 u125 125)⟩⟩,⟨⟨⟨Z329,(R Z7111 u85 85),Z329,Z329⟩,(R u96 Z1601 96),(R (R Z3126 u53 53) u57 57),Z5493⟩,⟨⟨Z634,(R (R Z7260 u74 74) u118 118),Z634,Z634⟩,Z1943,Z3500,Z6024⟩,⟨⟨Z1018,(R Z7503 u85 85),Z1018,Z1018⟩,(R u48 Z2243 48),Z3827,Z6412⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R (R Z7704 u89 89) u125 125),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u51 (R u49 Z2591 49) 51),Z5056,Z6804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),(R Z6829 u89 89),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1383 u11 11),(R Z7715 u89 89),(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5093⟩,⟨⟨Z342,(R Z7121 u89 89),Z342,Z342⟩,(R u32 Z1642 32),Z3176,Z5557⟩,⟨⟨(R Z665 u73 73),(R (R (R Z7267 u74 74) u101 101) u118 118),(R Z665 u73 73),(R Z665 u73 73)⟩,(R (R Z1972 u101 101) u110 110),Z3521,Z6048⟩,⟨⟨(R u116 Z1031 116),(R Z7513 u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u48 Z2260 48),Z3832,(R Z6448 u125 125)⟩⟩,⟨⟨⟨Z185,(R (R Z6909 u74 74) u101 101),Z185,Z185⟩,⟨(R u96 Z1440 96),(R (R Z7798 u101 101) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u119 (R u117 Z2827 117) 119),Z5184⟩,⟨⟨Z386,(R Z7202 u74 74),Z386,Z386⟩,Z1723,(R u112 (R u96 Z3306 96) 112),Z5712⟩,⟨⟨Z739,(R Z7410 u125 125),Z739,Z739⟩,(R u48 Z2050 48),Z3589,(R Z6168 u125 125)⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z7580 u89 89) u101 101),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,Z2318,Z3875,(R (R Z6516 u89 89) u118 118)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R Z6975 u85 85),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(R u32 Z1520 32),Z2985,Z5284⟩,⟨⟨(R u9 Z469 9),(R (R Z7222 u74 74) u118 118),(R u9 Z469 9),(R u9 Z469 9)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3376,Z5813⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7436 u89 89) u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2136,Z3661,Z6310⟩,⟨⟨(R u32 Z1203 32),(R (R (R Z7638 u85 85) u89 89) u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2408 48),Z4802,(R Z6620 u101 101)⟩⟩,⟨⟨⟨Z296,(R Z7044 u74 74),Z296,Z296⟩,(R u96 Z1560 96),(R (R Z3051 u115 115) u121 121),Z5453⟩,⟨⟨Z591,(R (R Z7245 u74 74) u89 89),Z591,Z591⟩,Z1866,Z3455,Z5871⟩,⟨⟨Z967,(R Z7466 u101 101),Z967,Z967⟩,(R Z2212 u11 11),Z3759,(R Z6372 u101 101)⟩,⟨⟨Z1307,(R (R Z7689 u89 89) u101 101),Z1307,Z1307⟩,(R u112 Z2474 112),Z4903,(R (R Z6752 u74 74) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R Z6834 u89 89) u118 118),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u75 Z1403 75),(R (R Z7732 u89 89) u125 125),(R u75 Z1403 75),(R u75 Z1403 75)⟩,Z2749,Z5139⟩,⟨⟨(R Z351 u67 67),(R Z7150 u101 101),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1647 96),(R (R (R Z3208 u110 110) u118 118) u125 125),Z5645⟩,⟨⟨(R Z670 u73 73),(R Z7276 u74 74),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1977,Z3527,Z6064⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7520 u89 89),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,(R u112 Z2279 112),Z3859,(R Z6460 u85 85)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6946,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1466,(R u119 (R Z2838 u115 115) 119),Z5192⟩,⟨⟨Z404,(R Z7206 u74 74),Z404,Z404⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3328,Z5727⟩,⟨⟨Z748,(R Z7415 u101 101),Z748,Z748⟩,(R u112 Z2067 112),Z3617,(R Z6206 u74 74)⟩,⟨⟨(R Z1147 u118 118),(R Z7586 u89 89),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R (R (R Z2345 u101 101) u110 110) u125 125),Z3885,(R Z6540 u101 101)⟩⟩,⟨⟨⟨Z277,(R Z6985 u89 89),Z277,Z277⟩,(R u32 Z1532 32),(R (R Z2996 u114 114) u121 121),Z5304⟩,⟨⟨(R u75 Z544 75),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u75 Z544 75),(R u75 Z544 75)⟩,Z1819,Z3388,Z5834⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7442 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2150,Z3668,(R Z6320 u101 101)⟩,⟨⟨(R u32 Z1216 32),(R Z7643 u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2429 112),Z4812,Z6645⟩⟩,⟨⟨⟨Z300,(R Z7051 u74 74),Z300,Z300⟩,(R u32 Z1576 32),(R Z3078 u52 52),Z5477⟩,⟨⟨Z621,(R (R Z7249 u74 74) u101 101),Z621,Z621⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3462,Z5956⟩,⟨⟨Z989,(R Z7473 u125 125),Z989,Z989⟩,Z2226,Z3764,Z6396⟩,⟨⟨Z1327,(R Z7695 u89 89),Z1327,Z1327⟩,(R u112 Z2482 112),Z4932,(R Z6757 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6868 u125 125),Z159,Z159⟩,⟨(R u32 Z1420 32),(R Z7769 u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R (R Z2756 u50 50) u53 53),Z5145⟩,⟨⟨Z356,Z7170,Z356,Z356⟩,(R u96 Z1651 96),(R Z3235 u55 55),Z5661⟩,⟨⟨Z695,(R Z7290 u74 74),Z695,Z695⟩,(R u119 Z2020 119),Z3536,(R Z6084 u118 118)⟩,⟨⟨Z1102,(R Z7544 u101 101),Z1102,Z1102⟩,Z2305,Z3863,(R (R Z6476 u85 85) u118 118)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6959 u85 85),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1483,(R Z2866 u52 52),Z5233⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R Z7213 u74 74),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,Z1756,Z3337,Z5745⟩,⟨⟨Z774,(R Z7422 u125 125),Z774,Z774⟩,Z2083,Z3632,(R Z6226 u74 74)⟩,⟨⟨Z1162,(R Z7604 u125 125),Z1162,Z1162⟩,(R u48 Z2360 48),Z4757,Z6564⟩⟩,⟨⟨⟨Z287,(R Z7004 u118 118),Z287,Z287⟩,(R u96 Z1546 96),(R u51 Z3004 51),Z5309⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R Z7231 u74 74) u85 85),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,(R u116 Z1847 116),Z3397,Z5852⟩,⟨⟨Z926,Z7451,Z926,Z926⟩,Z2162,Z3708,(R Z6332 u118 118)⟩,⟨⟨(R u96 Z1229 96),(R Z7658 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2433 112),Z4854,(R Z6680 u118 118)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R Z7096 u89 89),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u32 Z1582 32),Z3109,Z5484⟩,⟨⟨Z628,(R (R Z7256 u74 74) u125 125),Z628,Z628⟩,Z1930,Z3491,Z6004⟩,⟨⟨(R Z1015 u52 52),(R Z7490 u89 89),(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u75 Z2230 75),Z3817,(R Z6404 u85 85)⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z7700 u89 89) u118 118),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u112 (R Z2487 u110 110) 112),Z5007,(R Z6781 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z178,(R (R Z6905 u74 74) u85 85),Z178,Z178⟩,⟨(R u32 Z1430 32),(R Z7781 u125 125),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u119 (R u117 Z2817 117) 119),Z5167⟩,⟨⟨Z378,(R Z7192 u74 74),Z378,Z378⟩,(R u96 Z1656 96),(R u48 (R u32 Z3280 32) 48),Z5700⟩,⟨⟨(R Z721 u110 110),Z7402,(R Z721 u110 110),(R Z721 u110 110)⟩,(R u48 Z2039 48),Z3566,Z6116⟩,⟨⟨Z1121,(R Z7571 u85 85),Z1121,Z1121⟩,Z2312,Z3870,(R Z6496 u89 89)⟩⟩,⟨⟨⟨Z261,(R Z6966 u118 118),Z261,Z261⟩,Z1489,Z2959,Z5264⟩,⟨⟨(R u9 Z460 9),(R Z7217 u74 74),(R u9 Z460 9),(R u9 Z460 9)⟩,(R (R Z1763 u97 97) u114 114),Z3357,Z5788⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7431 u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2131 u73 73) u97 97),Z3641,(R Z6302 u85 85)⟩,⟨⟨Z1191,(R (R Z7633 u85 85) u89 89),Z1191,Z1191⟩,(R u48 Z2364 48),Z4773,Z6592⟩⟩,⟨⟨⟨Z291,(R Z7040 u74 74),Z291,Z291⟩,(R u96 Z1556 96),Z3044,Z5368⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R (R Z7239 u74 74) u89 89),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,(R u116 Z1854 116),Z3437,Z5865⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z7458,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R Z2183 u110 110),Z3716,Z6352⟩,⟨⟨(R u96 Z1244 96),(R (R Z7665 u85 85) u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2462 48),Z4871,(R Z6720 u89 89)⟩⟩,⟨⟨⟨Z330,(R Z7116 u85 85),Z330,Z330⟩,(R u96 Z1603 96),(R (R Z3130 u53 53) u57 57),Z5501⟩,⟨⟨(R u9 Z637 9),(R Z7262 u74 74),(R u9 Z637 9),(R u9 Z637 9)⟩,Z1946,Z3510,(R Z6036 u74 74)⟩,⟨⟨(R u116 Z1019 116),(R (R Z7504 u85 85) u101 101),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u48 Z2248 48),Z3828,(R Z6420 u101 101)⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R (R Z7705 u89 89) u101 101),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u116 Z2671 116),Z5062,(R Z6807 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16523 ok16523)
