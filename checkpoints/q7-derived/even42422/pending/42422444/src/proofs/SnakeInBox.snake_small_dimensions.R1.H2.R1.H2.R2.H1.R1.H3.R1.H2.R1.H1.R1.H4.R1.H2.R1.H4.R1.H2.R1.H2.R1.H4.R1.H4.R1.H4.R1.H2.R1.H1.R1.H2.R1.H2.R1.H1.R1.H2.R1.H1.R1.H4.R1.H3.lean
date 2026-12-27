import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s34429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227987) (lf 1098956382189453326) (lf 57349)) (node (lf 1368103) (lf 1144026466477916236) (lf 1368103) (lf 1368103)) (node (lf 12322848423588720623630) (lf 6641611579735509680158) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16175112365) (lf 1157532865903755278) (lf 16175112365) (lf 16175112365))) (node (node (lf 900812294652502148) (lf 810737552788455440) (lf 10067181590) (lf 900812294652502148)) (node (lf 11879702673) (lf 8043492064049366286352) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726246480931749908) (lf 9150485872852442087464) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204444672243) (lf 13154656324) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 79724190736521) (lf 774708756708950046) (lf 1126015366704283686) (lf 79724190736521)) (node (lf 12685058205) (lf 7379472332187444281368) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 8043600170231632674868) (lf 5973286937) (lf 5973286937)) (node (lf 1056889) (lf 630578721601978376) (lf 1056889) (lf 1056889))) (node (node (lf 84626873552489231146975240) (lf 900815593925050414) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 117661570228418) (lf 9297915703657241051164) (lf 117661570228418) (lf 117661570228418)) (node (lf 14967070935) (lf 9150539936938691559502) (lf 14967070935) (lf 14967070935)) (node (lf 3490079) (lf 9076545758776975998988) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 945837291111481364) (lf 4630585349)) (node (lf 26940786647049) (lf 981902377450422358) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972559) (lf 7527091324072197799966) (lf 14966972559) (lf 14966972559)) (node (lf 17114456239) (lf 891794094777704468) (lf 17114456239) (lf 17114456239))) (node (node (lf 95117487743115) (lf 1144003925214478352) (lf 1098960780235964438) (lf 95117487743115)) (node (lf 103366442524820) (lf 7527091316375616405520) (lf 103366442524820) (lf 103366442524820)) (node (lf 134704470204565) (lf 9298122875837170237480) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445145505848) (lf 2048161) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 115458788458643) (lf 981874339568369694) (lf 13556842570) (lf 115458788458643)) (node (lf 1441222253261226016) (lf 9371756720948718764056) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 6107586635) (lf 7896161325630509187124) (lf 6107586635) (lf 6107586635)) (node (lf 3449251) (lf 6124994647185017716744) (lf 3449251) (lf 3449251))) (node (node (lf 7969822190145161576584) (lf 918833290969448500) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 972891882211819716) (lf 7896017197248293535772) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 761937) (lf 9298276037806919712880) (lf 761937) (lf 761937)) (node (lf 3326251) (lf 945832894541742092) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 135249863294996) (lf 4764803079)) (node (lf 1417261) (lf 1144050655733727352) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 8043744273325080887326) (lf 14027448465) (lf 14027448465)) (node (lf 16846348531) (lf 882787994900373526) (lf 16846348531) (lf 16846348531))) (node (node (lf 7527046286980976582788) (lf 918823944382414872) (lf 945863679390810148) (lf 7527046286980976582788)) (node (lf 135802505322663) (lf 6641530511643681980440) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215052822) (lf 8855247897879028072492) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139654890217714) (lf 1098987171535028294) (lf 139654890217714) (lf 139654890217714))) (node (node (lf 117110136316053) (lf 918841537642201128) (lf 891820485338775620) (lf 117110136316053)) (node (lf 1614019) (lf 7822347312344609701912) (lf 1614019) (lf 1614019)) (node (lf 6241869909) (lf 8043681236124437119030) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 107761266884616) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489035404) (lf 927841589735833654) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 981896882577490058) (lf 8043699236229295472668) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1810593) (lf 909815644542287880) (lf 1810593) (lf 1810593)) (node (lf 3506497) (lf 1107963581577854990) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 9076897043945958047764) (lf 40134926082057)) (node (lf 11745419407) (lf 7379400270195359711248) (lf 11745419407) (lf 11745419407)) (node (lf 120410953375891) (lf 6715425583125804515368) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641074869) (lf 6979616801) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113810124955787) (lf 819744752848519196) (lf 11140923430) (lf 113810124955787)) (node (lf 8120639541) (lf 7600770210677578252312) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 7896161321232462676012) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549821) (lf 1098993766457311314) (lf 16980549821) (lf 16980549821))) (node (node (lf 10256777044239291973655) (lf 900814494413422636) (lf 9002920943954426413126) (lf 10256777044239291973655)) (node (lf 8412634141899923931268) (lf 7600770212876601507868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832803997) (lf 9150539933640156676168) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 7305550241306580729868) (lf 3408153) (lf 3408153))) (node (node (lf 270367) (lf 981894680869027912) (lf 270367) (lf 270367)) (node (lf 14832738507) (lf 6346436652957855711262) (lf 14832738507) (lf 14832738507)) (node (lf 974953) (lf 882782501436162060) (lf 974953) (lf 974953)) (node (lf 3244363) (lf 16778379278) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 82473304375316) (lf 1335429)) (node (lf 2751782919) (lf 963883583041880142) (lf 2751782919) (lf 2751782919)) (node (lf 114912858300559) (lf 8043564129339985739806) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980418765) (lf 88520216346638) (lf 16980418765) (lf 16980418765))) (node (node (lf 13624270987) (lf 900827137522073616) (lf 7305793441184017317910) (lf 13624270987)) (node (lf 16174686381) (lf 7379454313390888255504) (lf 16174686381) (lf 16174686381)) (node (lf 121510330785989) (lf 7822338313941447966760) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672183) (lf 13557309514) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 114908697059465) (lf 810737553727979550) (lf 115461874925636) (lf 114908697059465)) (node (lf 16980091037) (lf 7895981166252251250712) (lf 16980091037) (lf 16980091037)) (node (lf 16711885015) (lf 9150485879449511854132) (lf 16711885015) (lf 16711885015)) (node (lf 2105593) (lf 7453124191697502322696) (lf 2105593) (lf 2105593))) (node (node (lf 84628054252200188107194376) (lf 954858789453594670) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 57729259986953) (lf 7379472334386467536924) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967038159) (lf 9298140911126400680014) (lf 14967038159) (lf 14967038159)) (node (lf 3227941) (lf 115458116829196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3441009) (lf 137448885878804) (lf 2483200005)) (node (lf 89464347826477860678582280) (lf 1135024764781297750) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436465225) (lf 7822320294045380313118) (lf 5436465225) (lf 5436465225)) (node (lf 17047339182) (lf 945837291111456788) (lf 17047339182) (lf 17047339182))) (node (node (lf 112711552835723) (lf 878288798956634136) (lf 945847186716147748) (lf 112711552835723)) (node (lf 1098981675520925844) (lf 8043681215233716191248) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 9002984002601856041108) (lf 9298239969427482083368) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775325369) (lf 909834887673495620) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46732801155093) (lf 1134996726899245086) (lf 14093713490) (lf 46732801155093)) (node (lf 1564833) (lf 9371765728147973521432) (lf 1564833) (lf 1564833)) (node (lf 138003542139083) (lf 9371900851529957670964) (lf 138003542139083) (lf 138003542139083)) (node (lf 3358983) (lf 7748308125674411048968) (lf 3358983) (lf 3358983))) (node (node (lf 745501) (lf 954870335466537012) (lf 745501) (lf 745501)) (node (lf 972891882211819656) (lf 7527091322972686172188) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 729121) (lf 630578723279699976) (lf 729121) (lf 729121)) (node (lf 3359023) (lf 6124985643284297842702) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617434119) (lf 3539321) (lf 882786897804951572) (lf 2617434119)) (node (lf 1351106279510409228) (lf 6346364587667236257808) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16174948553) (lf 9150566932148176764958) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 91262015537185) (lf 2007157) (lf 2007157))) (node (node (lf 43433863553039) (lf 963859940656201752) (lf 108858631045156) (lf 43433863553039)) (node (lf 1107989974287311014) (lf 7822122132363240767512) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415303) (lf 7527091331768779194412) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 945866977925742625) (lf 2072701) (lf 2072701))) (node (node (lf 7822230220957885309074) (lf 963862690173468712) (lf 909834883848290372) (lf 7822230220957885309074)) (node (lf 1613893) (lf 8855392002071987912728) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 8043699250522946633782) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 9127657480) (lf 3440913) (lf 3440913))) (node (node (lf 1302559) (lf 1080963977066709046) (lf 1302559) (lf 1302559)) (node (lf 51132458688581) (lf 7896161312436369653788) (lf 51132458688581) (lf 51132458688581)) (node (lf 1712289) (lf 1098966828892192776) (lf 1712289) (lf 1712289)) (node (lf 3227973) (lf 7748380186566983991310) (lf 3227973) (lf 3227973)))) (node (node (node (lf 84122371432581) (lf 3539327) (lf 945838390623109142) (lf 84122371432581)) (node (lf 3288719405) (lf 7895909104260166680592) (lf 3288719405) (lf 3288719405)) (node (lf 8929188018558074372242) (lf 7896017203845363302440) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9150688575524852891828) (lf 141303619682340) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 927828394321764490) (lf 927831143905607708) (lf 7748515307749944885286) (lf 927828394321764490)) (node (lf 12416639157) (lf 8855148807692109463576) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 9371909854331165917228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210015311880286) (lf 141303619682408) (lf 210015311880286) (lf 210015311880286))) (node (node (lf 100615985504407) (lf 927836092177694764) (lf 1126015368851767366) (lf 100615985504407)) (node (lf 47834058006599) (lf 8855148809891132719132) (lf 47834058006599) (lf 47834058006599)) (node (lf 9298154428528259072156) (lf 9298122893429356281928) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3522841) (lf 666609713080860684) (lf 3522841) (lf 3522841))) (node (node (lf 1319071) (lf 1135017068199903304) (lf 1319071) (lf 1319071)) (node (lf 114912724033677) (lf 7379454321087469649950) (lf 114912724033677) (lf 114912724033677)) (node (lf 974887) (lf 76972793536524) (lf 974887) (lf 974887)) (node (lf 3391821) (lf 9076680867865308987406) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 675621314945531924) (lf 1597579)) (node (lf 100066833784994) (lf 1144027565989544014) (lf 100066833784994) (lf 100066833784994)) (node (lf 122609439695047) (lf 7527082316872943042590) (lf 122609439695047) (lf 122609439695047)) (node (lf 138554573095116) (lf 88520618442772) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 42333143965709) (lf 954870333050617872) (lf 9076680872263355498518) (lf 42333143965709)) (node (lf 1482805) (lf 7895963147455695224848) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 8855364989270316662824) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310192311) (lf 852001) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 114910844559497) (lf 900827138461597726) (lf 16778821700) (lf 114910844559497)) (node (lf 12819226783) (lf 7527055291976643887128) (lf 12819226783) (lf 12819226783)) (node (lf 14564368537) (lf 8855355988668131672116) (lf 14564368537) (lf 14564368537)) (node (lf 3227907) (lf 5534689829625983565832) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462601) (lf 981891932828155950) (lf 101715094462601) (lf 101715094462601)) (node (lf 99135754527527676485877768) (lf 8043555121041219354652) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14966972575) (lf 9150566961834990714964) (lf 14966972575) (lf 14966972575)) (node (lf 3375401) (lf 16778362892) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10000343173) (lf 3539313) (lf 747678908983590932) (lf 10000343173)) (node (lf 828759099802173576) (lf 1080983770423492698) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7583965261) (lf 9150485867354883948574) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161131920359472) (lf 141297177133076) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 112711552868493) (lf 878296495538143256) (lf 13288128548) (lf 112711552868493)) (node (lf 65424633159703) (lf 8043735258429244735504) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470487) (lf 7600842279266732589100) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812229816) (lf 1098986069003108385) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10182981046451145187332) (lf 783718705078321192) (lf 16375513192) (lf 10182981046451145187332)) (node (lf 1548449) (lf 7896107267041817853976) (lf 1548449) (lf 1548449)) (node (lf 138003407855819) (lf 9371909858729212428340) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211529) (lf 882780298319003656) (lf 3211529) (lf 3211529))) (node (node (lf 1946329101) (lf 981891933230809140) (lf 1946329101) (lf 1946329101)) (node (lf 181424653697099) (lf 7822320292945868685340) (lf 181424653697099) (lf 181424653697099)) (node (lf 1827037) (lf 74769206878216) (lf 1827037) (lf 1827037)) (node (lf 3359031) (lf 666610817155891214) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3391869) (lf 891794097059708948) (lf 1122313)) (node (lf 1433647) (lf 7600743184681767469072) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 9372062969021915398174) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 1318948) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9961593105864873598982) (lf 1134996726496591896) (lf 1108000964973576228) (lf 9961593105864873598982)) (node (lf 1107989974220062870) (lf 9297861658262689251352) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804653068499) (lf 7896107278036934131756) (lf 135804653068499) (lf 135804653068499)) (node (lf 208915800236124) (lf 1098989367538040865) (lf 208915800236124) (lf 208915800236124))) (node (node (lf 1237015) (lf 1080956280485314600) (lf 945863680867319876) (lf 1237015)) (node (lf 46734412128261) (lf 8855401009271242670104) (lf 46734412128261) (lf 46734412128261)) (node (lf 6241755165) (lf 9371900852629469298742) (lf 6241755165) (lf 6241755165)) (node (lf 3178773) (lf 7748515291257270468616) (lf 3178773) (lf 3178773))) (node (node (lf 10551960966121102950414) (lf 918844286085726280) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 12249052440094493458444) (lf 8043744272225569259548) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1876131) (lf 666609712879534092) (lf 1876131) (lf 1876131)) (node (lf 3211591) (lf 1125991175837499406) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110511187370117) (lf 878287698908119056) (lf 7305658333195195957270) (lf 110511187370117)) (node (lf 3288703017) (lf 6346391609265000529936) (lf 3288703017) (lf 3288703017)) (node (lf 48933972369477) (lf 7527091329569755938856) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 11141390374) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187857) (lf 981874339434151964) (lf 7748524314949199642662) (lf 1187857)) (node (lf 12416622761) (lf 6346436649659320827928) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 7527082325669036064814) (lf 5973401685) (lf 5973401685)) (node (lf 140204578889919) (lf 141304023384180) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 118209782210711) (lf 963877534184423468) (lf 945866979402203210) (lf 118209782210711)) (node (lf 5839118407) (lf 6346436651858344083484) (lf 5839118407) (lf 5839118407)) (node (lf 8523604059) (lf 7896161338824648720460) (lf 8523604059) (lf 8523604059)) (node (lf 3391773) (lf 1125981280098484236) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 954875282128011340) (lf 1368227) (lf 1368227)) (node (lf 13758931085) (lf 6420241643651337650206) (lf 13758931085) (lf 13758931085)) (node (lf 8121032745) (lf 78067741761550) (lf 8121032745) (lf 8121032745)) (node (lf 3539277) (lf 891790798524825614) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 747678904554389524) (lf 1089541)) (node (lf 31338833174565) (lf 1080980469741125716) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197967) (lf 8043591150937750011934) (lf 13893197967) (lf 13893197967)) (node (lf 138553767592108) (lf 747678910661312532) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 9887797112474236461060) (lf 981891930814890000) (lf 9076689879462610255894) (lf 9887797112474236461060)) (node (lf 1387172460663054372) (lf 8043555114444149587984) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 134704738771093) (lf 9298113868637915480104) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144050111280234678) (lf 16375619700) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7674638256168252833928) (lf 954852741804097566) (lf 134153707094086) (lf 7674638256168252833928)) (node (lf 466977) (lf 7527082313574408159256) (lf 466977) (lf 466977)) (node (lf 9150562459341049888920) (lf 8043708256622689763380) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3318163) (lf 7231790284410349322248) (lf 3318163) (lf 3318163))) (node (node (lf 119307280490633) (lf 819754099167117364) (lf 119307280490633) (lf 119307280490633)) (node (lf 110514274869385) (lf 6715425576528734748700) (lf 110514274869385) (lf 110514274869385)) (node (lf 778321) (lf 8855419057754612645974) (lf 778321) (lf 778321)) (node (lf 3522857) (lf 891789699013197836) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221666949) (lf 3342709) (lf 111060607123476) (lf 13221666949)) (node (lf 828759099802173576) (lf 1144034165206794330) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7583965201) (lf 9150512888952648220702) (lf 7583965201) (lf 7583965201)) (node (lf 16174948529) (lf 82465788272662) (lf 16174948529) (lf 16174948529))) (node (node (lf 7526974222789667537028) (lf 878300893584719896) (lf 16375513124) (lf 7526974222789667537028)) (node (lf 101717107859607) (lf 5829873772398985314328) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 7600869300864496861228) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204713140443) (lf 909835987185123398) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 117108257235091) (lf 878301994170105896) (lf 16779214964) (lf 117108257235091)) (node (lf 2105529) (lf 9371846792941266337816) (lf 2105529) (lf 2105529)) (node (lf 1126021967399051466) (lf 9371927873127721943092) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3244301) (lf 7231871349203642138632) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 1144013272338382900) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410282221707) (lf 9298059818845317169180) (lf 120410282221707) (lf 120410282221707)) (node (lf 1826977) (lf 10805641224) (lf 1826977) (lf 1826977)) (node (lf 3375425) (lf 675618016410648590) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13745036271621) (lf 3506557) (lf 945837292588253204) (lf 13745036271621)) (node (lf 11879702695) (lf 9297843639466133225488) (lf 11879702695) (lf 11879702695)) (node (lf 185823505580115) (lf 7822194198753371848744) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028083) (lf 108862456250404) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 96217938927759) (lf 756694358065217564) (lf 107763280150566) (lf 96217938927759)) (node (lf 3825655833) (lf 6420178589958019465240) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 7896125292435443646508) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245757) (lf 1157560357721391178) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 47832447000599) (lf 783720904101576748) (lf 137452107661380) (lf 47832447000599)) (node (lf 1459212463857246212) (lf 6420178592157042720796) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16980353243) (lf 8043708267617806041160) (lf 16980353243) (lf 16980353243)) (node (lf 3211543) (lf 945830695518486536) (lf 3211543) (lf 3211543))) (node (node (lf 999903581619609750) (lf 954873083104755784) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 114912724082829) (lf 9150566931048665137180) (lf 114912724082829) (lf 114912724082829)) (node (lf 133056209371298) (lf 141296639705100) (lf 133056209371298) (lf 133056209371298)) (node (lf 3457353) (lf 115458251046926) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110512261243017) (lf 878294295977984016) (lf 107762206408726) (lf 110512261243017)) (node (lf 7583703081) (lf 7526983229984559317008) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158293) (lf 7822320299542938452008) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440148023) (lf 909818394999078950) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907356971112272592904) (lf 1134996726765027356) (lf 9002920926362240368678) (lf 82209907356971112272592904)) (node (lf 16711622825) (lf 7895963151853741735960) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 9298239972726016966702) (lf 5973385289) (lf 5973385289)) (node (lf 17114783935) (lf 5460866824533992112136) (lf 17114783935) (lf 17114783935))) (node (node (lf 963870386419859607) (lf 1116987276527599660) (lf 1108000964973756498) (lf 963870386419859607)) (node (lf 118211393167559) (lf 7600815248872875294748) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054815) (lf 9371909871923351961676) (lf 6376054815) (lf 6376054815)) (node (lf 3522845) (lf 891789696731217932) (lf 3522845) (lf 3522845))) (node (node (lf 29140078338053) (lf 981896882039767116) (lf 29140078338053) (lf 29140078338053)) (node (lf 52232104534087) (lf 7600833264370896437278) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129453998121) (lf 9529729038) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457359) (lf 9076707889463073259534) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 17314136068) (lf 3277139) (lf 1107963581578412046) (lf 17314136068)) (node (lf 30239724216359) (lf 954876381639639118) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322848423588720590862) (lf 7379481342685233922078) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16980517069) (lf 891801246435426318) (lf 16980517069) (lf 16980517069))) (node (node (lf 900812294652559497) (lf 878300893047848976) (lf 134150485868566) (lf 900812294652559497)) (node (lf 16174686383) (lf 8855148803294062952464) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400518164) (lf 9298059825442386935848) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775538391) (lf 13288128545) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 97316511015053) (lf 878296495940796446) (lf 1107976775717945382) (lf 97316511015053)) (node (lf 16980091061) (lf 7527046284777389129752) (lf 16980091061) (lf 16980091061)) (node (lf 8120901657) (lf 9371765743541136310324) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 5534662808028219293704) (lf 1056881) (lf 1056881))) (node (node (lf 84628054144109948558278664) (lf 900827139535339566) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1646665) (lf 9371702679952213475356) (lf 1646665) (lf 1646665)) (node (lf 14967070927) (lf 9298113889528636407886) (lf 14967070927) (lf 14967070927)) (node (lf 3522847) (lf 107761535320076) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 81370840072212) (lf 1409392645)) (node (lf 57727649128485) (lf 1080981569252753494) (lf 57727649128485) (lf 57727649128485)) (node (lf 8191291231262545068174) (lf 7822239229252087496734) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17047617742) (lf 891801246838079508) (lf 17047617742) (lf 17047617742))) (node (node (lf 112709673787531) (lf 734172511369134104) (lf 1107967979624923158) (lf 112709673787531)) (node (lf 134153036562613) (lf 7600959357463881646096) (lf 134153036562613) (lf 134153036562613)) (node (lf 9003002018649834406084) (lf 9371909852132142661672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955257345633878072) (lf 2105594) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1220629) (lf 981891931754414110) (lf 134153975529546) (lf 1220629)) (node (lf 1564861) (lf 7527091320773662916632) (lf 1564861) (lf 1564861)) (node (lf 12765570287955625001034) (lf 8043735278220454035508) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3482023) (lf 82472499068936) (lf 3482023) (lf 3482023))) (node (node (lf 7969822190145161560200) (lf 918841538447507508) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7969930299079227113608) (lf 8043591149838238384156) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1056861) (lf 88520082333708) (lf 1056861) (lf 1056861)) (node (lf 3391789) (lf 1098955282677825548) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 16778428436) (lf 1543626759)) (node (lf 3288703013) (lf 5756068777307456864272) (lf 3288703013) (lf 3288703013)) (node (lf 14027432137) (lf 9150548917749667250206) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 909809593067249686) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 927831143637172248) (lf 107759119400996) (lf 1171471)) (node (lf 135802505322647) (lf 7379400274593406222360) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 9150395803058917769260) (lf 119311441748167) (lf 119311441748167)) (node (lf 139654890217690) (lf 1107994370789785670) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 117110136348821) (lf 927833893154439208) (lf 9002902928456405270596) (lf 117110136348821)) (node (lf 1630403) (lf 7896134288639582126104) (lf 1630403) (lf 1630403)) (node (lf 6241869901) (lf 9371846809433940754486) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 108860778528776) (lf 3244303) (lf 3244303))) (node (node (lf 990895282853224596) (lf 954863187500105782) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 981897982089117834) (lf 9371864809538799108124) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1777873) (lf 74773770280968) (lf 1777873) (lf 1777873)) (node (lf 3522881) (lf 91268994875406) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760533807327459983364) (lf 3441023) (lf 1126034057194274836) (lf 79791760533807327459983364)) (node (lf 12819226767) (lf 7526974222785304559632) (lf 12819226767) (lf 12819226767)) (node (lf 133605361344659) (lf 7379508369780556333096) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513108) (lf 10805379108) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 113811198697611) (lf 900809546141335580) (lf 134151559610406) (lf 113811198697611)) (node (lf 3825541145) (lf 7822131139562495524888) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571270) (lf 8043735273822407524396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980353213) (lf 1108000967859552338) (lf 16980353213) (lf 16980353213))) (node (node (lf 10256777044239291965446) (lf 900827139401121836) (lf 1126010970805190726) (lf 10256777044239291965446)) (node (lf 8412670170696942895236) (lf 7822131141761518780444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980353229) (lf 9298113886230101524552) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 7453124193896525578252) (lf 3424537) (lf 3424537))) (node (node (lf 270365) (lf 1080973872671359048) (lf 270365) (lf 270365)) (node (lf 121509793849485) (lf 6420223629252828135454) (lf 121509793849485) (lf 121509793849485)) (node (lf 860231) (lf 891789696731193356) (lf 860231) (lf 860231)) (node (lf 3260747) (lf 7748515294555805351950) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 7231799298206673846292) (lf 1597573)) (node (lf 3154436103) (lf 981897979403911246) (lf 3154436103) (lf 3154436103)) (node (lf 14027448519) (lf 9297942726354516951070) (lf 14027448519) (lf 14027448519)) (node (lf 16980418733) (lf 141296774479886) (lf 16980418733) (lf 16980418733))) (node (node (lf 111060205011083) (lf 918823943845543952) (lf 7748515298953851863062) (lf 111060205011083)) (node (lf 11879653521) (lf 7527028265980833103888) (lf 11879653521) (lf 11879653521)) (node (lf 134705007206611) (lf 7896125290236420390952) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775308983) (lf 17248632906) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 114910844559503) (lf 878300893987373086) (lf 13154189380) (lf 114910844559503)) (node (lf 12819292335) (lf 8043555118842196099096) (lf 12819292335) (lf 12819292335)) (node (lf 14564384921) (lf 9371846808334429126708) (lf 14564384921) (lf 14564384921)) (node (lf 2105585) (lf 7748272096877392019464) (lf 2105585) (lf 2105585))) (node (node (lf 84122774184073) (lf 963865988708352046) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729259970569) (lf 7527046286976412385308) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587351) (lf 9298239990318203011150) (lf 17114587351) (lf 17114587351)) (node (lf 3260709) (lf 9396092940) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 91269397528596) (lf 4630683653)) (node (lf 89464347826477860678565896) (lf 1144031964036055126) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7583965263) (lf 7896107270340352737310) (lf 7583965263) (lf 7583965263)) (node (lf 62129454063665) (lf 945844442366623764) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112709673787525) (lf 756694357796782104) (lf 91266444738596) (lf 112709673787525)) (node (lf 1499191) (lf 8855337954478412857360) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 9372062974519473537064) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641107641) (lf 945863679390810145) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 29139004465157) (lf 1144003926154002462) (lf 134154512400466) (lf 29139004465157)) (node (lf 2105535) (lf 7527172385566955733016) (lf 2105535) (lf 2105535)) (node (lf 122610245066955) (lf 8043744285419708792884) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 9076473698983914684424) (lf 3383707) (lf 3383707))) (node (node (lf 745503) (lf 963869287243235380) (lf 745503) (lf 745503)) (node (lf 972891882211803272) (lf 7822239228152575868956) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1056849) (lf 725157614459142152) (lf 1056849) (lf 1056849)) (node (lf 3522863) (lf 81373390077966) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 9002893894868871446548) (lf 4764917767)) (node (lf 11879686285) (lf 6420151563962208682000) (lf 11879686285) (lf 11879686285)) (node (lf 14027399313) (lf 9298140884738121613342) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867093) (lf 91270269943844) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43433863667727) (lf 981874339165716504) (lf 1107994367903711268) (lf 43433863667727)) (node (lf 1107989974287310998) (lf 7895909108658213191704) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441649815) (lf 7822239236948668891180) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711438235534524508) (lf 945866983227408458) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 7822230218758660702340) (lf 963877533915988008) (lf 9002920942854914785348) (lf 7822230218758660702340)) (node (lf 46734412161093) (lf 9298113859841822457880) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 9371864823832450269238) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 134149546344456) (lf 3457297) (lf 3457297))) (node (node (lf 2080563215) (lf 1116992774085738550) (lf 2080563215) (lf 2080563215)) (node (lf 42336231399437) (lf 8043735265026314502172) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445732885817342951584) (lf 1107974028146950152) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260741) (lf 747675610448707598) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92918464454789) (lf 734170311808974864) (lf 82470351699990) (lf 92918464454789)) (node (lf 3288719401) (lf 8043483056850111528976) (lf 3288719401) (lf 3288719401)) (node (lf 8929206032956583854226) (lf 8043591156435308150824) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298262528114529304756) (lf 135247849357345) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 927837190414786698) (lf 954852741669879836) (lf 882796793409601574) (lf 927837190414786698)) (node (lf 12416639145) (lf 9150296712871999160344) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061472918) (lf 8855419034664868462636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720445434923499614) (lf 141303753916520) (lf 1720445434923499614) (lf 1720445434923499614))) (node (node (lf 118208171548823) (lf 954857689941966892) (lf 1098987168515031110) (lf 118208171548823)) (node (lf 5302198343) (lf 9150296715071022415900) (lf 5302198343) (lf 5302198343)) (node (lf 1826911) (lf 9150566955237920948296) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 81373255860236) (lf 3244315) (lf 3244315))) (node (node (lf 1319069) (lf 1144024267454660680) (lf 1319069) (lf 1319069)) (node (lf 14027432077) (lf 7822176178857304195102) (lf 14027432077) (lf 14027432077)) (node (lf 581671) (lf 88520082128908) (lf 581671) (lf 581671)) (node (lf 3440973) (lf 1126007668512161806) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 9002686729286012026900) (lf 1335443)) (node (lf 100067236438178) (lf 963886879429279828) (lf 100067236438178) (lf 100067236438178)) (node (lf 13893198023) (lf 7600869293167915466782) (lf 13893198023) (lf 13893198023)) (node (lf 138554573095084) (lf 141297176576020) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 42334217707533) (lf 963859940119330832) (lf 1126007669049032726) (lf 42334217707533)) (node (lf 31339638464533) (lf 9297915697060171284496) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319253) (lf 9298086847040151207976) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144050661371822294) (lf 1319016) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 7674566190327676371080) (lf 918823944785068062) (lf 111063962566726) (lf 7674566190327676371080)) (node (lf 17114325167) (lf 7822203197156533583896) (lf 17114325167) (lf 17114325167)) (node (lf 16711885001) (lf 9150503893848021368884) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 666607514057605128) (lf 3252619) (lf 3252619))) (node (node (lf 119307280507017) (lf 1116988376039227438) (lf 119307280507017) (lf 119307280507017)) (node (lf 99135754527527676485861384) (lf 9371720694350722990108) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114587295) (lf 9298140914424935563348) (lf 17114587295) (lf 17114587295)) (node (lf 3408169) (lf 1126007668377944076) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221568645) (lf 3178869) (lf 9002758786880050085908) (lf 13221568645)) (node (lf 101166882300070) (lf 1117012565295038554) (lf 101166882300070) (lf 101166882300070)) (node (lf 5436448785) (lf 7896125284738862252062) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161131920359472) (lf 1098959680723755028) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 112711552835717) (lf 783715955561054232) (lf 13556596772) (lf 112711552835717)) (node (lf 1396146674501730326) (lf 8855391997673941401616) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 65426781003847) (lf 6715425585324827770924) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315055288) (lf 1107993268392067105) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10182981059645284720644) (lf 810740302842593320) (lf 16509747304) (lf 10182981059645284720644)) (node (lf 2105533) (lf 8043681219631762702360) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029675210) (lf 8855419039062914973748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 891787497707962376) (lf 3326217) (lf 3326217))) (node (node (lf 6241361941) (lf 1080962877555081268) (lf 6241361941) (lf 6241361941)) (node (lf 181425459003467) (lf 7896107269240841109532) (lf 181425459003467) (lf 181425459003467)) (node (lf 1827033) (lf 88519813136392) (lf 1827033) (lf 1827033)) (node (lf 3424567) (lf 9002677718788222386190) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 9002902902068126203924) (lf 13745036271623)) (node (lf 3154436111) (lf 7822104113566684741648) (lf 3154436111) (lf 3154436111)) (node (lf 50033618231379) (lf 6641602578033813061672) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156768852) (lf 1056804) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 87420906365067) (lf 1144003925751349272) (lf 137453047005220) (lf 87420906365067)) (node (lf 1515577) (lf 9371648634557661675544) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 8043681230626878980140) (lf 122609976631447) (lf 122609976631447)) (node (lf 1711438235534524508) (lf 1098989370558283850) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 17044108140551) (lf 1116985077504344104) (lf 9076743947946906239044) (lf 17044108140551)) (node (lf 1459212463857270853) (lf 9298239960631389061144) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369885) (lf 9371909859828724056118) (lf 8389369885) (lf 8389369885)) (node (lf 3277077) (lf 882780300735184904) (lf 3277077) (lf 3277077))) (node (node (lf 122606218043535) (lf 918844288233209928) (lf 122606218043535) (lf 122606218043535)) (node (lf 12249052440094493409292) (lf 8855401011470265925660) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1990851) (lf 666609719321985036) (lf 1990851) (lf 1990851)) (node (lf 3342663) (lf 107761669537806) (lf 3342663) (lf 3342663)))) (node (node (node (lf 92919001391241) (lf 734173610343907344) (lf 7748380190965030502422) (lf 92919001391241)) (node (lf 3288702993) (lf 6420178585559972954128) (lf 3288702993) (lf 3288702993)) (node (lf 51132995625029) (lf 7822239234749645635624) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827109511255) (lf 11141128230) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9346855575561) (lf 981891931620196380) (lf 891803992664358950) (lf 9346855575561)) (node (lf 12416622745) (lf 6641584554839210524696) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 7600959373956556062766) (lf 5973401673) (lf 5973401673)) (node (lf 17114816735) (lf 137455463571574) (lf 17114816735) (lf 17114816735))) (node (node (lf 819742003801809042) (lf 981879287706239020) (lf 9002956974950468698186) (lf 819742003801809042)) (node (lf 5302181895) (lf 6641584557038233780252) (lf 5302181895) (lf 5302181895)) (node (lf 6376087583) (lf 8043735291414593568844) (lf 6376087583) (lf 6376087583)) (node (lf 3440925) (lf 82472767504396) (lf 3440925) (lf 3440925))) (node (node (lf 29140078370853) (lf 954875284275494988) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832738445) (lf 6641602572536254922782) (lf 14832738445) (lf 14832738445)) (node (lf 7047028777) (lf 88520215789582) (lf 7047028777) (lf 7047028777)) (node (lf 3359055) (lf 9002902898769591320590) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 872488965) (lf 3440993) (lf 9932406804) (lf 872488965)) (node (lf 22542605918217) (lf 1117009266760155220) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972615) (lf 9150395795362336374814) (lf 14966972615) (lf 14966972615)) (node (lf 17114734799) (lf 10805739540) (lf 17114734799) (lf 17114734799))) (node (node (lf 9887797121270329483268) (lf 1080953530431176720) (lf 7748542320551616135190) (lf 9887797121270329483268)) (node (lf 1387172460663054356) (lf 7379481334988652527632) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 134705007206597) (lf 9371900844932887904296) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 16509747233) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 954870333990141982) (lf 135253218738246) (lf 10134659219)) (node (lf 1056825) (lf 7822230218754297856024) (lf 1056825) (lf 1056825)) (node (lf 1794139) (lf 8855364995867386429492) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 7748299118475156291592) (lf 3326211) (lf 3326211))) (node (node (lf 119309428007049) (lf 878301994975412276) (lf 119309428007049) (lf 119309428007049)) (node (lf 114912455614601) (lf 7379508363183486566428) (lf 114912455614601) (lf 114912455614601)) (node (lf 1056863) (lf 9150566962934502342742) (lf 1056863) (lf 1056863)) (node (lf 3162411) (lf 9002902897670079692812) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 115458653700116) (lf 1006706695)) (node (lf 101166882300040) (lf 1117024659922944112) (lf 101166882300040) (lf 101166882300040)) (node (lf 14027448525) (lf 7896161313535881281566) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 88520752660502) (lf 16577896691) (lf 16577896691))) (node (node (lf 7527046280383705464964) (lf 819744752580083736) (lf 16509747236) (lf 7527046280383705464964)) (node (lf 135802102669479) (lf 6198808653873847435288) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 7822230229749414133804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139105067229403) (lf 945864784204152902) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 99516339626131) (lf 900812295390167080) (lf 16779231350) (lf 99516339626131)) (node (lf 1450145) (lf 7600977376260437671960) (lf 1450145) (lf 1450145)) (node (lf 1126020867820241098) (lf 7527172402059630149686) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260685) (lf 7305658325498614562824) (lf 3260685) (lf 3260685))) (node (node (lf 121508719730837) (lf 900819991971561526) (lf 121508719730837) (lf 121508719730837)) (node (lf 981897982156300482) (lf 9371846795140289593372) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1810649) (lf 1157532865501102088) (lf 1810649) (lf 1810649)) (node (lf 3408193) (lf 747675606019506190) (lf 3408193) (lf 3408193)))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 1126015365496324116) (lf 22541666230281)) (node (lf 11879702671) (lf 5829873768000938803216) (lf 11879702671) (lf 11879702671)) (node (lf 185823505596499) (lf 7895981175048344272936) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028053) (lf 111055640756257) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113810124972175) (lf 774708756574732316) (lf 108862791794726) (lf 113810124972175)) (node (lf 8120639543) (lf 6641539518842936737816) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 8043699245025388494892) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980599005) (lf 141301337882706) (lf 16980599005) (lf 16980599005))) (node (node (lf 47832447049751) (lf 810742501865848876) (lf 9076897070334237114436) (lf 47832447049751)) (node (lf 117111747322053) (lf 6641539521041959993372) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853149) (lf 8855365006862502707272) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 9076743914961557405704) (lf 3227927) (lf 3227927))) (node (node (lf 999903581619609742) (lf 954873085252239432) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 121509793849541) (lf 9298140883638609985564) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007269) (lf 747686058225090572) (lf 2007269) (lf 2007269)) (node (lf 3490121) (lf 9530310670) (lf 3490121) (lf 3490121)))) (node (node (node (lf 756688309946753156) (lf 774708755769425936) (lf 108861718052886) (lf 756688309946753156)) (node (lf 7583703057) (lf 7600770206279531741200) (lf 7583703057) (lf 7583703057)) (node (lf 64327135043605) (lf 7896107275837910876200) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 91266444738593) (lf 8523800631) (lf 8523800631))) (node (node (lf 82209907429036952849072140) (lf 1144003926019784732) (lf 1126010968657707046) (lf 82209907429036952849072140)) (node (lf 16711622809) (lf 9371702677753190219800) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 7527091336166825705524) (lf 8120901717) (lf 8120901717)) (node (lf 9445881521099733975230) (lf 630578717038575624) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963870386419851410) (lf 1144008874291871788) (lf 9076897078030818508882) (lf 963870386419851410)) (node (lf 963883583378350274) (lf 7822176177757792567324) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523604047) (lf 9371927886321861476428) (lf 8523604047) (lf 8523604047)) (node (lf 3359007) (lf 76972793561100) (lf 3359007) (lf 3359007))) (node (node (lf 1315075283132653572) (lf 1080976071694614604) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 43435743043599) (lf 7822194193255813709854) (lf 43435743043599) (lf 43435743043599)) (node (lf 66527500509225) (lf 10805690382) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539279) (lf 945833994053369870) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 1138821) (lf 3293523) (lf 675621310382129172) (lf 1138821)) (node (lf 25841275035655) (lf 954876383787122766) (lf 25841275035655) (lf 25841275035655)) (node (lf 114912858300615) (lf 7527055295275178770462) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517037) (lf 909815644944941070) (lf 16980517037) (lf 16980517037))) (node (node (lf 9597722763) (lf 819744752043212816) (lf 135249997512726) (lf 9597722763)) (node (lf 11879686313) (lf 9297870661063897497616) (lf 11879686313) (lf 11879686313)) (node (lf 119311307530437) (lf 9371846801737359360040) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775538359) (lf 13288874054) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 114908697059469) (lf 783715955963707422) (lf 108864805060676) (lf 114908697059469)) (node (lf 12684992669) (lf 7600833261072361553944) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 7822320306140008218676) (lf 14564384981) (lf 14564384981)) (node (lf 2105599) (lf 6124958618387998687240) (lf 2105599) (lf 2105599))) (node (node (lf 84628054252200188107210772) (lf 918829992434565166) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 57729259987013) (lf 6641602571436743295004) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114587355) (lf 8855419053356566134862) (lf 17114587355) (lf 17114587355)) (node (lf 3178789) (lf 108861046964236) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 1098959680723779604) (lf 2483134469)) (node (lf 57727112224777) (lf 1080981571400237142) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 8043600158137004769310) (lf 1712209) (lf 1712209)) (node (lf 17047617710) (lf 909808493555621908) (lf 17047617710) (lf 17047617710))) (node (node (lf 95118293049483) (lf 878287699444989976) (lf 11140382756) (lf 95118293049483)) (node (lf 134152768102548) (lf 7822320286348798918672) (lf 134152768102548) (lf 134152768102548)) (node (lf 8117540287063797563540) (lf 9371927866530652176424) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775554777) (lf 891820483057057825) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 29139004497941) (lf 1080953531370700830) (lf 135253487173706) (lf 29139004497941)) (node (lf 1564857) (lf 7822239225953552613400) (lf 1564857) (lf 1564857)) (node (lf 121510733439179) (lf 8855392017465150701620) (lf 121510733439179) (lf 121510733439179)) (node (lf 3514795) (lf 7231799291609604079624) (lf 3514795) (lf 3514795))) (node (node (lf 253981) (lf 927840490224205876) (lf 253981) (lf 253981)) (node (lf 936859236700815496) (lf 9371756723147742019612) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 761889) (lf 16778535041) (lf 761889) (lf 761889)) (node (lf 3457325) (lf 1107962482066784268) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617368583) (lf 3473785) (lf 7305793440084505690132) (lf 2617368583)) (node (lf 3020201997) (lf 5829855753602429288464) (lf 3020201997) (lf 3020201997)) (node (lf 16174948557) (lf 9298122870339612098590) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 945838390623084566) (lf 16846315731) (lf 16846315731))) (node (node (lf 25840603766799) (lf 954852741401444376) (lf 1098986069003108388) (lf 25840603766799)) (node (lf 135801968320663) (lf 7526974227183351070744) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415315) (lf 9371756731943835041836) (lf 135804250415315) (lf 135804250415315)) (node (lf 138555311407322) (lf 1157560357452955718) (lf 138555311407322) (lf 138555311407322))) (node (node (lf 6641530511650192507012) (lf 954855490918711336) (lf 9076689904751377694788) (lf 6641530511650192507012)) (node (lf 1663171) (lf 8855364980474223640600) (lf 1663171) (lf 1663171)) (node (lf 8389369947) (lf 7600977392753112088630) (lf 8389369947) (lf 8389369947)) (node (lf 3375377) (lf 111059801817096) (lf 3375377) (lf 3375377))) (node (node (lf 990895282853224588) (lf 963870386754863158) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1679437) (lf 8043708243428550230044) (lf 1679437) (lf 1679437)) (node (lf 1777825) (lf 88519813693448) (lf 1777825) (lf 1777825)) (node (lf 3547567) (lf 7305658328797149446158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 10066624534) (lf 79791760605864921497911300)) (node (lf 855780697969049742) (lf 7600761199080276983824) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8929206034056162730178) (lf 7527082322370501181480) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618513076) (lf 17247830052) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 113811198828687) (lf 918823944650850332) (lf 135251071254566) (lf 113811198828687)) (node (lf 8120639529) (lf 7895918115857467949080) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 9371900847131911159852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345000124) (lf 137453047005217) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 87421443301523) (lf 918828892922937388) (lf 945864780378947654) (lf 87421443301523)) (node (lf 8412670172895966150788) (lf 7895918118056491204636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832738461) (lf 8043744296414825070664) (lf 14832738461) (lf 14832738461)) (node (lf 3473689) (lf 7748272099076415275020) (lf 3473689) (lf 3473689))) (node (node (lf 270361) (lf 1080973874818842696) (lf 270361) (lf 270361)) (node (lf 13758980237) (lf 6641584558137745408030) (lf 13758980237) (lf 13758980237)) (node (lf 860199) (lf 891801246301208588) (lf 860199) (lf 860199)) (node (lf 3293515) (lf 882783599270068238) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 7453160227091591118868) (lf 1204363)) (node (lf 100617059377319) (lf 981897981551394894) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858267791) (lf 6715425577628246376478) (lf 114912858267791) (lf 114912858267791)) (node (lf 15369609389) (lf 1098966829294845966) (lf 15369609389) (lf 15369609389))) (node (node (lf 1155085) (lf 927831143100301328) (lf 882787997316579350) (lf 1155085)) (node (lf 16174686377) (lf 7600815242275805528080) (lf 16174686377) (lf 16174686377)) (node (lf 121510330785941) (lf 8043699242826365239336) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204310421719) (lf 14093533217) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 97316510998665) (lf 819744752982736926) (lf 134153572876356) (lf 97316510998665)) (node (lf 12819292319) (lf 9371720692151699734552) (lf 12819292319) (lf 12819292319)) (node (lf 14564368585) (lf 7822338320538517733428) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 639585920856735752) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 963877534318641198) (lf 101715094462613) (lf 101715094462613)) (node (lf 57729796874249) (lf 7822194192156302082076) (lf 57729796874249) (lf 57729796874249)) (node (lf 14967038111) (lf 9298276019115222040654) (lf 14967038111) (lf 14967038111)) (node (lf 3309861) (lf 134149814779916) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 7231871355800711905300) (lf 4630814725)) (node (lf 97318121824393) (lf 1144031966183538774) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465169) (lf 8043681222930297585694) (lf 5436465169) (lf 5436465169)) (node (lf 1657395039200673872) (lf 945837294265974804) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 95118293082253) (lf 878294296514854936) (lf 1107976775717404708) (lf 95118293082253)) (node (lf 31339772698647) (lf 9150485859658302554128) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 6641611587432091074604) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153058410315284696) (lf 945863682545041476) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46732801187861) (lf 774711505823563816) (lf 135254024044626) (lf 46732801187861)) (node (lf 1548473) (lf 7600959361861928157208) (lf 1548473) (lf 1548473)) (node (lf 138003676356819) (lf 8855401024664405458996) (lf 138003676356819) (lf 138003676356819)) (node (lf 3424519) (lf 747672307484622856) (lf 3424519) (lf 3424519))) (node (node (lf 155037179559964) (lf 963877534721294388) (lf 155037179559964) (lf 155037179559964)) (node (lf 1663051) (lf 8043600157037493141532) (lf 1663051) (lf 1663051)) (node (lf 663585) (lf 725160912994074632) (lf 663585) (lf 663585)) (node (lf 3391797) (lf 7305577264003856629774) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 9076680871163843870740) (lf 4765048839)) (node (lf 12684992653) (lf 6641512492847125954576) (lf 12684992653) (lf 12684992653)) (node (lf 16174948497) (lf 9371927861033094037534) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867061) (lf 91268122460196) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9961448981879765196806) (lf 1080953530968047640) (lf 137452510068772) (lf 9961448981879765196806)) (node (lf 1107986675685179542) (lf 8043483061248158040088) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804250415255) (lf 8043600165833586163756) (lf 135804250415255) (lf 135804250415255)) (node (lf 208915800236148) (lf 111061479784522) (lf 208915800236148) (lf 208915800236148))) (node (node (lf 7822230220957683957892) (lf 981877088682983464) (lf 9076707919149887209540) (lf 7822230220957683957892)) (node (lf 42336097181701) (lf 9371900836136794882072) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241820701) (lf 8043708257722201391158) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 135249057988616) (lf 3490065) (lf 3490065))) (node (node (lf 6375596055) (lf 1135007172595253302) (lf 6375596055) (lf 6375596055)) (node (lf 12249052440094493458500) (lf 8855392004271011168284) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1990885) (lf 639588115115261964) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 9002758783581515202574) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110510650499205) (lf 878285499884830736) (lf 1107967979624366102) (lf 110510650499205)) (node (lf 3288719377) (lf 9150287701274697891856) (lf 3288719377) (lf 3288719377)) (node (lf 8929206034056095482002) (lf 9371756729744811786280) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040562678857908) (lf 135250735710244) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 927837191354318991) (lf 954870333855924252) (lf 9002893904764476096550) (lf 927837191354318991)) (node (lf 12416639129) (lf 9297870665461944008728) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 9371927868729675431980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816759) (lf 17249026152) (lf 17114816759) (lf 17114816759))) (node (node (lf 118209782161559) (lf 954870334929666092) (lf 1107994367903989830) (lf 118209782161559)) (node (lf 5839069255) (lf 9297870667660967264284) (lf 5839069255) (lf 5839069255)) (node (lf 6376087639) (lf 9298239987019668127816) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 7231790286609372577804) (lf 3277083) (lf 3277083))) (node (node (lf 1319065) (lf 1144024269602144328) (lf 1319065) (lf 1319065)) (node (lf 14832738501) (lf 7895963155152276619294) (lf 14832738501) (lf 14832738501)) (node (lf 7584161865) (lf 1107974028415385612) (lf 7584161865) (lf 7584161865)) (node (lf 3457357) (lf 7453376396575170412558) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 9076473705580984451092) (lf 1597587)) (node (lf 1384489) (lf 981901277938794580) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 7822230222052832739358) (lf 113813078204559) (lf 113813078204559)) (node (lf 131956697825452) (lf 747678904554364948) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 42334217805837) (lf 963877532305375248) (lf 7748524306153106620438) (lf 42334217805837)) (node (lf 64324987297813) (lf 6641602564839673528336) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 7896161319033439420456) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371822262) (lf 16375513121) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 7674638256168252850316) (lf 918841536971112478) (lf 115462009143366) (lf 7674638256168252850316)) (node (lf 17114325151) (lf 6715425574329711493144) (lf 17114325151) (lf 17114325151)) (node (lf 14564270233) (lf 9371864822732938641460) (lf 14564270233) (lf 14564270233)) (node (lf 3260675) (lf 6124985639985762959368) (lf 3260675) (lf 3260675))) (node (node (lf 119309428007063) (lf 1135002774548742190) (lf 119309428007063) (lf 119309428007063)) (node (lf 114912455614661) (lf 7379481341585722294300) (lf 114912455614661) (lf 114912455614661)) (node (lf 778333) (lf 9298239993616737894484) (lf 778333) (lf 778333)) (node (lf 3424553) (lf 7453376395475658784780) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000375941) (lf 3277173) (lf 107762072190996) (lf 10000375941)) (node (lf 96768366002312) (lf 1135026963804553306) (lf 96768366002312) (lf 96768366002312)) (node (lf 7583965257) (lf 8043699237328807100446) (lf 7583965257) (lf 7583965257)) (node (lf 1974481) (lf 1107974028952256532) (lf 1974481) (lf 1974481))) (node (node (lf 112711552966797) (lf 878297595049787416) (lf 14093533220) (lf 112711552966797)) (node (lf 1396180759429439510) (lf 9150539902853831098384) (lf 1396180759429439510) (lf 1396180759429439510)) (node (lf 47834326425623) (lf 7379508371979579588652) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410180837560) (lf 137452108128324) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10182981059645553156100) (lf 878300894658461736) (lf 2048104) (lf 10182981059645553156100)) (node (lf 1515697) (lf 8855337958876459368472) (lf 1515697) (lf 1515697)) (node (lf 999920078253867210) (lf 9150566944242804670516) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178765) (lf 74773770305544) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875768844) (lf 1116991674574110772) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 181425459019851) (lf 8043681221830785957916) (lf 181425459019851) (lf 181425459019851)) (node (lf 1827025) (lf 747672307484598280) (lf 1827025) (lf 1827025)) (node (lf 3522871) (lf 82472901722126) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666164743) (lf 3441021) (lf 9076689878363098628116) (lf 22541666164743)) (node (lf 1360113478899384334) (lf 7895891089861657165840) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1522266157846528083) (lf 6715389554328785485864) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675405039931916340) (lf 107756703219745) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 96216999387275) (lf 734173611149213724) (lf 135247849914404) (lf 96216999387275)) (node (lf 3825655861) (lf 6198817661073102192664) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 9371846803936382615596) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599029) (lf 1157559258209747018) (lf 16980599029) (lf 16980599029))) (node (node (lf 30238650343447) (lf 1134999476013858856) (lf 1126015368717549636) (lf 30238650343447)) (node (lf 1459208065542299652) (lf 6198817663272125448220) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14832853205) (lf 9371927874227233570870) (lf 14832853205) (lf 14832853205)) (node (lf 3293461) (lf 891787499989942280) (lf 3293461) (lf 3293461))) (node (node (lf 855771900802154638) (lf 927851485340483656) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 114912724082885) (lf 9371909845535072895004) (lf 114912724082885) (lf 114912724082885)) (node (lf 1990819) (lf 675616912134291468) (lf 1990819) (lf 1990819)) (node (lf 3375433) (lf 108861181181966) (lf 3375433) (lf 3375433)))) (node (node (node (lf 110511187435657) (lf 878288798419763216) (lf 747680008495218710) (lf 110511187435657)) (node (lf 7583703085) (lf 6641539514444890226704) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158341) (lf 7896026211044618059816) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511223) (lf 891803996489564198) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 44531361882121) (lf 1080953531236483100) (lf 9002902911963730853926) (lf 44531361882121)) (node (lf 16711622837) (lf 6715371531134182948888) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 9150485876150976970798) (lf 8120901719) (lf 8120901719)) (node (lf 17114816703) (lf 141304023400566) (lf 17114816703) (lf 17114816703))) (node (node (lf 963857191877664914) (lf 981891932693938220) (lf 1098989367538286666) (lf 963857191877664914)) (node (lf 5839052807) (lf 7379454319987958022172) (lf 5839052807) (lf 5839052807)) (node (lf 6376054863) (lf 9371900864724097204300) (lf 6376054863) (lf 6376054863)) (node (lf 3473693) (lf 747674506507878412) (lf 3473693) (lf 3473693))) (node (node (lf 24741763391493) (lf 963882481382768716) (lf 24741763391493) (lf 24741763391493)) (node (lf 8117504253868195217548) (lf 7379472335485979164702) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642313) (lf 78073982910478) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408207) (lf 9076689875064563744782) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1409359877) (lf 3473761) (lf 882786895388770324) (lf 1409359877)) (node (lf 57727112241189) (lf 1135023665269669972) (lf 57727112241189) (lf 57727112241189)) (node (lf 122609439662223) (lf 9297969747952281223198) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114734767) (lf 882786895388745748) (lf 17114734767) (lf 17114734767))) (node (node (lf 9887797121271134789636) (lf 1116982327450206224) (lf 9002956946363166375958) (lf 9887797121271134789636)) (node (lf 11363716797751741415444) (lf 7527082309176361648144) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 121510330671253) (lf 8043744278822639026216) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440393833) (lf 16510099574) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161191059) (lf 963859941058854942) (lf 16778838086) (lf 14161191059)) (node (lf 401441) (lf 7896017195049270280216) (lf 401441) (lf 401441)) (node (lf 6241869899) (lf 9150512901047276126260) (lf 6241869899) (lf 6241869899)) (node (lf 3350935) (lf 666607518621007880) (lf 3350935) (lf 3350935))) (node (node (lf 6789122479188201341064) (lf 900818892459933748) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 119310502125705) (lf 7527082315773431414812) (lf 119310502125705) (lf 119310502125705)) (node (lf 778273) (lf 9298140915524447191126) (lf 778273) (lf 778273)) (node (lf 3244331) (lf 7748542315054057996300) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543577607) (lf 3375481) (lf 9932963860) (lf 1543577607)) (node (lf 385069) (lf 1135039058432458864) (lf 385069) (lf 385069)) (node (lf 14027448521) (lf 8043735266125826129950) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 747680004065992726) (lf 16846332147) (lf 16846332147))) (node (node (lf 7527046286980976582794) (lf 900809545872900120) (lf 2048036) (lf 7527046286980976582794)) (node (lf 135802102669463) (lf 6346382606463792283672) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 7896017206044386557996) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204578857179) (lf 108862456528966) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 99516339658901) (lf 900827139132686376) (lf 7453376426261984362564) (lf 99516339658901)) (node (lf 2105521) (lf 7822338305145354944536) (lf 2105521) (lf 2105521)) (node (lf 1126021967331868874) (lf 7822320307239519846454) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293453) (lf 747672311913824264) (lf 3293453) (lf 3293453))) (node (node (lf 121508719730829) (lf 900827140072210486) (lf 121508719730829) (lf 121508719730829)) (node (lf 8043708269824413548682) (lf 7822338307344378200092) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1810641) (lf 891801246032773128) (lf 1810641) (lf 1810641)) (node (lf 3440961) (lf 9529753614) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 1098959680724336660) (lf 40133852274697)) (node (lf 105015105872015) (lf 6198808649475800924176) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410953392339) (lf 9371720700947792756776) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028021) (lf 111061479538724) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113811198713999) (lf 783715955829489692) (lf 111061815083046) (lf 113811198713999)) (node (lf 3825639465) (lf 7379409281792660979736) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 9371864818334892130348) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980598973) (lf 1098993765584617505) (lf 16980598973) (lf 16980598973))) (node (node (lf 10256632915856673923078) (lf 878300894926897196) (lf 1126035159927144516) (lf 10256632915856673923078)) (node (lf 8412670172896167502018) (lf 7379409283991684235292) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832804045) (lf 7896161336625625464904) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 1107960283043528712) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843072142) (lf 963880282359513160) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13758980293) (lf 9371927859933582409756) (lf 13758980293) (lf 13758980293)) (node (lf 1876165) (lf 10805673996) (lf 1876165) (lf 1876165)) (node (lf 3539273) (lf 134149948997646) (lf 3539273) (lf 3539273)))) (node (node (node (lf 900803498022609028) (lf 878296495001272336) (lf 111060741341206) (lf 900803498022609028)) (node (lf 11879702701) (lf 7822131135164449013776) (lf 11879702701) (lf 11879702701)) (node (lf 102762089264516544363790356) (lf 8043681228427855724584) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826975031351) (lf 91270270484518) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907429036952849072136) (lf 756694358199435294) (lf 9002956955159259398182) (lf 82209907429036952849072136)) (node (lf 9150418326558640242840) (lf 6641602569237720039448) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385241) (lf 7600878312461798129716) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 6124949611188743929864) (lf 1056895) (lf 1056895))) (node (node (lf 1253401) (lf 810743601377476654) (lf 1108019656671527016) (lf 1253401)) (node (lf 113263121064130) (lf 7895963154052764991516) (lf 113263121064130) (lf 113263121064130)) (node (lf 6375989279) (lf 8043735292514105196622) (lf 6375989279) (lf 6375989279)) (node (lf 3440927) (lf 91268860657676) (lf 3440927) (lf 3440927))) (node (node (lf 1315079681179164676) (lf 1117004868713644108) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 12322848423588720623686) (lf 7895981169550786134046) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16980517093) (lf 882783596853862414) (lf 16980517093) (lf 16980517093)) (node (lf 3162451) (lf 9002956941965119864846) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 1204357) (lf 3342675) (lf 6124994653782087483412) (lf 1204357)) (node (lf 3154452519) (lf 963883580894396494) (lf 3154452519) (lf 3154452519)) (node (lf 14027448523) (lf 7822203200455068467230) (lf 14027448523) (lf 14027448523)) (node (lf 16174915757) (lf 945844441963970574) (lf 16174915757) (lf 16174915757))) (node (node (lf 13624254603) (lf 900809545336029200) (lf 16778444822) (lf 13624254603)) (node (lf 11879686289) (lf 6641584550441164013584) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 7600977385056530694184) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204444672215) (lf 13556596769) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 97316511015049) (lf 878297595452440606) (lf 111063828348996) (lf 97316511015049)) (node (lf 16980091053) (lf 7822194189957278826520) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 7896107282434980642868) (lf 14564384969) (lf 14564384969)) (node (lf 2105597) (lf 78074452492296) (lf 2105597) (lf 2105597))) (node (node (lf 84628054252200188107210760) (lf 927837191689322542) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 40136939708425) (lf 6715389547731715719196) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967070879) (lf 9150566958536455831630) (lf 14967070879) (lf 14967070879)) (node (lf 3195173) (lf 111060070252556) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 1107966880112738324) (lf 4630618117)) (node (lf 89462576903014139050622984) (lf 1117010366271782998) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5436465229) (lf 7600959365160463040542) (lf 5436465229) (lf 5436465229)) (node (lf 16107815086) (lf 909815645347594260) (lf 16107815086) (lf 16107815086))) (node (node (lf 112710479093899) (lf 734173610880778264) (lf 882796790993436708) (lf 112710479093899)) (node (lf 134153036538004) (lf 7896107262643771342864) (lf 134153036538004) (lf 134153036538004)) (node (lf 9003002018649834406036) (lf 9150666016837537234984) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775554745) (lf 1157533969039278148) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46731190542357) (lf 1116982328389730334) (lf 16778870858) (lf 46731190542357)) (node (lf 1564849) (lf 8043600154838469885976) (lf 1564849) (lf 1564849)) (node (lf 138003542139091) (lf 9150539922645040398388) (lf 138003542139091) (lf 138003542139091)) (node (lf 3547567) (lf 7305586267904576503816) (lf 3547567) (lf 3547567))) (node (node (lf 6107160605) (lf 954862087988478004) (lf 6107160605) (lf 6107160605)) (node (lf 972888033719779464) (lf 7379517370382741323804) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 729169) (lf 725156514947497992) (lf 729169) (lf 729169)) (node (lf 3506477) (lf 9076897039547911536652) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764852231) (lf 3506553) (lf 7748515297854340235284) (lf 4764852231)) (node (lf 26941055082509) (lf 6198790635077291409424) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 8855419026968287068190) (lf 14027432081) (lf 14027432081)) (node (lf 1126035163149394130) (lf 141297311350806) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 43432789811215) (lf 954870333587488792) (lf 909835981346619428) (lf 43432789811215)) (node (lf 855785096552431766) (lf 7600761203478323494936) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441748119) (lf 7379517379178834346028) (lf 119311441748119) (lf 119311441748119)) (node (lf 139654823035098) (lf 141304023007302) (lf 139654823035098) (lf 139654823035098))) (node (node (lf 7822122132367603810436) (lf 954870334661230632) (lf 7748542345840383574084) (lf 7822122132367603810436)) (node (lf 1728707) (lf 7896161310237346398232) (lf 1728707) (lf 1728707)) (node (lf 6241869853) (lf 7822338321638029361206) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 115457848393736) (lf 3408145) (lf 3408145))) (node (node (lf 8117414157133615890572) (lf 981884785264377910) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535388921925) (lf 8855364982673246896156) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105553) (lf 141296371826696) (lf 2105553) (lf 2105553)) (node (lf 3178821) (lf 7453232281387094294542) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760605869319544422404) (lf 3506559) (lf 891795194289356822) (lf 79791760605869319544422404)) (node (lf 1450033) (lf 7822122127965194256400) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 7822230227550390878248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618382004) (lf 134151224066084) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 783713206245908618) (lf 918841536836894748) (lf 16778575910) (lf 783713206245908618)) (node (lf 8120639513) (lf 8043492068447412797464) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 8043744281021662281772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210015311880310) (lf 134151224066152) (lf 210015311880310) (lf 210015311880310))) (node (node (lf 100615582834835) (lf 918841537910636588) (lf 9002956972751445442630) (lf 100615582834835)) (node (lf 1630279) (lf 8043492070646436053020) (lf 1630279) (lf 1630279)) (node (lf 16980353181) (lf 8855401035659521736776) (lf 16980353181) (lf 16980353181)) (node (lf 3490073) (lf 9002650696090946486284) (lf 3490073) (lf 3490073))) (node (node (lf 270353) (lf 1117002669690388552) (lf 270353) (lf 270353)) (node (lf 14027432133) (lf 6715371534432717832222) (lf 14027432133) (lf 14027432133)) (node (lf 974919) (lf 909815644810723340) (lf 974919) (lf 974919)) (node (lf 3342667) (lf 9002893891570336563214) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 7748308132271480815636) (lf 1335435)) (node (lf 95668787273890) (lf 1080977171206242382) (lf 95668787273890) (lf 95668787273890)) (node (lf 14027448463) (lf 7379508364282998194206) (lf 14027448463) (lf 14027448463)) (node (lf 16980222125) (lf 1107974028549603342) (lf 16980222125) (lf 16980222125))) (node (node (lf 24740957921293) (lf 954852740864573456) (lf 9002893895968383074326) (lf 24740957921293)) (node (lf 16174686353) (lf 7822176171160722800656) (lf 16174686353) (lf 16174686353)) (node (lf 134704470319301) (lf 9371864816135868874792) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421687) (lf 14094180434) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 114908697043081) (lf 900809546275553310) (lf 135253084520516) (lf 114908697043081)) (node (lf 17114325175) (lf 7379481339386699038744) (lf 17114325175) (lf 17114325175)) (node (lf 16711885013) (lf 7896125296833490157620) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 9076437670186895654920) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507029) (lf 981880387217866798) (lf 119307280507029) (lf 119307280507029)) (node (lf 99135164195684672269221896) (lf 7895981168451274506268) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114587343) (lf 8855401042256591503444) (lf 17114587343) (lf 17114587343)) (node (lf 3326245) (lf 135249326424076) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3506545) (lf 7748380189865518874644) (lf 9463472261)) (node (lf 101716168335497) (lf 1080983768276009050) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436448841) (lf 8855337962174994251806) (lf 5436448841) (lf 5436448841)) (node (lf 1657395039200477232) (lf 88520618999828) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 112710479126669) (lf 774708756306296856) (lf 13153894436) (lf 112710479126669)) (node (lf 65424767508503) (lf 7822338300747308433424) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 7379481350381815316524) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 141300398358596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182836931263069331460) (lf 878296496611885096) (lf 16778936402) (lf 10182836931263069331460)) (node (lf 1548465) (lf 7822320290746845429784) (lf 1548465) (lf 1548465)) (node (lf 138003676356811) (lf 9150548929844295155764) (lf 138003676356811) (lf 138003676356811)) (node (lf 3178761) (lf 9127100424) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 981883685752750132) (lf 1286173) (lf 1286173)) (node (lf 50033081294923) (lf 7600959364060951412764) (lf 50033081294923) (lf 50033081294923)) (node (lf 106390194915959185433296928) (lf 666607520298729480) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424565) (lf 7748299121773691174926) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79187223900077411688054791) (lf 3375485) (lf 1126007668914814996) (lf 79187223900077411688054791)) (node (lf 103365905588364) (lf 7379382255796850196496) (lf 103365905588364) (lf 103365905588364)) (node (lf 8855378520966094717072) (lf 9150666011339979096094) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528305913909) (lf 294945) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9961593097067841052678) (lf 1116982327987077144) (lf 1098993765584617508) (lf 9961593097067841052678)) (node (lf 9076653869361651826838) (lf 8855139800492854706200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 7822320301741961707564) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711438235534524508) (lf 141300801011786) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 7822230220957885309060) (lf 981891932425502760) (lf 1126010970670972996) (lf 7822230220957885309060)) (node (lf 46734143692805) (lf 8043744270026546003992) (lf 46734143692805) (lf 46734143692805)) (node (lf 8389369933) (lf 9150539923744552026166) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 16778330120) (lf 3522833) (lf 3522833))) (node (node (lf 6375596047) (lf 1144014371850010678) (lf 6375596047) (lf 6375596047)) (node (lf 100344237589254090412032012) (lf 9371900838335818137628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1876163) (lf 725157614727577612) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 9076545759876487626766) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92919001325701) (lf 734172510832263184) (lf 91269531746326) (lf 92919001325701)) (node (lf 7583703087) (lf 6198817656675055681552) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 7379517376979811090472) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 11140382753) (lf 2023543) (lf 2023543))) (node (node (lf 927837191354310794) (lf 963859940924637212) (lf 9076680881059448520742) (lf 927837191354310794)) (node (lf 16711622839) (lf 9371657641756916432920) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 7379508373079091216430) (lf 1777753) (lf 1777753)) (node (lf 140204578889951) (lf 1108019659557224564) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 100615985488019) (lf 963864889196724268) (lf 9076897071433748742214) (lf 100615985488019)) (node (lf 4899528711) (lf 9371657643955939688476) (lf 4899528711) (lf 4899528711)) (node (lf 6376087631) (lf 9298276015816687157320) (lf 6376087631) (lf 6376087631)) (node (lf 3375389) (lf 9002677717688710758412) (lf 3375389) (lf 3375389))) (node (node (lf 1319057) (lf 927853684363739212) (lf 1319057) (lf 1319057)) (node (lf 121509793800333) (lf 8043537107742221467678) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121032777) (lf 725160913396727822) (lf 8121032777) (lf 8121032777)) (node (lf 3490125) (lf 7748524301755060109326) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 873787397950750852) (lf 3375457) (lf 1125982380146999316) (lf 873787397950750852)) (node (lf 26940786663461) (lf 981901280086278228) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 7896017198347805163550) (lf 14966972619) (lf 14966972619)) (node (lf 138554572898476) (lf 747686058761961492) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 9887652997286160605188) (lf 981874338628845584) (lf 891795196571336726) (lf 9887652997286160605188)) (node (lf 1387139475112755220) (lf 7895981161854204739600) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311307415701) (lf 8043735271623384268840) (lf 119311307415701) (lf 119311307415701)) (node (lf 1117028513516011702) (lf 16375881844) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 7674638256168252850312) (lf 927831144039825438) (lf 13288407110) (lf 7674638256168252850312)) (node (lf 466993) (lf 7379508360984463310872) (lf 466993) (lf 466993)) (node (lf 16711884953) (lf 7822347327737772490804) (lf 16711884953) (lf 16711884953)) (node (lf 3293443) (lf 81372987424776) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 1144009973803499566) (lf 101715094446217) (lf 101715094446217)) (node (lf 119310502125765) (lf 8043564128240474112028) (lf 119310502125765) (lf 119310502125765)) (node (lf 778329) (lf 9298276022413756923988) (lf 778329) (lf 778329)) (node (lf 3506473) (lf 7748524300655548481548) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13221601413) (lf 3309941) (lf 108861583835156) (lf 13221601413)) (node (lf 101166412513416) (lf 1144034163059310682) (lf 101166412513416) (lf 101166412513416)) (node (lf 5436416017) (lf 8855364983772758523934) (lf 5436416017) (lf 5436416017)) (node (lf 1974449) (lf 137449759211540) (lf 1974449) (lf 1974449))) (node (node (lf 6346382602072256233604) (lf 810737553325326360) (lf 852004) (lf 6346382602072256233604)) (node (lf 11437512781245968597014) (lf 9298239956233342550032) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 65426781003799) (lf 7527082324569524437036) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204713140467) (lf 909835981346619425) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 86321931657363) (lf 819747502097350696) (lf 135256305746036) (lf 86321931657363)) (node (lf 1515681) (lf 9298059816646293913624) (lf 1515681) (lf 1515681)) (node (lf 1126021967399051474) (lf 9298140896832749518900) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3195149) (lf 91268592222216) (lf 3195149) (lf 3195149))) (node (node (lf 103914386137229) (lf 1135006073083625524) (lf 103914386137229) (lf 103914386137229)) (node (lf 120410416455883) (lf 8855337961075482624028) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105567) (lf 747686057956655112) (lf 2105567) (lf 2105567)) (node (lf 3350935) (lf 7453160223793056235534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852209159) (lf 3473789) (lf 9002920916466635718676) (lf 40133852209159)) (node (lf 97318524477583) (lf 8043465042451602014224) (lf 97318524477583) (lf 97318524477583)) (node (lf 185823237144659) (lf 7527046293573482151976) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407238955171892) (lf 108856349065249) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 113809185431691) (lf 878288799225069596) (lf 137455328985124) (lf 113809185431691)) (node (lf 3825655849) (lf 6346391613663047041048) (lf 3825655849) (lf 3825655849)) (node (lf 118211661586583) (lf 7822338316140471222316) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245789) (lf 1107996569813041226) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 47830836387863) (lf 1144006675268616232) (lf 1098986069003403332) (lf 47830836387863)) (node (lf 1459212463588810756) (lf 6346391615862070296604) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14832853197) (lf 7822347338732888768584) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 9076689871766028861448) (lf 3326229) (lf 3326229))) (node (node (lf 999887088878010510) (lf 927851487487967304) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14027432139) (lf 8855419025868775440412) (lf 14027432139) (lf 14027432139)) (node (lf 1597603) (lf 88520081571852) (lf 1597603) (lf 1597603)) (node (lf 3424585) (lf 111060204470286) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110512261177481) (lf 756694357259911184) (lf 9076545764274534137878) (lf 110512261177481)) (node (lf 3288670225) (lf 7379409277394614468624) (lf 3288670225) (lf 3288670225)) (node (lf 46734814781461) (lf 7600959370658021179432) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 909818389160312865) (lf 8121147447) (lf 8121147447))) (node (node (lf 82208726765350394861289480) (lf 1116982328255512604) (lf 9076689888258703278118) (lf 82208726765350394861289480)) (node (lf 12416524441) (lf 7822176175558769311768) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 8043699246124900122670) (lf 5973401625) (lf 5973401625)) (node (lf 17114783967) (lf 5239505895649074839560) (lf 17114783967) (lf 17114783967))) (node (node (lf 963870386017198226) (lf 1080958479508570156) (lf 1098993765584797778) (lf 963870386017198226)) (node (lf 12027664488512367419398) (lf 7527028272577902870556) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 8523604055) (lf 8043744298613848326220) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 9395535884) (lf 3490077) (lf 3490077))) (node (node (lf 29139809902597) (lf 981896879892283468) (lf 29139809902597) (lf 29139809902597)) (node (lf 1695823) (lf 7527046288075924013086) (lf 1695823) (lf 1695823)) (node (lf 66528037642281) (lf 747686058359308302) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440975) (lf 7748542316153569624078) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 2483101701) (lf 3490145) (lf 909808493555646484) (lf 2483101701)) (node (lf 57727112241161) (lf 1144030864524427348) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165199) (lf 7379517371482252951582) (lf 13893165199) (lf 13893165199)) (node (lf 16174932143) (lf 882794047583322132) (lf 16174932143) (lf 16174932143))) (node (node (lf 86321394720907) (lf 1134996725959720976) (lf 9076743922658138800150) (lf 86321394720907)) (node (lf 134702859460757) (lf 7822230214356251344912) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206549) (lf 8855401018067335692328) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445950812216) (lf 2048033) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 963877533244899358) (lf 115462277578826) (lf 14161207443)) (node (lf 1056817) (lf 8043591147639215128600) (lf 1056817) (lf 1056817)) (node (lf 6376087627) (lf 9298086853637220974644) (lf 6376087627) (lf 6376087627)) (node (lf 3416479) (lf 675614713312362504) (lf 3416479) (lf 3416479))) (node (node (lf 7969822190145161576596) (lf 900827139937992756) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 119310502109321) (lf 7822230220953321111580) (lf 119310502109321) (lf 119310502109321)) (node (lf 761945) (lf 9298239994716249522262) (lf 761945) (lf 761945)) (node (lf 3309867) (lf 9002920912068589207564) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3408249) (lf 134150351650836) (lf 2617319431)) (node (lf 19998818348) (lf 1135043456478969976) (lf 19998818348) (lf 19998818348)) (node (lf 16174948559) (lf 9298113863140357341214) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 10805755926) (lf 16443662547) (lf 16443662547))) (node (node (lf 7527046286980775231620) (lf 900827138058944536) (lf 891820483057057828) (lf 7527046286980775231620)) (node (lf 105015642742935) (lf 6420169582758764707864) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 8043591158634331406380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144052860663513306) (lf 141300532576326) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 117108525703317) (lf 918826693899681832) (lf 7748524331441874059332) (lf 117108525703317)) (node (lf 9445588753034933305504) (lf 9371864807339775852568) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810525) (lf 7896107283534492270646) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 9076545756577952743432) (lf 3326221) (lf 3326221))) (node (node (lf 846764701413179532) (lf 918834390481076278) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 927853687049044106) (lf 7896125283639350624284) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105565) (lf 1157533965012746248) (lf 2105565) (lf 2105565)) (node (lf 3473729) (lf 78072305188878) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 137448886435860) (lf 40134926016521)) (node (lf 12819226791) (lf 6420169578360718196752) (lf 12819226791) (lf 12819226791)) (node (lf 133605361377491) (lf 7527055300772736909352) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205973) (lf 115454224138273) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 96217938911371) (lf 810737553593761820) (lf 115459861659686) (lf 96217938911371)) (node (lf 3825639449) (lf 7526983234382605828120) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068439) (lf 8043708252224643252268) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549853) (lf 1098993768604794962) (lf 16980549853) (lf 16980549853))) (node (node (lf 10256777031044749778950) (lf 819749701120606252) (lf 7748542346939895201862) (lf 10256777031044749778950)) (node (lf 7822338331541218279556) (lf 7526983236581629083676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353237) (lf 8855392028460266979400) (lf 16980353237) (lf 16980353237)) (node (lf 3375385) (lf 78074720927756) (lf 3375385) (lf 3375385))) (node (node (lf 1318945) (lf 963880284506996808) (lf 1318945) (lf 1318945)) (node (lf 112713566560397) (lf 9298239962830412316700) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443547845) (lf 882782497342234636) (lf 16443547845) (lf 16443547845)) (node (lf 3162443) (lf 135249460641806) (lf 3162443) (lf 3162443)))) (node (node (node (lf 900812294115631236) (lf 783715955024183312) (lf 115458787917846) (lf 900812294115631236)) (node (lf 11879702697) (lf 7895918111459421437968) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 8855337967672552390696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 1157559255793827878) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849055752) (lf 878294296917508126) (lf 9076743931454231822374) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 6715389545532692463640) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 7896026217641687826484) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 76974940848136) (lf 1056893) (lf 1056893))) (node (node (lf 13745439023113) (lf 819750800632234030) (lf 13745439023113) (lf 13745439023113)) (node (lf 117661167575234) (lf 8043537106642709839900) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523603999) (lf 8855392031758801862734) (lf 8523603999) (lf 8523603999)) (node (lf 3473695) (lf 747674510937079820) (lf 3473695) (lf 3473695))) (node (node (lf 1315079681447600132) (lf 1135019267223158860) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 100948774286038799349235726) (lf 8043555122140730982430) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175112397) (lf 882794047180668942) (lf 16175112397) (lf 16175112397)) (node (lf 3195219) (lf 9076743918260092289038) (lf 3195219) (lf 3195219)))))))
set_option maxRecDepth 524288 in
private def p34429 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31455647438396010c0688003232a1d0a95dc1e3024e0b8c0c452b980ba09cc047926ca56f0a1c08a52b58b16138a959c19702950e9e226828f022d0e961d285c3074d4ac6017803103814abe22185570b9518c63818630a55b112c08a52ab84de18ba0e3c70705ea1974358414f83d6071a0a4c14f000e0522954c16d05da4a52953c5dd06c14a962ee8364a547141c2c4843d0b95498e1a5842f07a548b62d7926303a11eee37f8269245a1eec36952a189ee055c0c2529f83ce02442a881b4a53b078c04781b4a5370cc41978447015e0462369c6ff0a9619443695299852a40da94bc2e70a061d2e2d7874b03094a56285819e86c717741b15293873208ea6dfcdbf06ad4a4612783f50c2d4a3e1ef808701711d3e3a787c50fb94a36093854d24b54a2e417874d90421d32944c27b087203ea8ddc54323751f6621a85f509fe1f62367c1e30aa61b3a943c4d702e94a161a1803307320d82941c8590eef20843bb52818c76176293fc39901011eee42887ba989b177c2ec4783989a2dbc0d58bdc8e4f1c9c3c1527d8bee0b948d54c4d83520694626527b873201f293cc031002d49de0f28553024a06d292dc1e524b549d633782caa4e70c840c387bd0ec7210c3b152718f7a0c82937c41f0c4548a63859228a4db07940c480ff24d71d8c42187488f6b1c9c3da47b1909e1c9642f87b08d9f06d43bb872510b21b3a3b3c8210ecd49a60448016a4cf1c2c38282610c4949960b691c6a4a70f1491e4ea7823a11a26ddd2531b763a9c1c48eaea4c71dec40b52618b5e1d2e3b1884310351c8e391874a8ef7217c3bd523fa47e202a92fc3410bba497601c8364a4b706243b881b48f5f1ebc14d52598316046c0bb525783e208ca929cdbb0716494a92ac1430cc5494e1c38ebe8f5b193414d86a30f5a214c41f5251a49a0d52927c359249b49040fe524b8e4e1d3a8efc1e323bd371e1aa8dbfa48207ea3b8c77110a61d82415c723105536ee6df8dbb070a371a3ecc6a307262114336c82d0fb1199e33685cd0ccd492601780168f331c9c3cc5247823a00d400b5245810e005a319c27b087218ca921c5530d461b4c41f885190a62142920c78d0f9b20543e647af8f5e48fe42188548ed31c9c3b4523d8e161c1c308523b88b6200e0018803104a1c5291cc70b0e0a188a91bc17f246b000c033870d0e5f212c397523389ae467a8c2c295230948c6382858f0b9548be2ad81c4a45b0b54190522b89ea1c0416d867906421a8439087bca437110c90d51fba3f606d2914c7050c49489e1068264a3eb16bc8fa8482a44b1bf42a081c38b5e46cc8f4881682770c040f5813b038521760f5885ca4330d1c272485d8ab6486238fc71f0f5a0a72395c72b10ba46ca911c27f041a08e2910c1eb0385487e1858caaa41b483429a5181866a0c948c0521d8c7a176290dc35b074548662c185caa42f14342535203868210f42c192112406172c1db850d06c948562db85b9067d484e1ad855d07e948462aa855706c9384e7098e11067d483e3dd8320a40710f490185caa41b119c234920b8c8a14e2679ccf30192031c6014cf3984e0314679520984fe08ea903c34106c547b68f68320a40b07c411841d783d2075a901c3970845168e16a85a2a40347a43b751ff8c821a4a8fec727104532ae10682c690831bf43808caa8e431c8442051fb8b5e1dc44298818a3ef15048fb47a390a61e8a8fbc56d23ed47e60f58565016a07128fbc4f108a616bc23e91f5903220264298808903f1c9440f85ae8fdf15243f751f38b66108a8f8c54f0fdf09241e987a710421fba8f7c2d50cfa0c848d991ed8f7247a642f885ca1a70edc29a4759909a1d62109c1f104254336869852121990a5e16a832123d20a5a8f5c8530f5947a63d688530f75479e28986b28ed720ec3b551e58e461fb41e951e389420a8a575caed0c9a2baa6eccdd91bae0cfa8f0c28505fe093a8efc1b5053a1dcc8eec8430f5d476e32085d8a3b30bfc15145a38b460a5a8ebc341239147562ed85d8833b07b40ce41d583d207528e9c44323a30d6c1d551cf8b0e14d28e6c1e903da2b528e5c6f50c491f863f08758a39317742ec41a183da14540d051c783da068289fc3fb227d471622c91c3876647063ce8800a37f20ec3a146eb8dfa15dc37551bd8dda1a628ddc3af079d0dee1a1837aa3731bb431151b78fda20b43ba51b58dfa15ec37551b38dfa1baa8d8c6ff0aa60c840da87bb235f214c3b851ad8e0646ae3188321105620b43df438180220e02406c85f10191fce42f87f2a33f0d0c1c045a38f5a1ebc38f87210f761dcc19085a303691d76412875ca32f465c1da47118e22000a3d0c085233d1c7638e87a08e331e7c38bc0030e321c5a8d4c6410d811d0642687408fa31f443f0c84d0ffd1e7641d87e08e271e740fd87130f111e3e38e878ea34f1e143cd51a58f8e1ff28c4c003231207fa3a8c84b0ea1201640a8804a347209440151a187ba18428cfc037002d46760d8802302691e164258784a33704ec00b473590961cd28ccc3b3232f000c3f0919590761c428c9c02d03f546468c883548fcb20543f24e699cd2087477451918fbe1f1e42587c6a31f021408080eaa31b07f48c5c00323131e14425870ca30f021400b5185805207fa8c1c83b0f3946060f88264a2ff10d413c85f90c61) (ReplayFast.packedGroup 6 0x185c12081fa9d8f16fc3174ec5a6de3afe7628ebf1dda179c6188eea9d8b17842f18ec518623b1a9b8c1f123b54dbe38587050826188a97ed2fd0f954db623a8454a6d705bc0ec529184823b523d6c2e10f5949fe42887be9dd318cc94592889db73b6c23a8ee89de309143c2927e9dab0f1430b45bf90562192199c70b0e0e171c2df833d06664a4273fc08707ca0efa734c2151cd239fc91c820f04a23bc42098ed49de30fdc3858707078a185c1208705247a173411f879f0fca0ed428d86bf1de14da617786b2a6cf079c40b87c10e461d8c07e831703114d960e081c50602052a9b1c5550a714d86072935f8622076a9aec07905ee068a700c50d0a0a0dea6ffcdff1c02172a9adc30b05da0b2296ac25125a94d661c1837ea6af1b2c9aac851241d4d4e02180c0a6a31c543b681aca69f0bfc13e833ea397097c8e5534d88ea195a9a5c4e302e94c5623a903286a70d4c3e4879d07620fdc98a919ea69314440cf53478a16138a9a2cfd3070e3c1a984c4b726114b9e01f92e6a68747b437453418f3a0eca879c5e921e54cfe28d845886a70d4c1c1837f262b12bc98a533d88ae0e0c257837ea60b4c143f3533b804200f438840c18e224c4c3ce92c0817b030400280bca67309443a153378c8a11ac23484c326414cd62059300a667462c0fd5331805e0202997c2ef0d614c461be931106fd0b461cc837e859b0b4419282cca65b123c903532b8a3611ac994c46f264f4bc41ac5325823a123423552c1a5820ec2991c21d1e014c86293852d0b9543ce2f385e121e54c7e014902ca63b00dc1b0531b8bc243aa98cc5df06c14c5e322846ca62b115c40087fd0f3a1f1c1d892c106a54c4e9788354a623106c273530f88f2115a966c521259947068e083b4a61b200c22b530b88de1162984c2b10092058a39fc35501361cfc3e75307a33e0dfc1fb838323220ec2982c71d047d4c0e0198399240d4c061ca837ca5ff00e41af52fda346116a97dc78106414be63fc8816a5ef142435851a7a34e08fa97ac18b25e700c404052f18f8e000a977d2430dd14bb634e8654a5d700ec38d52e98eba1c52973c01d0e354b9631e86c70d8a1bd436c833ea5c7145c0a552e18d6e176296fc6f30c4520fe41f92dd90a21b2a96dc3ef06c94b6625984b720cd4b5e112801f03f54b561558212a5a746c41da92d1895e0fdc8cf52cf8a420df41bf83f7095e4b361da91c123614b2e1fb879d07694b2601e8716a58f20143c652c584c2083a961c41f06f91c4e109821104a2085438952c187064aee1fb837c8e271c4c11f52b98c7a1b5c36252b38e2e4a863c6879f25414aae1d887df0fce1e1438e92a183f64a5e11f928d842a0944107527f804a07ea626c3410c7a313293ec47508ad498e0c58146a487207c433521f8c52146c8fdc3f7076946c6290845a995718bc415881690bf155c29b485384f249f2426c1e323f51fbe13a87ee909710dc95c436386820d8a421c1e5252d1eb637f87ac90771bfc921483585d6487a2d1c1e30b451f6638087d8906713f4946482d83c646c2412c4fd2575208e38192aa904300c4959481d806649fa40ac1e5254120462a492628f8b0bac65546a38e021a8a350c7010d4106d60f181b48dd31bf437446e78dfa1b9a07bc1e701ed03e60f380f88d3f1c0434f46cd8dfe1b3207fc1e701fd03ee0f380fa8c5b1c0c316418983ca06220c1c1e5030506160f28184830307940c0418783ca061a365c6ff0d951b4637f86d08c5f1c0c31747ab8f8a1eaa3bcc7c50ef11f6e41088108f6f20843ed478190421e0238dc7b70e351d5e3db87568e7f1edc39f47338f6e1cca3aac8150ea91cf640a873c8ff320b43fc47ed905a1fb23d2c82d0f491c36421870c901f210c407480b9086202a3ebc8430fad1ece42187b28fd3214c3f4404f90be013a409c85f1025206e41288348edb20943b64753904a1d4a39cc83b0e711cc642687309033212c41945af904616ba40bc81d0b5d1f0640d85ae8f7f20642d7472d902e16ba190c7c106411ca63df8320809f1ca4027470d8e5a013a001c70d00051c6e38d80028e1f1c3c00147a186821e8207ec1e701f907460f081d0a56307ac95851e78e12479a95bc1ef256d4ab60f792aca51f00dc947529583da4a52953c341254d4a961a092a4a513079c94446338e0618ca92ec34124b93a9e1a38ea6a4230d04908521b8a1a486a917c1eb245d484e2219212a5530bc48ec411983de0462089c1ef0225045e0f7811686c30d041b0411583de04520e0c1eb038106fe0f581be838b07ac0e243bf868a0efa0eec1e903b907660f481d886bf0d041af436586820d92234c34708d1119e1a3846688cb0d1c232517f8e0645fa1aec34106b90dfe1a1837e86fb0d0c1be446b868e11aa236c34708d90eee1a283ba87870d141e141a383da068a0cfc1ed033d083e0f8820e877b0d141de43c1868a0f0235ac7090d6908460f882108d671c2435946b18e121ac2357c7090d5d1ab638486ac83b707a40ed46fb8e0a1bea372c7070dc90e9e0f783a6a3fb07b4954413b8ab604ea8fcc30523f11ef619087bd0f2b210c3ca47c3864216bc8fe87c28f731ee419052bf86421f143e152bd883e467a8d4c085020202ea3d4c85f0f51465608f82ca99eb00cc1d447158e2a000a618c7070e0a46a2556cc3119ea)) (q (ReplayFast.packedGroup 6 0x9148ce81ff0f171d4c3c55433805e461a0cbc19700f550c600380b8a85f178c6f54e69866e07a419481ed02e639a40ba536d88ea46949b6542d88ee4eb2a15c1ef03d203a2a14c5c503de17240f6807b010600cc1d0542783de07a420a80e8a84b085403d54238436371aa0dc03501714dbe1c38adca50f07a40f6811f250d37fe2e285b90b9217046ff84771c0d2b7656e81ef03d229dc0f581a514c1387e0c28e138ec649c2677d36f03692e563bb832095bb377401a802f172a36b456e805b00a60cc419b833b0652384ca0d8e1f003207bc0f5800326261e141e28cef03f52e565ca8adca8430cdc19d823aa83f087c7314cef848202f256ec1ed03d22b740f581a515852e56a0d8e81003200140038ddd006a00bc5ca805b1b712e56677833703d207ac19d81ed247a2d745ba8231172a08340b98ba702aa38fa5cac1eb03d22d740f780e7172a03146fd4cef866e07bc0f481eb067607b46d9817f00b638ec0b98cef16ba2dd4118820d01ce50845ca4cef83da07a46d9817f1c7605cc02d833703de0cec092941f18c6303c118820d01ce33bca10c0c51be5507e19b8331054150763e3878506ae04a40fe523d824e049491e541b806e3772a0cc38b070a36f29f1c44127c5505e17882e9042150562e682ff0606186202bc7550f9a1c5c099805706ad3bae2aa85811dd5504e2ad814e8e7f0f2c39f5411810201ec283844b067d503e008828b04fe03aaa06c5d30b9e198c334830305e20a9a935c2e70a06061c276d26b01f913a627685b309d1502e1a383430a0e138aa04c0c503a1501e1a083430b6a16cc1d043c9878e0f243e0522385d6488aa02c2e70d3d500e1a78456a803164c0ee53ff8a1a14141bf53fd8a7614e42c184cf233d4fee22b91a5a34a0d5a9fcc08504ba039c1868212a7ef022420a83be8f2721443c953f588320efa9f9c5090d594fc615f8212a7df12d422b53ed8eae1f3a9f5c2ed04214fa61d5837ea7cf0c542c981daa7cb193484153e38502037408a53e1870a0d529efc47527594f762c7830f0df54f6e1be919f277716049dd53d985da0b1a9ebc58d26bd4f5693f86caa7a715940a753d181e601929e7c3f107554f361308212a797445c1c3910aa793157419f53c7860202fa9e2c07303454f0e34a86992783142435a47338e661f3a9dfc38506ad4ef629893168f7b1ef411353bb8a0e499a9dcc2ef26d21ad434291d4a76f0aec15353b5861a05c42c681dca76716449d8c5930c514ebe23d83569c2f06c470b53ad86b2469422c53ab83de07a40734e718bd639c29d4c3c501714e9e01c8146a74b16340eb53a38a0a4e862c4833ea73f1bb4349539d8a620f026dfc02d1b7d4e6e0428101005e382c05c830524414e6631180dd0c494e5e17786b4a65f1a2c99753958a121aca9c9c50508ba139a9c8c11f09b2190c234538f85f21ad29c6c12509ee06129c5c553271321443685283a5061b429c3c169033d4e1613a862ea703162c9c040ed81da4e0e2c68171061a07629c0c30f0d221bea9bfc3dd077d4df628b82fb03454dee1478118a6f3141c28a8176a6ef145c0cf5375836e00d40a2537389c2467a9b7c77103094d3e28b86b4a66f2bcc633812716e54c860cc839f00f94c76298864507820034235530587e24c72972c5570aba11aa968c08707c60efa957c0430e821d6406892d102c50cae195934ea5570cac97252a386564cda948c32b2641499e19592aea4070cac951485d8656480a2e5c32b10b90cfe19585ca854f0cac19f42a5854e0cb41524bdb97b6312a929c805106d4936016923da49a0d5a91cc57f038548de2bf87c2a45347a437451a99782069461a4ef5971606945fb4eed96ae06a45ff4eeb88ba14d276dc5d50d813b66080807c9d9f4a2439187749d8b0fdc3ce83b09d7f0b9c28186a10c623abe41588449d47007401e92369d172f9c63a815715e939a627082c897b706945ed4e6589ae11b2718c53908d5382e01791a88e9f1d3c1c84dbb805230c2653c52108b11e2601683548e171c843e0470987060d5a383c47506ad1c1604480ee8bdf021c1ef83be8bdb017493645c783e217622dbc66f23650ce632084e6866712bc22d432b9d8a3a2c70585cd06723bb41998e0b2452173419c832b0f121c2c38487050bc217bc2f685f3194e083434a8ef4867b00b41ac43398e0e1c1436043338f12382c2ee8dbb066600bc91c878907063b1491485c70b6e0cf419c842301ba38c4723c23300fd38c676285c70b6e499c2114e0ba4520944385870724724aac91e4c31852a07f23c4d23907ee30c43c485dd2452094438587070fce1c74751823e98633b146188ecf0f12177492983b08f134c147628c311d9e3b643e487891d7e0cac757870b0e121c1c9338e0b1cca00b41aa8357078a11bc30b824103fe0a4471886671cd138c62378e65005a3b14767922904a2192477585cd1db611ec7188ea709ae1d0c7234ed9a4520944385870723061e7411f929107613a8e12086129b8f00b46e34c319db230c47514ed9a6de1c1c3828ed90b9a1b029b7c5e11de94c161fb92389db33b1491482510e161c1c38285e10c4648f476c92ab8c260fdc1e2824124df4c141d8432ba4521c2c382833d065649bc1324eeb8e161c1c309861104820f1495543339d8a0cca734c70b0e0e00b41aa83c51cd2) (ReplayFast.packedGroup 6 0xcdc0f781eb036623cc4788a6b00a609cc13d8b9117ae180402c8bd90d6a4a0435940598366014c0f581ef14d6016413b8b7f04da2e5c18b81e916ce07b456683290a0607340c3815102aa1f145d641cd8366014ca4d8bdb03d607bc5358273172209ec5eb86071782153c9c4876080b307ac0f78a6b04ee16aa029c1e903d606cc02981cd16ce07bc53580c5172e031c5e286210f061bf40e781cb03da2b342e2833703be16dc3668bd900b21ee493891e90ec646cc0c3866f09fa1ac432d8bca8d9b140c17392728b6f07ac0d981ef14d607b42db8acc839b07b40f581b3159a07bc53581cd0b6f016c2d5cb7f00a250820e6c0530b5607ac0d981ef14d6171419b81df01fa1d340e685b717b21ac402c94411b4a0c822dbc1eb03de06cc53585ab03d22d9c0f68acd066e0ca4935815102aa0b2c5d641cd83d607bc0d98a6b0b5603f43a291e90e9a07a45b381ed159a19bc2db8bd924d605540ab81cd175a2f448d986910f0516de02981df00b20c840f581b311e223cc0f487030dfa36945eb87830d6e071e2fe85d880b307b40f581b3159a0b6416f8bad174651dc0e340538b5607ac0d981e903de29ac5ed87a50b2a153c2a591a917962fbc3c186c3184a014c07e87450d9a47a42db405383da07ac56681ef14d6017402c8053176a4c4c1ad8eb48d9b07ac0d98bdb0dfe07b456685c5066e077c3a3874d10a20c8436682e70c921ac45ec4c25836607ac0f48b6703de29ac0638bc5018a2e5c5f787830b56187ca3f8ec717ad2fbe0f581e903662d9c0f78a6b17de2f1461280c50c422e5a612c1b303d62fbc5e28bdb0f4a152c5e581e90a9e46a42ca86ff0b562d9c0f68acd03de29ac0ef92fb175a51dc5ec82e70e520c84391878101fa0744028805d02ae2ed45e8837924352fbe0f581b317b61e942a58bcb03d2153c8d485950dfe16ac5b381ed159a07bc53581df018e4bec5d6947717b20b9c39487230ff203f407d805100ba02345da921324360eb41b383fe8f4b2f6c0f581b30dfe16ac0f48b6703da2b342e2833703be1b44427885910b647a495f82d905ce0b7c5d68bd9174651dc3c1857f2366207c33784fd28da1ac22d5c1eb036607a40f68acd03de29ac47888f30b8a077c2d585a1086610e48d48bd70c062f6c368885b257e0b641738bad27722f620d9c7a517de06ca604c43929112fbe0f781e9034a2a040f587030dfe2f5c62586030c0a30d405e80911b451e960f781e9034a2a04136827b18122f5c30e81ef03d20694540827b17ae07ac1398eed0c0a1b0c75041b383d20694a3181df03d606cc2cb859f09ee13f42818c41187a2f64a3e8bef0f064afca3a41b383d20694a3181eb03660b6417382df184a2f6460c94770f06071c5ed94650da2213c8f487a50aee310434594788f4b46cc3379478838f171419885c1038e1974a2286e4836707bc0f481a51502518c2e281df03d6172439492bf241e0c843d287ed1056216c8d7876728e630b4a519471247a1f0c2a881b30a9a46a40c491d1187948f62ca862f17ae48f43688bdaa47b07bc0f481a51502518c0f586050c063bb461a808f04924a741e994572479528e0f781e9034a2a040f58433087246a45eb860327162f6aa50c5530d95527e32285d8a3a301448e8549d905618ba8d5c27b087246aaa4dc1eb03de29ac139827b172218145eb4e378a8a1b2a623d4410c9207a40f581a90356235446b94990f0615c46238b6d0d9a48a44274c4783d207b40f58ab90cb619740a48b6316b604a471b4bd783d207ac5eb81a5188d52662dc832928921bea5edc1e903d62f6aa4bd19d0ea2000aa4ac1a517452f660f481eb17b1524e0f481ed000e05d2a48c0870781523e37686c6a5c31824970548d8c06188a543ca8701222dcaa45c4190785522613d862e995709ec21c8caaa90f021c1f283c0a857022420c942a8e331c6411f546f85c651baa42c25324dd520e042942aa9031bb4359547f8afe1ba241fc83f0d4551ce3b3874d0a0251ca5f7c5c503d20b8c16f8bef183219849c754758b8a0cdc0f4886910b646cc33786b10c92196ca3a547d8b8a0cdca3dc6870d6551c6171827700b60c84a37874d28e151e62e283370d6551de2e283370d121acaa3ac6cb189551ce02e8437031251c60d880fea8df016c13b8e13031119c633891b2a8db19845e5546b8f7251a639282b4a8cf1f0440784be98934afc418862e97b32f640d28c48a8cb06942a98c4aa8c707a40f581ed15ce0694566470b8e020b9c281870b0d414bee0aa82d925f6074209cc139033d51863768695278246f2a2fc4b3261d51762ab92b8a8b7156c910545986fa467c1c184af27f54316a2c902508ee4312a2cc47508f240729f4c24503f539eea2793e896bb078c0f381e114b601d45ae4e3d8b02139270ac04d0096385408d8e3c9b87078c0f380969b6b39ec6e1821d1b6939ee10d82251cf5515e012802d07a5515627985750b5d4cc608a9331022d126e1438118892b125424d833ea8a70f741e05451858a4f32a27c37f087a467aa26c2ff0541512e00081cb02b9512631d91d4a88f0c1c13e824ea88b19043635443878210ec1e154418c7a1b54362543f80660d7aa1ec7e7076950ee2c986faa5b700dc96d53a3872e481a972c43b0c8a4b943229317274611aaa1cc47708b150de26a919ea86b))) (q (q (ReplayFast.packedGroup 6 0x1bb48e586250d2a09649db53a18786510c9d054c98b7a170c25654c78dda1afaa62c22f0421530e2e686230bfa1afaa60c3110c51303667f8c0d02ae2c5260bc58703ad17c62f88c1702aa2c72a53c2ed033d17c60ad815915b5172ea53949b0be200d42e584d5296d52fe08e8035091a52f60dc814ca977102c31a8626a97307b40f581448b9704742e68ea7233e513c236848d27fe160c2e5833f03da05122f8d49b294e17c4a5bcfdb0bc23f7a7e0cfbf0bc23f022f8c4d506fe0e0c7de802d29520d5c92687cb10363f742f88fdaa96b0a0408b54a9a9523f72a59c4cf1bf60cfaa58c7cf06b1092e126824b054d52be70785e71c05529ea4d8fd9294e3ef4a5787cb234652aea558458a95f00b41ab8383259e3f5a40cc02d067a0d5c1e2838306fe0df425788190ffa115a40cc785103207f40ff8657042a0904364820f295b187c30b54ab8a423f5aa54c2951f55529e7de802d283952963c287c7103207f41ab85fb0ca9528e2f18ffaa9373f54a4cc5e31fb53ec637686949f5b3eb42f18fb0a9133fcc2f19000a8fb173416286ed237a084434a84cd271d51e60159477900e1f3c22b836d06ad51c61cd837ca48f021c2e885cf248d51b63c68c30a73f15542ae83c09f9f1c6c40391b09f533ea47e7538d8a1e1ab29acc52107693f3e7e785e90bc23f2a7e7cfcf24931794801523388de383423d94709f9b00d40a54fc58ba2173c9244fb98a624e7497283c29f531734a36938d26b23f147dc8fa9273e17942378ffb2002135423d8ea71f613ea62378fcd08f63ea27dccfc51f864e7c2f2802d0b9a3fec70484d509563ee491993911cca513c9ff841b1fa3155419f44ab8f9e12aa2f8c5f10ca93f16a3b8fc51f8f17947ed4fb99f72012438d4fc59f8e3f14a3c85d10b9e0dfc7e891bd24e6144c9dc5479805a12bc22b87fd0f8e0d5c1c192cea8ef11d47e685e520014d667dd85e51f7d3f2626a84689f533f147e494771f514666290919889574d641ab44a9895616ec254547789aa3a9aa3ac4af237951ce10e8385249951c60f681eb029237baa37c4751fb951b69c68fc31cfe17942098ff0a71b17ac9c6546587c60cfaa31c53700a5515e7d7847b1ff916ae04385d10b9e0efc2d580bca8ab14c4a4354458a160deaa1dc4131cfd50de23a84771f6550d62099436a803146ca00542788260efca10d3db078550762099458a80b012c25a930ca8030f141e053e9826a46140d78241017d4e7e2f28ff0a727200c22c538d8bc63f2a91bc6fd246d4bee0f292faa3df1bf48f741cf89fa073a366c1e50d9946ae0f391aa9957079c655538983ce51ba9c3c023286948e60f0923890a71c0442947ef88621fba912c5712449016616b80588f4b079c3d2470b83ca1c2a9bdc42928a94dde016941ca557014c955484b8a02212a421c70110852f6e21d8bda8a7b09ec29e535d804a4fa29a7c11b24f14c8601c9320a65f0b7c9c64ed9805e3b628ddc42723752ed632e8bb4846f0be440441398a2204e211ac237066a08d2982c5032809399608f8e64a5c30bb49c3529d8b024e4a8dec641237949ce320939ea4d7154c368523d8aa606d2913c089284d486e18a943aa3a30c54a0051a985f64d3a763c509265d3ad6226937a9b4b17749824da385f64dda625c51526b9311e010838b06ad30d617b819e984b110408a4bef8686171a5edc5bd0b8610f41b0835f17b3177c2534bd7864e0cd4163453d887203ec94594888a7714f42d8853a97a30b141094bc589fe17d43504bb586060bd45d6c6e50b761ad25cbc5590dc92d9e13e82649013143c35a47c583ca0b7c907478385aa1ca2338c27f0616489a2dbc335065e0a822d5c441022e0ade924811480b313dc0ac867d0406061c15b87250ebd014e0f481eb00a606a40d585b70f0616ac2ca85990ade2d8402c8b6d0da2215c41581eb03de07a452d861b29122da202cc1e903d616dc3c18053035606a42d5851f0b32165402c81ed15720b9c46a81ef14b6235c38081df0ce21adc97085d916be182c776809307a21e943f8467186621704a4c86e48b5707a40f5805900a606a40f681ab1572140c0f78a5b0e0219c441887c51dda09cc2d585a10a8a150c5b68b5f0c0618bc5b445ab90b607a40ef81eb0b5e1b442d58b6c8f8b07ac0f781e914b6077c3e285af086610e45af860716d11f160f481eb0f8919c602c8053035207a40f681eb03562ae417381ef14b61c040ef87a51dda19c43e2c5450a862db43078b5e8ce307ac0f480530356077c02c8701035207bc52d81ed15720b9c3d28eed0a0619c45b6860519562da23d2c273257d19c602c8053035207a40f681eb03562ae4173850303de296c38081df0da24afc42c827b04e6207c5b48eed0866181c5af45b780b2014c0d481e903da07ac0d58ab905ce140c0f78a5b0e02077c2b885b716da1514368885910b6207c95f8433087209cc5af8b690c0e3bb22dbc0530ae201640d481e903da07ac0d58ab905ce07bc52d870103be16dc2a18b5f0c062da413d93428b6f014c0d481ab0b5615c402c81e903da07ac55c85030e02077c39691e90ce116ae0f581ef03d2296c219843916be180c5b441cf824e062424188090ec1016602981a900b1073633786b280b3014c2e2833700b2311c35a41b389c20dfa02cc1e903d606ac5b540538b8a) (ReplayFast.packedGroup 6 0x47c2ed9082aa73549c05a804b2a8e54e4aa59543052a5536aa6811d0bba40d2aa6c5dd2211552e2ee8f82aa3700a4a8d5539aa8e012ca9380b52a7254dcaa1811d052a5402a9cc02d000e1c6c38b87150f9e1e343a98f89023a3dac23d94ed052a30c409983571dfe08540be9538aa931774a9f55478bc655162ed9130aa8700941229188aa833e2408f8f72aa7f176c886553d8a2a0e82a9dc59103b154e61c18080aa6f5484a93d5270bba53daa9ac5e3216d54ce2f18f8aaa63141c040552d804a008c80e5527aa4e046ca96952f8bc64202a96c0b50bb6178c7c59131004e11d4a02552b848a4612a94c47708ea4282a93c0b50bc640f47c5802308ee51e61b79478a7df11d49f75497852a525a1b7c37506de4feaa92c28b18493dc67b880270046413a7b8cf9300563dc2a91c07b255a0202a8fc47708ea417299fc00d264e1c6c1e28807267e0f0294bd29726b9547611493bf8f3220c2399c475277d02d62ee80b481a3442408e951e816b53dc068811d2a3a178c05a80d1023a047c2ed903d1fb644c4840847b00961c6c99387cf078a53b43998f48816b034408e80b52a3b00aca80c5e3207902d606885db0bc6011c3878741023a047c006951d207a420423d81cb264e0f1405a40d181a2548205ac3bf016a0fdca8055218bc644a2994c3c52651547e8578029206954762f19130aa0f00b40159018aa070f149f454efa64e1c543c683c50ea64fa2a70c0412a0d455e94b919286d7011c38b40d18bc603441b5951d22ae177c1ef913129c242da8abc36b01a254742f1950329de176c8ab551d8bba178c08d9048aa370a548c440d18bc603441b394f8aa330a2ca85550181e2033a068c5eb06d639fc1f283f701a2177484640d1a922146c02384b508b61ffc0e580d121c1500e0e580d0a143540481f436b86ce53e41f2949106d600ac28d9439100e1f46023871a86d742841b587d0a0d7406c08d90648fa3178c811811b20d50dae850800d07ca0efc1fb94910a360d9ca7c84b5008e0dac3e850a186ce53e41f290a1008e00b4a48851b100650e2850d4030bb600b41f294910a360d9ca7c80470bc61c6c403845908ea417408d90a0aa2f178c8705403805a0f94a48836729f212d428d804724750aee15d8212a1570a440fe436b86da0dac1c280472156408c08d906b039603443ff94030e1d03463a0875901a151e638d947881a3034496a8162aa2b05f40995513a102046c81e54d180825342a88c47528c9543e1c28f34aa1b0bc4119550b841e084c175823aaa1342dc10f90a4aa0f012c7915505a17211ec80d55038bba430aa80c11b210553fe03e807b070608546e354fd809648eaa3ac2c528e953ee09b80b8816b001c00680bb01720c1405a54f9801a526c1f293f4a9ef178c88554f588ea36fa3c5c029052a11e43c554f3873e0cfaa78c13b1fc553be1f294e08e670404003800d29221ccc9cd478b82661e2c6dd54ed803a0e1c9d754eb8f1e36eaa74c04b096a3f3a61ac101000e30d29c9c5212725539e2908479272553962909196a15717ac2f190aaa9c712d49664c359db230d403f50558bc63cd27abc029052a11ec09993ed06791cce2ad80b880cf41547ab8477005a089401e817f0716311c3998066a9670034a5954e188f200a4a48851b08b21ff43a8878527d3001c006829527d1537e130918ea9bb089403254db988e00f497854b38202463c07494ad86220762a55c41928cb00341e183bf0a360f149d65341a6821f2290ac5211006115205ad221016a156ca48419d833a067c28a807e9f8314142524fa98b6216ec2724819816e02ec2b292208b970a9c90a85c509c904ee2e5829129363ea4a0b813b1f5a306415280351032135426b82a3292a0c8c1808303049a0b2c1098211042a3f04a32846f028e01cc05e83eb07e652caa32c02d249a493c1c183c5295a0df240ccc1905220d242e6837f233e11a4236944f1cf60e0c237848d0282160c19f81ef1be601ec10a924c8b570fcc19f413ba8ca04ec7de82911fb216ac3fe94aa8b5700b43c287c703fa20641ab85f3200104eea0b85d10b9e021c09d85ab002e00d4154413ba90e0f94043800702764ff412680bea5831e343f2c7cd0fca4b043c454d98f9a2014a6bd33d06ad49262f4924887b3021c1ec833f080a0efa42fc3c3077e160442f54d588220f62a69c2a30602051aa67c0350a16141c0a3809f00f952fe0f581ef016d16ae1f2832f060209342d554a58a0a12b2a2bc02d29494ff6a0b82a2a48f0bcc0a3523783c248da919c1b9028d3eb608e82a48b9717442e785cd1f52172c23792331f5a515c01a9465023a52fc7539247183211ac0a68017099e4ff405380a5067e528e20586350c461ae430b548987d6043c05d51cb806a0fcc0dc80be9f5b48cc23785cd29a63eb401a814d1f9a06e40db91a929465224753846b0b0248242858539067e472c27554a39f5a491ca44d4cf294611d4a4454d39f5a0474a324fada91211ec7d654d1870e4c4a3e8c45b0fa20ddaa67cff308ea3fbaa37c25f04255196a378fd887b30f64a3254579fba11ec7d55437a86e515aa66c39b00f95256191832f065a0b2c9dbc23b042130662e693b696b752545ad81a9183152560d59494a9970e741bf53b789864ffc2345209831606340b682112412084a8e5c5cd0c6a)) (q (ReplayFast.packedGroup 6 0x3438792b301821cc41208245078a3e2470580bb1e8e03c4894838b29b947ee19980b5222a00b4003800d0086072c38b87110e1e43d43c691bf0ed608548c9935d04823e248fd911f01824b4e1e292a1817602fc07881af019e0ebc0d651fb9d1e50828b2c4d525793de68b285e521e111860a88f79023a47ecaa2955d255e4b4c2f280b52afe55dc99f811d005a176c8718f4b08c21c4c30492a11f191826003810127f2537c106807f00f60e74a5344618bb63a5c2e68007001a09041228f8d2912382c30491390d8a1184a659290a9bf0404006918f01ce10740ec52a187961f9495052d3805a00f41c5817f044a48d2957c5db1fb947eeaa285e52b0200b40218711237e1c5c3c6870f0396001c00691fb267e176c87190f5042a4d4ca6f935d078a09047c680bb01e2033611e80cca3f7560400685db1d2e509a8b5ce19064143d6108820f05564aba7bcc3330bb644aa74cc413233d103620e840d067d0cce1998e9888e7179485b43339ef211d4016833308e602d48b5804921e945ae7bc8475005a11cc05a9553096143d686d95191f853de601684730bb63de48b58521016a012438a871123461e7496990f4a2d711cc2ed90e286670ccc74cc4730c0342dc2f290a48667010c23980b5005a1c6c19984752a9a12c6a6a91168667010c7bc802d0e36201c29083331ef2010c01685db08e6148405a90f50e3612c2239c4730c023a64a978fbc8c0347ec23a916b008611cc7bc8007001a554c01385210396329c400876b0f3a06b40d783b3076a42dc7bb90bd078a17841fb80bf217618048dc55618ab214d2a7dc2510c4d47ee2ed8473217145ae2398e99816a42c2239c02d1d3211cc8b5945907ee47047bc516b9ef211cc74c916b007a010c016845102a202d465387fd0f8e0d641ab83c507960e0c003800d02423f547a194fb1f0945ae01693929d3345acac085db1d3145aeac08473005a5582239d16b08ea176c2398e99aa5e3f72258d19f0fce47ea239d16b08e611c423b8475005a176c7bc80430e361c44403876b1d3214840e584b0ab03176c05a9118a6834d041ac51c18a42470465354f38a424704a1c54ab8e36526e40387e70a424b4a258d1b1035a12bc258837f070655a41e583c7109943e626d90c78836467a7bccf79218e00b48598027005a0034a1d8dd7284d431e7bc94ab218e3f5c2ed951908ea53cca9790f8a18f431c237949a832f001c1178196aa2306bc0a454ab9ef252acab08475267d52ae7bc94ab218d53e61f293e8a95711bc7bc949b88a2054400681210bb6509ca32c1ed066207ac19b82a302914cfe2ed91229a4b19542fb8d24a18f104ca324f79816a4cfca4d802d004e431ca7c8f78a9374cfc05a911322d6176ca55949b2a214cfe99f80b5005a42c299fc0b522264cfc8b5c0b508ea55fa87ad0f50bca45aaabfc5db223155f62f29116aaf74374abcc5e52241526e20c949aa95702d4a558ff2aaef003420a5575a84e40e2ab9c5e1223555c6ab38fd6aadf179486e556d820202e2a6ac5e521b50f66a6a852f0a520f62999c049266555ae09d8f5eaad3010c9895519883e5162076d2bd083e09849e692c52ace54640765567a57a107c13093cd258a03b403b837ca55f094495754d5878653541e0556584ca189aab1c30b04c95006a008358aac3010caa950f98bca43e220ad2270829554e38d954d900e1f3ca6b54d988ee00aca6c533f80864cfa402c00d0f9a2014aa4c33d2803500422c552f801a4af413093cd083e4e0c07754df805a010c00187110f0a460c8ab54739c22509aa2fc0430e3550860069426a49b1324a654415a7ee1054a10481ba212047481a4375a76607621b9d0b5023e419205ad53506ea02d42ed95392aaa0dcc2ee87cba0f2047c8844373aa960a54014847b070a51cc1ab924d0f9e1f2c10a87d110364bb41b9811f21be3f64a28912c86e741bc9628fb4816b0dd405a945f2a9217741b99106a8bf02d401694df0bb6517c2f194df08ee54bcaa2545f88ee00b483e912122460e1439982950f9651cc92691a321ba0854a2f8211058a4492a6fc0b529ce176c85095130e661f2c8d18ca686eb554c1ba94df00965524aa680290bba442c00187851b76085410e90d9041e0944a9b92c51fa5537e1ba804b29be178c016954508f6525c38a8003264e3e2c3a987852a05557e29a86c6aabb176c81f555b88f21162aacc28f051a01faaabc02b08f64c9aa9cd083023e44aaa1ec3fb0fa250f2a73d07d023640e2a6fc5e32599305e2e68c16a59b44a408e903c86eb012c1b384b52aa654e4966880707ee0fec38d949b004a007c2f585e31f163d24a6f90e086e741e408f811b221240d401494e706ea0dcc9665333843a4ccaaaad129023e4202aa5d54b023e04748045553816a55462f19120aa9f0f1470555418fda205aa9cc4b5236154de1fd8742a9f70404a7d8ed8982f305c8e886c6a8f300aca3c552f86de539aa93c80b08fd53ce2ed9174a38714848e18ca788ea329a9f6d19d27da0d62097c47506dd02d6a9a9539016a047ca9740b5816a549ca9c9541048a0094a9b8007001a552ca95829503621e34aa193870e7a1d541b5804108f6027404b812f078a03c40be83c1077e160c7478fd91e8e4424897840900fa14a4a79554ba0fe046c81d554788f6515aa9bd5392a6e) (q (ReplayFast.packedGroup 6 0x4b2e41b92cb005a5074a10c5e1216d507641b92cb005a42ec02a80150026476c85e53a9a89244e2965d49b002a004c965871b28be01249d4952f21c2438c2f0944921c94ea600a80131fba5124a5b51c1883e4af4130956706fa141ca5d83aaa143112c1d54837906e470420993a9214241f486e8133259b4494950c5e122414a5e0068e93284e4482850c02b23824a5c20992a0906f0054009906b106e00b4a7395132596178485094492599500e17582c8a5fb020403e828b0465487600a8013243920de0068413106e0f0c1df851b078a4bf29fcc6d50cd54fb62dc85c509ce39ea9f4c4a50cd54b2601092c8a73711d4a6b538b8ac212928d2c475234a329a9a6c5c128c543ee29090faa68307ec102823e8267046c09952a1883e4a847eb4121858a048299fc0430396058e0b18714a5fb0df48cf8383095e4bf43c452cda082046c84252b38ed221a20b1c75d02c54abe25b923aa49f0084a6d51fba3661c9e0e8872710d14706015847728b14676843811b20850ce62099427233e176442f85b90b8a0ce27d5c0150026476c8924d258c82449a618c5e9224920de1d6800d1f56046c8fd4805808a03023f2c6690cca1b5c2524655a82e0caa255c30f058d05fe17a939482674b345e892b326e616449af40578026015400a91da80ab02d402a8057026604d608d9036826702d40bf805520f5015e02a80b5222e02d402a817f20f6047c88a84770056048c00683492afe176c85884a9054a0a54a2b87fd2872329c28d9113078220141e285ff106e3494927405582fe0154aa585db2a524d04016945900ae05fc02a954b0bb654a49a0802d214251641fb91c080af104ca7340558956015c23b9341005a05fcaa2829518624a5ca6c95530eae20dc09a8133269a195417180550a06061c3a4d38b0ec112ae02b8477268200b4a2c8413233a015c23b9341005a12ac09187e501861d24a2c83f729b220dca79933f224a0a54976519d8fca015c23b84ab02464d048ce9577255e1d2414a94d91fbe20dc976519d8fca467402b8477268200b49cd52b3a6e64b340728bd0a33b03b47eb47e580ae11dc9a085e50bb6438c14a929728ae1d5c3fe919d2872329c7be851b290e4372386c4e12579015e255811f225212ac08f8e8f001a509c255811f268205fc09185db2a72015c7a3829508f60d2425482a5016a447c61a8f890fca179486f92b3078e1c340618749153f178489647498b9a138496682c527d11c36a78870d02021d2407c8a9ea60f11dc62392e70f9d30c69a0802d18621e3c94b4057852a11ec0168057044a51b23f2c47b005a1f92255c17f001a38fc9fc934102460484228817f0bb654e4aaa8c351ee611ec9a0802d02fe4fb425593070eae1e3ca8153f9a84e41f29a0c17f20d605fc1b98477005651641fb934129e642ca9a0c17f26820dca9f6c5e109aa4212965c521194e11d440092cb28b14fa69f38698a75300ac23b939ba8b20fdca795353857253129a0c02b08ee5072969c7ed0ec94b3616284e1036608446258178a543011438d5297805611dcaa651fb9c76509a199c5e5207905fe199817f08e51e9616b87a4a03f008480f4333a3f60ccc08e817f203547ee0bf80b5216205fc852802b066604740bf85db2a0a54bc7de804328be1c3c3e784ab06ae12bc1c192bb280545c687090f58bc2439280fc38b007a4c4a7d5c00d28e6407a199c17f066642d261ac02d186916ae1f585aa9eaf1bd43604c35852a11ec8fd47e58e2e53ba3aac5e522e118262f28ffa88c30f14003800d2541065e1e2956882ff11840cb804902fe065c1999296832f1f943aa8197023a118401681510b9a001c00686091f560a5423d817f007a47ec87a952f1efa3cdc0808f57078a4e6c05c85b10b76156c2b094b3186a0de423252b3805a0d649a087cf0eae06a409a51fb87964fb27abc47b052a00b40038f57249e05f4a1250f58c9255aa7d5c7e50eaa065c08e8fab2a5e40aa304c7e50eaa065c08e8461005a05448fd829508f605fc01e90f51fae43747a293871f0e18241088713042a0904aa7924ea1eb0034abb8dfb284d05fe23d802d292e11ec14a802d000e1c5c38d8003264e1e343e78751078a30c41ab813327d208541c1817d02fe43d28fdcfab2aee40e23f2c461005a0ccc021945f0f9e1f948fd92978bca4b328fdc02d00061d4438b878d000e0a5423d949718624c9c1ab8133042a086c1e2838302fa4fa487ac0811dfd1f9601680430e221dac8df87170f1a1c3c0e58755032e0474003800d23f640ac87a8215232609043f2935d1ed64b4c9a947e5a3f61d540cb811d0fc947ee021802d00061d4438b878d0e1e517c3e781cb0eaa1184003829508f630c41ab8133042a0e0c0be817f21ea020479b47e5801a386caba4755832e047423080b5206e1f9423080b5032e047481b847b253200b41a48007001a010c01e8fd51e864e1c7c2810123f61e343aa87cd026a0cf40d793a8a3f7001c00691851862090410a948900fe54f403d47e588f600b405a9497264e1c5c0018f85078a1e343a893e8832f065c199879f8bca44a20cbc33321be3a3c05a911502a204848fd8fd92aee447c959803d1e8e065c7c48257848a0f2c3f2878d0f3e4a5a0cbc007001a04049fc819729be092c12b80b7036e0a9a959c0b5222a55dc88f802d000e) (ReplayFast.packedGroup 6 0xc2c0cf8907120a3ac2090cae9014e01cc0348351015e043404f808d00ea16b418e81e105560c8c18481bd0242241c6028c0317c624146008c0b002e07cc8f881671be238e41a68c0e82430bb413281f1024214440cf81671f8a005c1b08347094904868fe837f03c20d7c54188191c3a30ec48d8beb29c6059c0908e3303e63052719ce5f25b239aa40cc1f123fa0bb41a3881929c6118c75285d89507199c6d181671f8a538c2e9866a9033119c232864323290d460df81c1065e16f408a40a795d20bb40f381e1014e0d448fe81bf038229fc1978309060215842ad8a8514ea29f47148a810ca2114c77292ab1db90d460f381e1014a29c457482ab031604f41a88671047a29ca1a8c1e103ce29d453881e514de07cc6f88e390086303ca2580cd8eb646fc06640a783ce078443a887315d200bc1a88a79014e56bc0f381e106a229e4053802f014a29c443a8ae905da2064191832f047a29cc33882651c66538a3f7c1f31cbd0d46052808d03ce07845388ae905da077c155823d14e619c453795b1031604f409f81b714ea29f4abb81f3150637c471c87ef06a2303aad8c1e103ce29c411e8a730ce229bc17695b1060256ac53a55b1878a077cabb92210ace185a052cae905da079c0f0830515de21cc43a95ad005e0294ad885bb03723ac40cf55b183ce078443a8873244256be09b8016ab5b079c0f081bf038a048c09e813f0ace29d453e8a850ca2169418c87af0d954e168ee829a95d307940f381e1148a2ba4577c305015a4adc2de81c495d3079c0f081e5148a16b418e83190b3a077c0288ad7047a2b64338830b0502099456a82012b5a0a9c1808adb03e6089c3ca886310521ba49c28ae915dd56b60f081e515ae0ba456d95ab83e6393a95bc0ad256d56260579588856f040408682b6ab370c342c3855b03b24ac4acd55a980f60bacac955a7860a569601881be856f0c340ea81db02de16d415b4ae98c3a2ba2607c04325d12fa66078bf517d2567461655a3841e0b1aad0c5b303b1560622695809d57079c0f085650ab629e4540834b08a63aaa758c167002d38ce0b3819c9c5347f417681c10b76156c0cf816708cd387670e8eab1c5211ec76e4e1d9c66387423c8eb09c6711d423b8e329d4b02d402a8ea4ab3f145c9b4559d83e64332acdc16f002d56661869402ab270c1415382852b25565e2b084a6ab2b4f9c3145593850e01ea974d2e902b92bae0f281e115d62b6aac8c48b2afd55760f281e303ce078455c806914b530361768c0ca62b1b54a2086c10b0a155429a526584be4fc28aac46f0295453e0a2814b0ac20712606c50b24c917c62f88c0ca20315542c2833ea1fb05040cf50fba2aa14848a750cba5b212d486550eda1f64402874d39f2ab940be2ab83b70a7140b681790e921da11e4816502fa1fa4c5481750fd88f611dc87e558f89d2139c283837cab1b039ca9dd53b01d5562e2b381c4ab1315940e2558785ba1ee2ac2c13d2441560e2c880db03ad56061478114aaff18fc235557786160a0c15355758a261ab2ab5c63d0cd6198c28982f50d654b7e20d92deaac3185430883070abe1b92aaec505274155562aa85052aa7160419f554f88820df2aa6c66306060a82a79d4f3240d552e1df8534aa930c24910552d87960ecaa94c1b90ad15466355851702ee05d4a82c30d0591510ea2192310785540e28b82fb0d6553e62c586c6a9e70d949dd846aa9e326744d2836913554f2690383610a0a4f22a77c6f70d29539e1ef8360a9c707c400b519d88ea46728f7c57723dd533e28294ce839f15340e74cab8e0632aa8d5c70323551cfe013873ea4731bf491c54df868a476a367c6ff0d9d53762ed921ca9b3009ca96527b806649eaa22c5152889522e044948aa9af0d0c8c354cb8202021495e841f01d2463c2c694aca98b3cec2f28f54a967558436054798c7a176c5f754738c7a4752a2cc38b044a4f4204dc05f0135507600785d8a80b17948b6540188261bb4a13862906520cec13253fb8daa1afa93cc3fb29c549a61a19278a33b201c3e79400a0d7162434c438187020f0a3abc1cb124510560f8834524d10dbe217884c8673022420a41358daa186202bc057233a01543ab8057067252cc09a836f28b2539a19cc02d28e504d609a9459026a467402b805520d60ce43abd21d2a510ce6016941d28f104d619c90b10672015c09a84770056467402a94790eae487488c47578f1e1d5ca9594f91f0904d609a907aa2fb00b49fd405780ae501423a94b3233a015400a80130bce178c2ec863d22f95016a029535296552ee2f590e4a80b52cc0169404a967004c00a8055233a476c19c946280af015c8ce54898bc644d2098c1e303ca04c2940c5050d2d0976160825d042505760f081e502b94676a44928128b24672940d0bd2912015400a8013005a501423a91392502179c89d5489867244721b7c36f272551e63e78807001a5522a39c02b20d551b6013871aa40348048d95463a236178488b545988ee51e2a0ec36f0e354b2e1208618a52f179c872433988a20ce2692c6d50c2120de1458116867320dc0a8800d0026005402a833925964a5cab7883702a20034009801500aa0ce496585d9069247047eb80431a4a449425b941d100e1c6c01690b2a83b015422b912708ea48748914d25801a004c00a83391a49))))) (q (q (q (ReplayFast.packedGroup 6 0xd4409b809f014a079406c80db01a607d4004800b00664ac403685610aca0dec0fc959b077a06b23f7c351026e027c052830d03ca079c0df832f2ac61e4e1ba876b822a16d40ed475bab0204542238616837f04dc04f81be8e6f07940f38a5714aa294c2298e1d28823b92291c27f00f50f3609b809f065a06fe0df8031229d07d60fa834d002d07e60f281f9047a2c44587834b16250dd6525823d14910d4609b809f014a0c340ef830506a2564c04f95a686a30cd412742b984521e644244137814a027c15c830d05da05a415b813703ce4e0c0ea81d90b62161c2c992b10382071409e813f060a0c2423386c3058e0d4420a80df106a005c43c88991106567443e4351814a0c340b48374857305a4176830d00e607540dec0d92b45027e052830d013e0bb40b482b7037a04040ea42b783e20b1a0dec0a5013e05a418681d9014a027c09b816905da0c340ef81e70b66161c2c8858d294e04f409f81b703aa119c1539433231e2244a0788951132220c13e845310f21fbc43e413782d20c3409b95a125c1027e01780a5061a07940f3809f02020214436807b10d6005c0b781d90b2220d48c7409f814a0c340ef81bd015a027c08680af056e0a9c18481d502de3f1430c42b7814a06f404f80ad021a0c340f281d50572558c0fa82b7069b22bc11e88b283eb22c411e88b4837b00bc052830d03ca077c0f395a900f62924338823d149506b60f28b0b160a2c245818b01075e0da475b4161863a0c642fc917f277e08aa090c287049d029e11387930da102960f381e1014a029c0908161035a07d4017810101ce29c4128827d060a06f20fac0a7024205840d682ed03ce07840df81c1060a16ec53889011206067c0348eb0835b0784018813710320d341828287015a093a0b0c121014a07940f381e1148a2b5c056810702b9048605380a503ca079c0f0824102420c040b088a71152291408081bf0062466a0b0c301027a56140df85651c15048605380a503ca079c0f08121005e040452280e7069a0bb40b38137106a0672090c0a7014a06b41768161256207040e28137031604fc1a6810900ea07d4090841506460b1a1a6c1e703c221cc43a801682c306b405385610aca0d3409b81bb03ea05821a6c5650ac216ec0d682ed014e079c0f091fd1c52067c0b381f510e621d453e8a7f002e00cc0388eab14ed07d60f0806900ea0d7c0fc81f503ee0d2c4898915002d07de48d8919002d07d64878911002d06b605380a503ca079c0f08a4515b6041c11e8ad906164f8c0d681f70ac2159457181f515bd07de05381e103ca08f456c8adb1152229c0e0934f106a56ac56a41f583c207941848aed0ca222a445385a90b4a1b4c427885510ae204c40587ed03ea4ac40e08017024611fc02b848283eb0f140f081e515c216b42d2859d0376156c1de8ae7075e38942918477079906b60f081e515c2079c52281df2b1248bc0e282a715be0ef457385610ace0bbc1d7866715d63b42053c0a503ca079c0f080a7035a291406a823d15b106b605380a50112021400281e1035a042406a8075024207d41a681c10ac20d7c0fb81f9069608f4601434d83c2029c05281ad01aa0bb400280850112042403a812103ea01cc120818b027a04fc1af95a306460c3c91781c50ace1b0c10782cd03ee07e41a58be90c864c920fccddf048a39520fbc23d180d07d611e8c04835b029c052808503ce07840b0830906022a140fa8a790aca06b40e041f583c2079c05280a7010a058411e8a7301c629ec1848a85060202240d691fd038229fc2b0855b14fa38a45408453075e3b220d6c1e103ce08f45398a750632048c0c5813f106a29f453786510da607cc42a91dd053905862d485a50632079c0f081bf038a048c09e813f0aca159c53a8a7d14f22a1432886d310aa4774405829d090607cc1a58a6f00f229da053c0a5010a07940f381e1014e291453883052b59029e0528085020e029c0aec305049d029e05280d702120224042800503ca078456b807300ea029c090c56503820fd409f8362814f07845fa8bf903ca2b5c0528089010a00141558bf7014e04840b68bfd06f603361b48e82814f07845f08bf903c6029c00080cd02ba1d6c3b581ad075e396a090cdd51c860f2c9538e40819b07840f28ad703ee00940148bf3027a3742053d2e90096029c6e1837d1bc5029e0f281e303c21cdc39d87590eda05840d684af075e0dec75b40a583c20aac57480a5014e01a403980750242062c09e813f069a027c0668bf517f607d41af8bf70696377c6fe8e411caa009460741f5888e56241978114819b078406682451b9a37540fc8be503ea303a0fcc1f9181d03360f381e11be238e402180cd02b90d360528ae9014e01cc0348121027a04fc09b818b00ea07841558819069a0d0448d88ff1222242c0f98df11c7239541a78c0e869b07840528ae9014e01a40908137103201cc09e8017121256ac47e412195d2029c0398069014a0bb40f08351013e04841a68323244216ec0cf8167047a20664808903002d0d36128823d05da07844808903002e059cad14121814e0d44057810d013e2ba48fe807500d2029417681e1037a0c8c1848301024224044818bf1002e09940b3837f02722fec1af8a8310323872090c0a706a22ba4034809f021a04840dec2ed03be078491082a70b76) (ReplayFast.packedGroup 6 0x2840b4830d00da0bb40348073037901a602780a102d20bb40f381e306320c742d4809f04020c34165866f00d20adc03680a700e2005c09c8a6701aa067408e938303b229a42c38a6b08a63a3206ac04f014205a4186806d00e20834a9d40718402013c0508169061a01b406182ed013e16b418e859d03c6079c06f80e101a6297cad18a65270629a403c8a6106d2100c12a87ab0ff501a6028803100de01c40348da314ba298453685fb05721a82053c87100e6036410740a180da013c04f81e303ce078452d955d11ae235403980a101aa005c962816706164f62050c1e3013e078402781e714b601cc5aa806d020223545ae88d72aba16b42d4831d063216740288b59026e1fdc05380a10cde05bc107813116c2035c00b8167059905be46a88d701860bb41c887dd0f3208a4100840316c2035c00b8167059e0c8c090823d16ad05861b48402814304dc42a886303c2078c04f8051009e01b4aae8b5d03ce296c0398b5501422da446a88d705da16b42d485a5063a0c642ce82ab02c22d8406b801702ce04e45b1816f07260e4402b834b069e2d7c0df820f035906fe6d18b6b0c062db432586ca835b048c08e8e1525d239120b7c16705da1f743cc8229040246cc2558b6e82c304dc3fb8863013e078c0f0804f03ce296c0398b5500da2d7406185ad0b520c642ce8051041e058442286a116d646cc2018b6f0d1204c20b0c66d072205841b491b316ca1a445b7413783c2078c04f8051009e01b4aae8b5d03ce296c0398b550b5a16a418c87210fae05bc5b0820f026e05845b7866f0d122dac2fd86a082df1e540f181e111aa235c0f38a5b063a0c6406b801702ce029c114816f040219bc16640a791aa235c053416f8fae1c840f181e10b5a16a418c83930d42015c5b58da3023a3a3209bc7d70e42027c0f181e1009e079c52d807316aa01b45ae80c305da16b42d483190b3a014410781610cde46cc43287f908060da45b281370d161a845b5416182620e442fd959f16d504c61b48b6502da0b32050c1e303c22d6418e83190bf205bc103822880db013c04f81e303ce0784028806d0142296c5ae80732b022d545b485f902622d8461293e3050e2d645ab816102df1e54414917e82c30c7418c82290456094c1228dcc826317e40f081e30b5a16a418e831902622dbc8bf830f05da20bc41887b70f320e44114836904022d940b68691059d04c62fc85ad063a0c642ce8631104e20c48f48799236617a411440cd8b5a0c742ce80a58c6216fc374406d809e0294036830d02d216440ee406d809e027c0f181e703c2296c46b8b5d11aa01cc5aa806d014f17ec5b58517277101b60f1809f03c2013c0f38a5b00e62d540868b5d00da014406681e303c22d542d685a9063a0c6411487970f6e0db41c8406d814a013c176809f0b5a16a418e831903c6077c0f381e100a2029c039810f021a01b45ae8b5516ca04dc0b6850b0b120cfc09882290f2e1edc1c883670846139429283e3292104c60f181e1019b0804ab1820716b10296027809f03c6079c0f080a5014e01b403a8b5d06fa029474181e303c2027c02781e7014e01b45b08b650a1605b40398b55021a043c176831d063216740288137019a08041078131045104de2fd8b6b0d164e52098c30b0f221e548f4882922fe2da430e8b6f24ea46ca066c1e103c62d94ab18b591bf2077c1fd82531cee021c96895530785029e52d93b514d10296257919f009e027c0f181e101422d740668b608143013c036c30d02d20752027c09f03ca078c0f08ab9061a013c0ea809f009e078c0f281e115724ed4565806d061a228c0f38a43114a05bc00b80a5157a0a1c050876a814b07940f1809f009e079c52180a7089604c408a8281014904c60f181e503ce027c52188a3114a078455c816f009e4ed4565806d002e0c34051808703b62b142c38591159a2b1c1d78e86814f07940f1809f03c22ae402793b5159601b40408671014b08f455f406d83c607940f38a430b5a16a4028802f00d601b4ac08abb15862b3c2fc80a5157a05841228de8814b560456785f9050e3094563917f06d220bc3db8390809f078c0f2809f1146079c52181e11572229402880c30202036406d80d3157e2b1c052815102de05c49a7801715960064035806d15762b0c1bd83691bc6388472b8245157a370c090873b0e720c1c17f87530e222b445608131040a013c42786d2814b078c0f2809f03c22ae418681d903c607940f08ab903ce290c06d80d92761027e052830d013e04dc053800d000e05bc0ec81d50b6216440e2832d058e06b403d820d01d506b605280a7061a05bc0ec85910b260754083c0d90c51029e04f80a5061a077c05382e906020a9c0d6810703b616c40e241ad835a04dc052830103ca079c18681df05d20a9c291959306e906b604f83012b49029e09b85a5063a0c640f281e700a20d440fc8201037e0c240fa80a703ea0ef40df832d014a0c3406c95a302e206b20fac3bd03f20d4409b80a503ca079c106837501a601ac0fa43bd837e0c24197835103f2080409b809f014a0c340f281e7077a19c43c943bd826e027c2d2831d063207940f380510eb6029e5268a49148e29640f980a683f31fbc1e68351026e029418681e503ce0b1c0b881ad10da21ac1ba80df2b36005c9a78033256215842338736835b)) (q (ReplayFast.packedGroup 6 0x81600680050409275e41a8043009237dc01e8dab0096380c75087531b9e51e46f983311c1a30d46f7803127fa20c248dc03d008636aa488c911149124560f781e903d62fdc5ab809114e124460f581ed157a024458149079c1e17847044903906a01240258e7491ff010c0e5935091af1c6c8ce48b583de07ac043941a915300c4a7148a5868e176211fc245047d211601788450ea5220e43c947310fb003c00494be90f3004400594be90eb460c11f47ef823a1fba438c093171920c62e281eb0b8207b4418814890db02249fa4845845252fa41ac3cd1c7d20c6251811d297120a619b833b0465204e2d480648ff3385c6ed479788ee45f23c9cde5004a39623a9c1ef03d600bc05c43cd879a014a39bce23036237921bac73706ea39f239bc21b283d07f601681fc879b146c0f781eb0e6e3a3c2df83cd011a021c9478e810152524c0178035095e36e470d860d003211dc7428455244e201c9758dfa8c1b17142e483670ff102a60f781eb297e02a405c43cd8e6e1e4c740860d1d0a3a3c02b8797079a39c2306c7931d021cdc74780571cd21d4c30647939bba1cdc3c982451ca11e4e7288ddd06620cdc0f5833b03da093c3c9811b007252e48f181468f270cdc0f583311c360a840d88b8511b60a543c98e968ff72e1455e812917191fe61d1936e840b07bc0f580bd0172021c1024737a50e3a1408f81e903da05d426c87368fef0aa405e47ef83d607b424893a68fbf0f7495343cd879a1e423ebc01f043646323d5c79129be16fa1e6c1e903da07c41628173016a0f323ccc5e71dc51e5e2e285b903d207b49a54793989a1e462dc934c879b537c1e6475b9da6389caab8ea88ea707a40f6813309c205d23a7c74f1a7e055c60f474f82b20554615473b896a12e477147378bce3a72384cec30bc23af2306ce9d0c17178474945a98e621c3a255c2b11d390f3608f85be859f4b9c3f342a983de07ac198833b049e0f3415482050682177401b80b9001e0b3a154c1ef03d60034a184205879a0cec198824f03de07ac10282a90172003c00882cf859e17621dec5b90b8219142d443198012002c2ec42a986760cc4127802f1d0202342e285c907562b74749838b1b71081674083cd06760cc4127808d0b8a0cdc0f781eb0b9217040f685db0d6a081405c802f006a08ec1d584ad05522b7418c8e631dce3714717829508f62c6c030933686330cdc19882a903d607b41c58db31b9236b41de82951a4e17ec99b42059d26090419d8331049e3a042e685db000a021410284ab0b8a07ac2e481ed063211bc0a3836d0c160e8474b847b08ea38ac23484d50bc238d2305c33706620aa42e286b503de0cec0f6807d04760ef46e485f38076462c96b43bd88f636b4112838b18c6193c640436d9c1a11ec6f74319800a07bc0f682411d020cec198824f0b9a176c042820509561c2403e84970c1616e42e085f306da0c649f6853507790c661bf81ef03da01f424b85db0c16173412083290c1a13545b38319071617946db43199b7e089418c47098b8a07bc2e481ed07060eaca128dbe8c1b07bc19d81ed00fa0df4a8586210d810db62e281ef0b9207b41d0807d03f236fc112836c8be7090419d8331049e3a042e685db000a021410284ab0b8a07bc0f485c903da05d42df928709b20e8403e81f91b7e08942f08dca8b7f16e42e085a8895716e42e08e5d1cc637cc25585a98a6a014a255ce6703d607b42d4814708d6384428d847b287a12ac9438e588b53171419b83310b8212b415194b8895707bc0f68e3b29b6517c6d987cf0e1201f2102c0050bb63a040f781ed004200b40158db3040a384224bc5b90b8214e40294463852a089499b43cd84520cec198824f07e23a021dec641298d0dd6112821f1c950db62f18dbc86a3009c98943198b8a0cdc35a81ef03d236ac6e28dcb1b921a745564229815208a2115c1ef03da01f2114c33b0662093a102d4b9255201ea0fcd4191b8a0e1c75e40b3804200ac6d640a9815202cc10283c507ca18340fc4205869209041e285b90b9217041d683f50c1a181c05980a9045208ac1028e59063237cc21183fb29f649ba18cc1ef03d20db2102c22b011a07bc0f48319040a0d441b6c26101cd0d462e483490b8a0e8c1d685b903de07a4211862704a20d44488888913ca275c063853c86a350649378e0907f63af21a7c51b00a50c662e383ad059f16e42e08053241616e42e08534845707c41a18bef002e015c1158e8e8453181c12083c5065208a45b3862707ee0b3c72594851be50b3e120802d24de0ec43ef87850f8e07ec1aa85f3040e39f2114c5c10b920d241d683f5015207bc0f480e9078a17242e08349075a0fd4054824107ee4eac128926e83f3090472e82051cba07e40f8822906862fbc00b80571d9608ae23180528453370475c83871b8e0894766420583de07b4a7f41f99b82397473c942307163b320fac497093a0cfa0efc567029d06fe2ae84a6837b143c97141ad8a2205e20cec6b3272a05be287846882cf142c2888468827b144487e413987420ea401992a4826f512435a413183c2055416c8e130301037e282855f067d0356186817703ad029e0bb81d881430bcc09e819e813f0b5414d4071894a4c64253406d89fe017c2fd874f01f901a68b1852122d1013e02782ed01420c340b482c7009e) (ReplayFast.packedGroup 6 0x17141e685b900a613ac2e080010682483429a85dd0026191400083410bb1014e0f6800103de49ec19b80a9067608ec194805300120f3404e82cb068217142dc8211045202cc273845f239102a60298329079a027419b82cb03da00040f7927b0b72170419d822b0a7214d43f78197189a08ec108822901664a7405440b3816607e20cbc0010b72170411585350fde0ca41e6809d066e0b2c0f681ef24f620d419d800f03e2065c90282a9297e08a43fc84ab126d08ae11585b9079a171404e853109ce3a62115d22706520f3404e8337059607b400081ef24f616e419d86fb082618a49db8264816702cc41a422986ea37146d9821d1b6d07e641a81e903da3a2a059c0b302b605648e640b3906a07a40f68af902aa2fb204ec0010bba0272054c337067608ec19882a303d607b46dc8e511d263a5c2318e1a813b00041a083cd066e07bc0f58329013a0b1c054928f01661fbc32185d9032e07e4a1a873683f30ca41e68337058e065c00081eb03de4a3c6ee85eb1c2d065e41a81e903d607b447088a302aa2352059c0a9079a0cdc194809d058e1e440008341079a0cdc198833b0652476c8de800f0b96489ca0040a98b7e0f3419b8329013a0b1c00083410b721704321849700a602a40cb8365078a07e426a920d0166004c62641f980a6146c00d89030e361f9c0fc85eb076639e20fcc3b31d71065e1948053092e0f3419b809d058e3bac8de40b38b8a0cdc35a86968153125c00083410012476a04ec001068207c43d5809b8c86176200dc1ef003600040f5928f07e21d4a00dc00103de07b400d8025003e37ac04d8da68037000419b81ef06620cec19481ed1bb2398c00d8db3013749ec2f18792800302a40fc83e50136489c74080011bd638240138205036238bc04e80b300620e0c11540b3906a3a040cb81f8813b3a0441a80a90136489c0008e09008607e41f28deb004e1c448df81cb0b8a17241d58dc501e602ca000c0010706027411588351d0207e41e2901f1b71027641a8e8103f20f1480f80a907ca026c91381eb03da006404e8da70eb636ac993820508de06c46d681491b660a44aa1409d800e00640008383106a026c0f781ed010600c410a882906fa0dfc1fb84af013a033e3a192d5267d02760fc80a9076e0f9404d92271d020f146e78def1be64d743c687cd067a11bc1b6957f1bfd00067408835015207e41f2809b244e0f140678001003200c4ab48355069e373c6f787c903621ce4122809c819f20d474081f9078a407c05483e50136489c6d3875b06a100060f6833b015207e41f2809b244e548c10a8e81078a20d4067800100860d546e787cf0f1e4d746f940cf815207e41f28e81078a4c4c01680271bad02ce95d80ce813702cc72c8835015207e41f28229042a3a046f28027078a0914a148dbd007a4cec9898739013508a67408de5004e20d40fc83c503de07b49ae82450f1a371c39e92c9070602746de807d00621cda059c0a903f20f9474080b3004e50ba059c835009607e474083c50e361f3c9f08e9281533a040548493100202cc2e085c903f20fd41e28835045211ecaab8359007a1d6c3e48dc11d8a520a114c1f910023a0424983c5106a36b480f8e2e8153125c1de85c90b8207e41fa84971d0208a443c887d015251cc2e085c903f20fd42498e81100202cc04683c5106a3b4c6e4803d0c1a030476040a98b8217240fc83f5092e20042498e8101660f14054800d010a1d6c388879d0fee11bc4188ed30f12466428d846b1dbd20c62e485c103f23a04114888307e91fde40084931d0202cc2e085c903f20fd405480850eb61fda400ce810926200401680211b65200624985c10b9207e41fa8e81006a02a4042875b03da07ac0069329028d1fde1e293268eb7246c41a449383f23a042e085c907ea0cdc0f5833103da2114017800d0b7e1d6ca5c814709260a8a3c4c3b31da51d6e2e085c903f20fd474088450b8a07bc01781ed00fa125c1d0838300f6021410a8e8103f20f1441a8337067608cca3c834f005a1e2498987cf00861e3c6f78dbb1c190d3e74081f9078a20d47088df3005655a2102c34f106907e674081f9005a009c1028dd70ea707bc0f587f6840b07e4013802d0056386c45a8dd683f320d4198833b03f2023410281cb049e1d6a102c2050ea602246fd47539d4208149ce875310da381a3a9c205077e104c10288350ea612d44368e028ea708141e0851b03f220d40f781e929fa380c22d88012306039c128823f1cb107e66ee8205010e02a43a983bf0b8a17241d58add082607e23adc75b12290d3e1a788fe8eb707bc0f481eb0eb62d7c0478a788eb707bc0f481eb012a024c52d42059d420aa409a82a91062081448889e50b8a170425681ef03d6389c769875b036211ec4388a6693cb51b43f3834f2a592446488946493af146ca964911840a20c4a3687cf08de244419e83cb1d11244699383cb1cb904d62ed8134906307bc0f582a9017a3772102c1ef03d6081415480bd106237740f481eb07963bd441a803d009609144eb89111b65275e41a80491c952446ab38e58906307bc0f582a9017a20d40f68de71cba091448a81531221081641a8043007a012c0248ea103de07b46fb8e031b5638146f989d7000a01ec03e8215070651e470682051b9e0f2c61a87891bde1f3c418878f2155))) (q (q (ReplayFast.packedGroup 6 0x14fc0ec81db01b6062c0b5919f141628841d1937b13c120b609185b103e220c444b808f04e6069449081d9031605a411889c7129a0b5c41648318b7a16c408c818b03b220a60d289209013174424187ef0c3120063d287ef0906174447885570c311fe606288dc8f4b0cec15280090026051c17982a3065e0c8c3f784830b7a16c429f81f1001e472c0d488db11f21bfc0d586d111aa216c0ec818b02d208c408c88e111b21e9443747ef8676004c00483030ace1b7c152924705451fae4b2834b12d51eae475834b11c91e664b5809513e11e46047809112c9120e3c886df09051e4617f833b0026002415291d9066a0bcc919824e89070bfc19d85d50ba2198c17a82a10906146c3c895290d451e4617f85bb0b621e441b6824e8f231e640f1860706760bfc2ea85d10cc60bd41508483024619243c885bb0a7e0a1c13e87eb0d661b3c50e8a3d0e0610e43d586250d0e28a23f5c6cf113d1e6630385650906146c32482ff0b7616c41b68121049e099c3cc44838fd6120c2b2855711e1120e17f85d50676174433182f50542048c32487910a7e004c004800f06ca1a8c0dc80b9028e23ac47287f90906238a3f5c2ff0baa0cec2e8866305ea0a8409186490f2214fc0098009001e06bc0a387ef146a28742ab921113fe1a8c05c87f913d2120e27c834b1022120c40587ea8ff316f42dd807507551a8e2e886a28fdf1b3c3c8c2ff0a7e17440468121049e099c19a82890546192436f86110aae1fbc5178a35112e10e43c886ca8fdf0bfc0468121049e099c14483350546192436f85d10c2215942ab81a90f311eae2b6845309e2549c3e0479991e223e443788f5087238dc3c8d49d10ad0cee2e8855d0abe0cec046879105fe1a8e3088289049d0cee2aa8799067615842af855d0b7a16ec2d885d10f561864324849f0cc2513419282d305e20bcc17487ef11e223e445188d911ee23842818e3710aa1c843b193050d4619bc33c85fb11de238c27383ab02a201440c347ef8f9a1e2432485b10a7e1b2c42a8721257206a44e38a33260a19bc33a86fb146d1f360d488ca8f570a940a081230aaa1e6419d85610abe1574007939f0ba218648ec92a905a60bd43d587f70fde1f3446847f78f9a28fa3f7c53f0baa140c3e689550d8a28d40f890cd21da086c92d47cda47a1ddc42c926a8f5714fc47c88a311b223dc3d588550da11eae28185bd0b761d8c0c4805100c20eac47147998baa004c992959105490cee2de85b1067607d415247938ba218623c8c5d10abe157430c4789835228d23b4c1f1046a24b4457897912d6175400980090ba2256c334814b0c9e04a42e09025044a41723adc1f1009e36d4724821f1b611d4e17285f70d411d0e08b874301b603745f8474397f20364658473d84de0c8239bc737024a1cee0d48cbe8e6f13bc2e1873b00a206a467587370e06045c08c808d109a15e42ba8bff01b6337a39dc1a909de16cc0f28cbf19a633ac16f8703031206943b287691dda1c8c9bd81db19be030c06d8a990e7309ec07e473799a6017454c4709823a00e424880008cbf467ca27858303d51956008941c8c1b008c0d888fe8c17004c05a85d88b97046c0c581748b9308b411781e88b8b159caa445c19e5e16fe7a582951e2d16e6320948e8b5716241b0843b08c512ae36f866a881b141427143798b22036c220958303b64d7c1918325064e0c3408b811524b200c40c5840d010e108c1bc821304660202206c441022e04542558441022a046c08b818b0062108c1a2840d29c60dd40a381b904660caa255c18b0062046c25581b9028a051c24f82a2881b10341e080af028d12ae0c58031099607ac1cd954f299900060008468892f00340754495887a11248dc449393a2274c2ec4001800253ca232c0010ca9118e00093c883eb00040fa40df8002037a22fc0012aed103600090e887b30004a2143cd80024e821dec00122010dd6000955486db00042d54359800210321a8c00107b10d3e0008fb8867f0004a13424b8002092a19dc00109290cde00093da86630004a06432b80025042194c00127750aa600092e4854f0004195422b80024a8a114c00125210816000926683f3000490141ef800221720f6c001246107ae000833e83d3000415341978002467c2c1944f08d230647e841538cbe143c8d486b5057a05da059c2c504221a5c17c865f101102a600083dd254a0014a13409d8dfa49c2029c0b10935012e1c192068003000404e860b1de5006e2ee83dd26fe00141b04001809650ac02980010bce3a12000c8350166072c00081eb03de012c947809d0b8a0f342dc805309d6006c0f48ec31bda081405487ef0e7629fc04883dd186502ce04e890680970274029804b0ea60f1405994af106a014c04e801b28be1f9c0a98ed71d860fec1d84153803620d4029820528be1f9c2f38eb903520eca059c001006e021415494be8153006c6f68e0f1c6a06c4102404b800202cc3f78835032e012c04e80a9091e11bc2f38ded1dde006c71a94971cd902ce054846f00a602742e283cd0b7213ac00d883503d217040f6853501663b0c75d8eb9096e48542908b4f02a63102059c09d106a1cec025801b0e2a468c22b8798815320d404e85c5079a16e402984eb015202cc00d81970c163b5ca748ee2832f014c04e87088167191423240a9813a) (ReplayFast.packedGroup 6 0x12ac1498a1d0c9a286c47585bb217a14a485a90b3203604ac9c9938f04122512241c1b903e242921f6c1b90baa004c2b0846a86a70cec00480130746053424185d50ba219ac14981b90b760d4c2ab92110956287447587990c9a1a8c50d832d0d690d4e19d800900260e8c0a684830baa17443358569078a1b5c1f083ed29b206e40f890b5216642948579327009a0d4c85846d783721c9224fca350ca228521d1c5d50026156c23585d1001215941b2833b0cd606e41d184ab142a003c2ad8565078206e4245448383723dda1d1c5650ba20e8c0dd86a30c310a4e14981b90676175400980090ba2003c2b185590abe159c1b283c1135e11ac4d3814d09561b5c866429383720cec2ea8013001e127c14985650ab60f044d7846b09051c961f684aa85270cec0048013093e05344d385d50ba219ac0dc8293242212ac2b0c527217912ae86290c1219e11ec810429386760a4a24fc33b0aaa1584149448b8baa120e36290cc87470cec009800929790a4e24f88de84330cec2ea85d1095506e619d853f0baa004c00485d1001e08642b085650ab6159c335836508d60f0430886190512057404681b9015a0a4c4d389af074644ac24184770a42415a241c52122950e8e10c8565067614fc2b0855b0ace17542e8866b0c321844144815d011a06e4056829313422204219800906ca07c4009846b134e40b44db85bb0c9626d49c78933042e086c10e80ff0e8e1fa41e9847508f64162149c00f07821754009846b0ba200241b28293052a40ec81a90390a4211d450a4293801e0f042ea801308d6448c8958521146a28544fb88970d9610cc42b87ed07a611dc81f421986760e8c241872509060a4c1d1821903e21f3414287ef0916093a3fbc4fd05ce192c41d47ef8676269c2ea85d10cd626dc2dd85b1011a0db43fb938f0fdd1f3619d83a3134e17542e88483052619ac4db82190b76256c3e6938f048a1fbe45b89b5024e192c36747cd86760e8c10c800900260534625899d0b760bdc0d18073110210dc02889a70baa174424182930cd626dc29f895b271e091412189b501fe192c96e87468747120c149833b0baa17443e686110aba155c33587ef0d8a0e8a3fbc2f70012003c05f80b9050a01cc90247ef8676175400980090ba218442ae8557029a1b1482147cd843207c414687cd05ee08ca3e6c219051a07c411984830f9a0a4c46881250012004c19d8145043217542e8832d05f228fc332903f0a06049416f853f0ba207c43278a1d0aba1864351808d24b6014411a47cd84320a3424182930676175400980090ba207c4119832d05f20bdc33281450f9a40fc32686511436157430c87ef0fed1f36092812d118a15543e647ef811a1a8a246d03d052a44c2241c21909061fbc404855d0676237c47c848d051a175400980090ba207c40078233046a0c9417c82f70c3223dc33281450d46193405c810104ca52a446e825321c5202647c828d0676237c2dd85d50ba207c433588eb271e1b4c47b885505c213ec3b18233046a0bdc02888a3100304a40c447ef8906002400785630c0a02fc46d86db0f1309147c8448d851a07c424544838676237c2ea85d1090623e4308855d0aae19ac47586510d8a44e2245c32d0465120e10c86db0ba200242af856306ca23ac19d8013029a1564478800f0782175423588df042a07c437186df0c2a40b41208285049e43ec05c802d0f56464c07888e30f0e01dc39885c1007e019210cc33b0baa004c00485d103e2003c10c85590abe158c23583c1029a0d9414988df11d6236447288f10db607cc16e88db21da085c10e860511ea1c0c241882b0e521b7c70e4483886218c2149c29306760024009855f029a1b6c36f904307470a5489c42938676156424f42198906155414983a3042e08642aa848a8803109c1d784008917175436287890a7e1bfc368885b1d3e4afa241c2930676004c004814d0916120c4a2821d2079120e245848306760024009814d0baa123481a8475207611ac2939042891b00242e883ed06c9122e241833b0baa17443358295136e122c46f448385260cec241848d1266236409689448f4b1bfc9ab448d843a0cec2ea85d10cd644c2241c33b0012004c0a685d50ba219ac81f429386760a4c499895511b212344a2812d0ca2120a246c2930aaa0e8e4a681a911b10a4e19d83a305260a544db88df091a1c962aa849f835226ba246c6490676122e4d3864b024e26d48d488b685270e8c091833b0a7e175400485d103e2003c73990e31cde19ac332848b273e15742aa90df21ba18643088521051223c451a89af03620a4c09286cb1efa232c427885b0172368c9be872502a2040495f82b304d6271cab1898e87470cec0f883a30906438c24f902a8907175400980090ba207c4335814d20650e8e19d8013001207c4815814d03e240ac2de85b10a7e003c9cf855521ba07d424690d921be470c29083cb11e228d494181b486770cec404945d0746120c12290bc8f131e2447c4483901216ec2d8836d1f210e8e40485570746120c3c9c8db035225ca1d1c7ef090615943c9433b8fde120c2e8833b0aca186219dc33b054a17441d183ed24b90e8e40081e30f4a0cec15280090026051c17982a3065e0c8c09187ef090614fc00788090aae28d44b986ff105a023405b81b50ef220a42de85bb0b62)) (q (ReplayFast.packedGroup 6 0x27c3558649025600242e882f505f60cb419a844b03d6046408b83a9075602340618367233e0d241b285810b1a196c9108131053a061c46581ab114d0a764d781ab1211061e0c387f5053a1b2c42b88590fda1ddc93b88e511d2109c1e9429d8b42153c20189ee830f21448d786cb24ee153c47241319252069447c409f8d4e1aac324812b002600240f882f905ea0bbc17d82d300a201ec040844b03d615ac04f865b053a04c41d0834906b6123c250887102ee10442d187bd145223444aa815909ee0a6c0c382030ebe26543bd918101b2030c0e889288f7b002403d832d066a1f143de88c11186153c21388290d960f4c3f68856905304ac046824f029e22bc04a88a28f8b04ac1968335140e27d42a784270d96215c3f683d3011a093c0a7896f012a23ba3dec05103e20b4c196815909ee0a6c0c3876110a21b2c2a785450aa624fc4fb88e50406504c4c281012301168e45d89bf139a27144e081e50a9e109c37f84f727a91046095800f065a160c2c8858f0782488420e841111c2271c0d3890c88231ef4208441d81ba4602208c8dd131e069c482413182560024040807b089607ac0288013066a122c40e85a3094a048c0a281af082224c44bf88b3132a1bfc39f919f0b22107461289050f8a09c40984411835e122c2ea800f082216242c0858d0b161afc1e180ef022a4adc414884f0406240a427c1f121da08f44b94411835e122c2ea919f0b0616442c7841d184a104435f87bd105324dc427959d138d1ef62ea86bf120601660f8820321da28dc465805914410a760958009010201ec22581eb00a20b4c4cc88b7126626dc14e83a10b4625f439f919f1356163c02c89b88e7f162441445a38ba20cb419a918102020ce412792130c310a7637f88b703ca26642b58051002607c41ad8399091e2684438854f02ee26ac0ac84f7030e1d8c14d87c10406109c218897d134a187c4d9429ba0e241dc2599072813f1aac09582fb00120be4040807b089607ac02886a70c92004c2e881f105ea0bbc169849f0296220c1b285a30202460439f809f05360a744cc897d1266080c98d90ee853b002403d80510f7a22ec14e89368f7b1ef443c887d825240d243cc8ab040622ca3dec1f121b1027e04686490a9a1ef409681b510661dcc45d91dd013d1ef641988b68537002403d8649053625f446f80ad047a256a14dc00900f601443de88ab09fa04a40c4876123d60a6a3dec1f1053a22ec45188b3040602b445781f3203211dc854429d83ca13f409481890ec21d9c8f581f1053a07cc3e2826b0f7a213e4af80ad11c11f164ac80ad11b91ef6101916a8e7f02340098009029601ec02881f11386269c4a288c513e226240f2826b04061cfc47580ad12d607cc72687bc8e7f04942a881b51c3246bc3e245a385f6002417c808100f6112c35585d105de0bd4353888306ca0e84009814b025607ac24f85d50cd6014432482d3065a0cd4956824f029e4fdc20e884f233e03642c0858b09ba1b1c2d188190e7e269c4b589452b3a285240cc8db11be2364ace88f08e7f2d6c0048081070601ec07880510026003c1a9890310fa21e439f895f103222bc0aa900c920723f445ac1ab129921e61a981f32035168e00485d106ca21e487d89c712e626bc4fb8a1511e209c40f9809506a6168a441c0130012052c095808100f6112c0f5849f00a21924169832d066a220c956824f27a622d41a4839910f221c40bb89031426270c4d3896b118a23ac0ac812503e64012481c01302ee240c0e788e111b6237c47781f306a605648024903916e22bc464835303e6409c96c9020916b04ac1d0833907e9220e2ea85d10cd6002403d80510c920b4c04680b1015e04048c0860311062514455883311b1220e45a887d11ba238446d88df11ea228c13781f306a6220a43ec54d106621f245ac9891386269c4b58a19118a23ac137812503e6220e38181e5052d21f645b88af06a607cc8ef4879928a22ac0e788d890e316340b984e890bb0cb42b1885d0886144c0f582ef2aea1b9437786990c061624311485d8cb255d432086e4909f0d0c8cf858d109e5074077484f8cb21a0caba4845992a1524645483b83e2500a41ac5790afe28aa34fc64f05c21a7a404c8090bd6106c88d48318bca44ca2b0c561213120b62f5911a901320242c0858b0baa1b1c89d48298b1618a2404c5eb233e446a296c5d5002614b2243c5d50026121c234435982560dfc26583588fdf004c0f881750ad205ec31487cd85da0c3c1644747898e0762392c6b90c2114b6286850708d1081629685d10452081431a86110d72188a38cc5d5291a1afa36dc12b06fe0df42c486d7881607aa2b4c01303e205d49ad817a8ac307c42f59076893f175400984690b0211aa245c5d50026133c8cf858308d9120e0f8907707db179485143e3848a009438c43a388a63ab48fb4353825a04a4451433b8baa174415282f32a990a4e0f88234843307c480c901d1e26408c1c5821f127506e64a889530bea24ea06ac0d503b504ae095855f0aaa06e42ea86c5217904ae0dc833b0baa004c00485d1001e04ac2b185590ace0d941e0846b029a08642558a150db64332095c1b90baa0cec2e8866b217206e41f683a3052604ac24f83530ad20f8c245412b8676002400983a3029a120c0dc83ed0baa1744335835325b6) (q (ReplayFast.packedGroup 6 0xcb419a8053000222ac43588291182073c457824f07e20fac1d5891b11d3017c45e41cf85f60004029882911820be445582f5116e027c35585d50ba207cc0e7866b23a60df44ca88bc839f0be417d800111560bd445b81f300a621ac41488c105de027c35386ab00260024196865b02962314483891b03e604ac02f88bd088607ac0e7849f11d125ce80c821f2045241e095814f11460d4c0478f6890530bec43582f911560bd445b809f0c9204ac0098009001e0b4c1968335078a241c32d814b118a20a44b988af017607cc0a783531ed125ce0f88605119a246c8d582252a11241e435827703ce0b4c46886ff0a9e4d5a44fc3c50ba24b2a000c053013e1aac32482f905ea0bec169832d066a241c44f894310ee10b4000824f125a09cc4fa893f012627fc32d897293ff24cc09580130012052c4a2814f09fa04a42a488d91ba621324fac12b088607ac1d583a906b6467c4a283290b1a162c27e894d11fa255c2a0923680030be444f894300a621dc21682ef120e027c35386ab0baa004c00485d105f627d4000893e93eb023417c887703ca027c35586490012003c16983c5017625cc32d8605128a254427e85490e0609ec3e14973878a17443088a0b12a9227e4f2890700a6027c35386ab0c9200242e8800f05ea0bbc17d82d3065a0cd402d888d12e602344fa888b0176109c4ff865b113e1844505c54f08921b2c1d58857069247924ffc1e50baa1744335888f0c0a13f42a4889b0e0609e43e149f58baa004c00485d10003110c1d583a906b60004474919e92e722040f8824f12e621ea4f2c09f03e23d242f28f36920f014c04f86a705f2279449d8131120e3d2410e8f2e93cb2794030805d10ed27961be8f4d0bce3d0a483c37d03e23cfc2f38f3a91e301744f2484f9e820e147a147ab843a3ce41c28f3a8943087478a448b9e66543c7984411923604c602d8061110d014e04f86ab0026002417c82f505f60cd4029814b028a128432d90a106fa04c4208844d088e17443084411a1420464056898e826322ac1be81871179014e04f86ab05f20bec029848b06fa104409888bd030e22aa367c58b0d7d061e4ca89d3109d04c6355809f00a604ac2ea801305f20bd417782fb065a0cd40c3824f015a39fc04680b113ea04c432d849f1c610a7627e850113b104c6245841106fa192409585d5002617443358611089a07ac09883750b0e05dc2f8829d120e2674a7887c4853b0df447187ab0f8904c62ea801308da1634098829d11e2049436748f191e206ac46a49f5825617542e886d50c2211340f582290de61afa4c7c98f126626744f7c0611235213e0f8884e931f263c49d89e993a627967a08f43070a3d224e9d3cb13a30e241c59104932b3cbc8588389216d263e0f8891b00c225844b9c1f32a11246e0f888f99e5e213e79b821d1e91061e355809f00a6122c09582f905ea0cb4910818711c6237c46c88db00c207cc797418783ca1aac04f805309160be417a82ef05a6061c0928127126626944ce895b134e09c428084290cb626dc37f85530f85122e095844b0752122c0f54187882208640c38933133a018478b4411801217449964187830e01648c080d9082207cc0d288fc88230694480418783e2061c0f9895f12c2080c0308f36830f08f44964059926207cc4ac4053813e1a9c355812b0baa004c00782f905ea0bbc17d8335030e111c02981eb0232045c057841111d2467c0bb83a911f2161c2c980d907861b1c40c8059024a213c4c589871302263c48ac36900d1213e4278f171222080c46e9008922324dc03089ba80b32664499899d12fa018402c48f9813e1aac0c38447066a0bec17786a70232045c474919f0752004c0bb82f505f2014c0578411025607ac00785f111f2161437983d91032241c4d794f100d1241e0f88125200e179480848f9825617542e8939907e2180c9f448e9825607ac009858d02e613a49e7837c882304ac0f585d5001e22dc45588af03e6073c2c585810786232c36390cc839f230c8cf88c9075222f41b490b0830f027c35386ab0c9204ac00485d105f20bd417782fb05a60cb40c3836106fa01c420887f5039e22f446088c51192230c1a5888386d244123fac58d09c5073e1be85d100120d840098177039e1f14247c48f13391f160f8888311ba0184a6241cf86fa17440048361025653c424781cf0f56053c05687bd0f8a1fd446ec93702b225223fac06103e641523e2c96906d225ba247c1f1137624ec4ee89d902b20a6c09487c5043110461be85d100120d84095801302e613a4208814f015a123c2f8874f29e21ef449d89d912c204a40f982188f7b1fd41b489430f7a25a23fac94912de1ef603081f31e3d1d3e27485f111061d3a2f8c8dd138a055448e448f802605cc1be85d100120d8445d88bd1182231446488c3114e0d2c1b4815b21111046208837d002605cc27485d100120d843fa874f110617c446e87bd091d23760ab81591219220e844909707163c9a3a7c4e903e21d3c49d89dd0536419c10d8f268feb0df427485d100120d840f894f10f56168c0e782190e9e24ec4ee829b0f8b086c78841cf8f7a0da44a189ef039e280a3dec949142627d40e7c0610696073a3d5c8e311de0da447445a382520494475448f8ba200241b088e30f5623ac1a990448823229c0d288a2830f) (ReplayFast.packedGroup 6 0xc0c183851515fa144c6618507197a0c245c28a790b660cb419783230186095404880f5196e06a40d28cbf17e607640a888430aea15dc65c8cc50d7240ba12ac51515fa016c62980510a26330c1738507197a29e427781b50ede1dcc3d48763030a05646599223047232b4100826d04a90686184830706062e140f1895b12ba0cbc19181a115fa2a0c2d984ef0a26141c53c8cc3197a1c041738a8500a2046408b808d036a1dcc3bb87790ec620545f980d901b632b465c873d0aea33042d7842714e52a16173870124b606940468a6d17e6046406c81d900ee32b40a88c5304d61b32541c303060e29f418481eb15032e1453fc1a503522fcc2c38cbe83430cb4197851500ea068408c81a3022e046c01a918694fb0c241838303170a29ee2ac873a94f3143428a8a6494eb0c1c1818309034a2e12539c603196d29c633991b294db06940d48bf3197e161c0ed4a698c063302532ca5f15fa049c65d4a5f825a04945834a5b818a09b407e4a5794ae296c5de85411781296e2a185491795295e2a685510a8e35ca34fc4fb0d3d294e0f0842d018e29362be922c9497176c30c4a4985f6145c8e34a4782d229162c981d8946b157422181ea860b00bc0428e0b060a02e2505c51705f61ac24ffc67d236527d64fa89ff15f2056c57a49ff82aa055c63a49f597da2b540ac8be6886310c431741618aea05824b4c1e50a06207a481c55508ba14da428c36902b21302400c68725ed1ce634393948da710e439c46a785be20022c7c58f0ec117b6094843705be17b22c7c8510da5014e9bf85dd28a607bc3ef400185de175400086a700a616cc2c785890d321ab2474c5130e4f10f40f540538d4e014c09582f905f61c9c0f58441087a240c48d885d826223a4435472780a600240f882f905f6144c04081cf12351a9e029885d123627d442e86a700a6000409585d500120be417a82ef05f60cb419a807b0102144caba81eb0cde15ac37b86290d32460406c84d101860404127872713fe230c5088969122e1bf413892fa93ff0b4c5058a3303ca05544ff4a3391a622bc45386fd236a09c40f091ec9417030c09581eb132a15ac1698a0b115e07cc8324a0b83ca282c4ffc92b12021bf44ff4a0b825607443be87810ec6219c0c091b5024604a42538a1e8e4f22dc4d289b9121246d40aa872693eb21743538053000204ac00481f105f20bbc17d88bb03ca27d45058f3693eb0bec17788bb03ca1a9c02980010256002417c89f5141701ec04085132aea07ac33789c105a60cb419a86f70c52273c8c086fd0202093c4af89ffa36a09c48f649f590ba17947a449e584f209c44bb4995802605cc2c6817690f321e445d46a790ba0bec17c86a71207002403d844b010121762cd80528d4f246c029c00100a61a9c35647c58b16188a353c6a705f2002417782fb0a12144c04087c480a71a9c17a82f912660bec455800100120bbc169832d066a1aa442e8053088210f421f843b084a01ec43b893b12a210442e0850104f6093c091808d24d9217635482f90256002417d899513ca020422581eb10ba16142c9890290bb1aa4095899505f6002417c89e50102112c0f5894305ea24cc45582ef126e00042ea8013001e1a6426d84df0b1a16041d088fd078625340aa907d075e24fc42e835b0d7e052c4a28129202d27964ca86a90d4e0bd417c8933000204ac00980090ba20bbc17d83350b821f140a581450d0e27940f5811909b6134405783a906c2128a4f2c44d0c45265617c86a90d4e04ac00485d105de0bec03d8f490f8a1a1c31188dd0b1a07ac222844906c20df448ac84f1275237643b800900f6250c45589370026003c0b988fd01d205540638f028f8b22ac009817711ba3c8a353c2f905f622ac0f282ef126e0b4c3e289950d4e19bc48a844b089221dc4a8827b0e06188c34388dd28d524564558995001217441be893b00ba21dc223836113a51a9e35380010d59216e83d84b320fd1f1635380010d5a0bec17782f90d4e014c09581eb0ad601444558937066a19bc3e284db0d0e16341d4895711fa24ec0aa805d10ee045c06191fa8f8b250c09581eb0baa004c007919f0d3225241d486ef0b0a24ec1e1894d08da2452029c12b03d617540f6906b00a51a9e02882f905f622ac00980090ba20bbc28485130a1e05dc46e893b06fe481c3e2838707124232029c8ab126e04ac00981eb03da16442c489f512ad0006095801305f20bbc17d86ab0d4e0004029885b126e22ac4f2899503d616442c489f582e617c44a4867d21092656220843d120f21dc478c05d127510462e88614813f07c42cd8f491e3e087479040538002027c35582f905f6014c208812b03d607b4469841b075227bc4f548298bf23d22208c09f05f60be4355800100a6110421e8411000210ec22082fb10522302029c12b00121744455895703da110421e840b087621dc49d836111e1000604f86a70d56192409585d50ba20be417a82fb05a60c94000856b0b2a165c0f5805310b6250c2bd85750ade255c4a4894d0df61ae4335895508ba4a7436584e302a221549808763094a048c0c2485b813e167648d859b83e2073a110c9d5089622320e7d5090436089487040538b3a166c2ca856b03e222ac461857b0ade234c46586fb0d72234448d86cb2a12216c11092be8003027c35582f905f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32f49068575081232e20d0ccbb0b86165c27c84fb09fa13c465a8cc315fa32f4221844b0e7232dc54a8cc503424a7c0d281230d1a2fca0d0c76f23d207348d940a581ea0c1c18180a51982112465a823709fe14040d08cc2846f0c241838303170a03d40528cc1088a32dc2a8843f1972113454a8449196a16d421281e3079e048c94f87750ef21c8c11b85af26f615ec2b78cbd198a32fc35c8902846f0c241838303170a03d40528cc1088a32dc2268a950122112465a84250e020c7c66180ff0cb608dc02f8c52879f0c241838303170a03d40528cc1088a32dc2a8844d152a024421f8cb9017a112465a85c3084a16f40f1832d064609b41bd87f1086a1f741a4838f23760f3c1b48cbf07f232f42d7845d1b5200cc038443586460c0c1838309170a03d421280a51982113454a8445196e02442a8832d0b86112465a826d06f610fc65c85bd03c65324252865b19861c042d7937b0ade32f422e8cbe86f7492c07c8317818629b2136c05100ba068c57e40a5860e0c0c1848b85014a1cea0b8c16b03b10296381846f01ea170c2de8309060e0c0c5c286c90a3609b466183170db21ae466280a5196e15441bd8cbd08ba129c09181710af632e4220843d152a02f465a80910bea3e8c7d0865724a611520b8c307060603d41848b8514ea2fcc21a91b30cde19d494e8171196510d62a8842503c6218443391af103e4a7c27f8a95089632d2052c425088e110c21d8a95196a32e413d85f50af6029218bc307060609b466180f50b6a10942de8323062e111c221843b152a32d465c827b09fe17d41eb86310a66209c228845d101a32f41b48575097619bc33986fb19890dee27a870301ea1094184830706062e140f18742862f0c241838303170a03d419185b514da21b49b1426d81ea170c1968254830710ec65c40f586060c1c1848b85065a03d42a68cbb0306330c287825483070c1c1818183198a0c245c280f50a8e32fc2a68cbb06ea154465b85950a7e29d45f9858703d614342888afd14d20b9c65a8cbd0ce62f14395883c83070c1c1818309170a03d42a38cbf0aa232dc2a68cbb077a14342878511196a330c57e8a6905ce0c8c183830306122e142a38cbf0b0a1ae437d866f0b4217d45398bc481eb0c241838303170a09b442883070606060c66280f5196a0dec660843504da0c245c2832d065e0c8c2778563062e142428b8cbd15fa299439b86b90df61a24659815905b206145368765279a20ac119917f18a50c5e183830309de060c66280f5196a0dec660843504da1ea41848b8503c60c8c66185f50e16207c423882f0e7a1bec3378631062e1a8239ec309060e0c0c39e470b860e0c0c07a8cb506f6330466185f50ac6060c6628309170a1c2c65e850b14ca052482f873d8d721cf2385c307060632d466185f506122e140f18323095e15d42bc851919722fcc3108cad04de48ac5238cb28ac70c1c1818183198a03d465a837b198210d4136832301be143c2b18511197a330c35c8afd0bea1bec3378ebf0e1609bc2ba8cad0c4232e20c1c30706060dec660826d01ea32d453e81eb0306143c66185f50e95060e1368a7d03d613bc183830301ea32d41bd8cc1086a1ea41848b85065e0c8c0c18cc30bea1b744418577197a142c532814920bd29ce757862c9107078c40f882f0c59060e27781e30a12145c65e8afd14ca15dc3e0884d0ec602340d28bf303b205440c1805100ba046454a485194f607aa3a5c307060603d465a837b198210d4136855f01be07ac65e85110aee19cc3858afc8e8715dc33981c28e7b1cec5c2468f80a21d0a2b1c307060603d465a837b198210d41368309170a0cbc19180df197a144439b8afc86f709b4183830301ea158c662861b0d1e0dea346c16b25290dee1838303197632e465a895b12ba0c8c36e86030bfa1bec65b835d0bb20d2c3468cbd06f6220a347c307060603d465a8563198a09b430d8cb908521cf466184ff0f520c245c281e312b62574191855f01be07ac65e851115fa15d436e85fd0f821bec2ec880f0cde1a3c4288cb28ac70c1c1818a7304da158c0f5874b060e0c0c39e8cc301ea32d41848b85078a29fc2bf857717e632f406f850b197629940a4834b270632cc33a904d0bfa0d7253fc307060603d465a842f0e7a330c27f87a906122e140f1872d23d246cc3398675197a32cc0d2938317e5158e183830301ea32d439e8cc309fe1ea41848b8503c6158c2ac8cb7197e10bc53cc57125dd1d2e183830301ea32d439e8cc309fe09b41848b8503c619bc3a581eb0ac6157c2ac8a788e9716ec3378307060603d465a873d198613fc13687a906122e140f1895b12ba0c8c36e86030bfa176465b8643085e070c2bf857b0ae215dc5f98cb9197e32f429984cd0832077239ec7a9060e0c0c07a8cb506122e140f1895b12ba0cb42fe873d0dc2180c66286b523521abc65b84ef0a1e142457e8a650bb21a142178cbd196615dc16c81590e9529e665b8cbb197e10bc91247a986060c1c4ad895d0e061bf43808cc1198a330c39ec5fd065a1b842ec86810d5d09b6183830306122a0212ac65b0d6903d6184830706062e1453e80f514fe07aa0d0cafd0cb646a207ac303060e068454a8309170a0c8c27785130a2a29e46618afd05ce29b406180f524b606240488765196e1c8c3698a6881eb) (ReplayFast.packedGroup 6 0x79453c465383e6194a57ec1e508f9194e85790b9216a11d422b92530ca51f0637e87c11a7e341c6ae8b3118f60794094827103e60a5a3e0c6fd0aee1f046318b1704e207949a147c18f8231bc63c8b0f18f91f0613881f315fa1f0469e8ae9165d2bf66a08b3315d307948f747c18aee114c72f847c83bf2c4c0ef8a5715d22bf453281e30f8206a467347c18dfa15dc588842f15fe1f045838c590ec62d3e0308188962733b46748cdd19aa3394229834b2211077e0ef8afd998e333c6688b0f19a5077e37e81df1612338462d8cd919ce32f40f280610a9210bc2b892610d4d077e37e8577162210bc0ef812315fa2bfe21786fd069615245828aff199a07948fb4b058aee1bf433e8eb30385077e0ef808d16092c4666b8cdb19922c3e229867d22592c162bb86fd085e2bb457ecccb160e338c33e81e50a86070a576c42f1c3a20442a4954095d32e1c5c58b8902922e4c52b8b8f171a10bc70e86fd0aee19f40e1465d85ea19741514ae78b6a170c2724ae389a246e4570c44503d520e614a92ed043a53ac41c4adf87aa07aa3cbc3850f2d2b7631e85db27f105be1a39273289217640b791bc95b71b8433194150ccd2b6631e93fa95af0eec1ba919e880b1014980416f8ba2173c2e68ec702de4ee256ac4cf091207aa568c6350451119e21e844b01d10dde1c3802100820ddc1da84af0a360d5c2378466959f062c0b946d788361b5a428c2d110a20df2566c005067d2b1e2b281ea81bb110406e47598eb2057a55fd1b90c520a0cab14ab989c23a62556c6f905824f0a54cc02d00423cba54ac5e31e9122961a2924480571914452401d80563d4400e9046805700ac0108f1a950b170c8f940e58b0e2a0429b853b011203942ab83be950709f473f824e9503161c9af4a7f800e29f626a846d14f711a48cf944f0b0615549ff81ea94eb44ac23b910c94e740b410d84aa94e30b640ac818488ff1b2c91f847e86a3021c1a84a6d8b0610ec0f54a698a261ac2523c58908c52916287928093ff0c8c1978264920700ac9d748518b12214206ec0dd296923ce17482c906460a8a441c80f10c5214601c8361240e10ec0fa48478a521af40f584490c451fc69bc8e7a857f4fc415f831102e51f76018818b0f511dc6904814b028e505c3b847a9810201ec22583a08ef3534c0a5477186020a8a3a5c627079e188a088c08100f6548c08883a08e870cbc19a82a28e7b0e1c10d92508e771384162817723521a5a39bc38b044a49420fec21d03f902ce2e684d901664e42396d365028d1cae89f8fe2832f17340cb846c8e172f6425246d3a33e513c0f6468d8a6211aa2d0c5a70b4233ba32bc7710369195618a8a448afb1714910855b0d85158e2bb8a708a7315dc4ff44ed851a0bac0f444bb8dda18920b0c42902c111f637e9342857317dc15c875288ab45fc02f85f92a3910d62bf80cb23f5102617b823087ff0bc415143f987320df21e7c3130df50e4e30894470c290dee1b28cf506b90c7e32a833e8637104c1e183bb0caa0f841eb85ff062f467c1be92df0a0e07aa137c347068a4334136c923034a23ca11bc091024a3be20e6c63325161b4a0d0c0150b2216240ba419fa6ce0c6c18f818389da062207ac57b0852207a078c1e30aa649fc93540bd89f20d2c8fa40a5860e0c0c184832d170a078c07a84250b86029465d854d034202f454a844d089611042238cc1196a32e465b8703069603c40918a65033e068c11b805100e6205c629866d0bf20e4a078c307060603d405e8a95089632d40528cbb088e32dc1a5844d19821c0c2208323065a0c245c281a10a9a16d421285bd03c603c43e0880b035211f40d28a6d197e11445f980d32a9503c6183830301ea02f454a84411972112c65a844d19820c245c2842503c60cb4191857b0aea15bc2be8cc5197a32fc5f986b90e724e046618cb305b617d48d6826f195a036453640bd814a03d4181830706122e1419181cd017a32d42218449196e3304048929f0eea1c8c18b9288817b0c8c1848303060e2e145368323065a0c24181830701ea02940e680bd0b6a10942de8b8503c6030c0788cb90af615d42b78cc5197a32fc35c87392702330c65982db02ca3304222886d0a71059613d85f5235903c621d843f196e33040488ecf253d02f65c281a1197615342da84250b7a078c4ae826d029202f46608703109a1cb404887f3196e06a422181a514da32fc65a8bf3018607640b2816b241a32f41d6818306d20ffa05ec0f1170a32ec2a684250892111465a8cb7017a0d2c048884d25fe3782136cb85034232ec2a685c306f6068c57e826d0e0636bc660805d089232d2136c5c3084a21340488cb7088629b465a80c304da4d9a1bdcb851976153421281e300a20dec6608703102e1c8c18b86d286f703c465d8b850892111465a943f196e02f41a580911ed907360788323065a2e140d08cbb0a9a170c21281e3024629940cf81a300a207346608449087e111465a943f197232dc05e834b046e02446f0837b0b5d0736532832d0b86048c0d18051033e054419181a11976153421281e30e0607340488cb7088610ec65a8cb9046e1cb440b880d0cda06945f9816b197a0da41c78477097908de2ba857d197a05ac5f941cd8e0632ec2a685b5084a16f40f1895d06f616bc0d281a914da2fcc65f816b02ca)) (q (ReplayFast.packedGroup 6 0x6d681d903f08ea40d207ace1d044604b407a85710a9a06d466a8b391a86025432b8a70836b15342bb81c3198e025490081b483871534375886110c646bc3b181b506f6025458040f5825a070c07a8b2b049234ea0e1cb3f1a960b7c538815928d21d7a07ac54d025a1bf42bb80f519922c8c16f884b2366070c0d28aa110c210a461091af1a8a036c0da808d2b0103d637e854d0dd647bc43188670ec603d41bd8b3b1606187c29b8269035233da111c22304722f0c5628ba902520922111cbbb174e088c56142398a9210bc1a5823910fa2b4a11cc6fd0aee070a052ce1d0612029411c84f70b4234545908d031a1602541bd92d3102108e66878ba1163a341c2a48095024e20448db81b483bb05240ee836f1a4107760ee8bab17922f3c564822385aa1bac0ac88630f660ad20eec53f044604940ee85a48447078c5978b4d04462cf20eec12503ba35d41248d4683bb049416f8551012a06d492d877300a21d8c11c932f14e220549e6815103ba308a29fcce11ae22d1c6ae8551012a0b7c092925b207a0e2c81a424786ba0c240a482470b5a33846908c9517922d1c0f9853e8b5b0c242d6856719162df463d812d0ae116b618480a51a1e31a467f8ba1163a16b468342478612052412380a506de387432984f7974a2e7427b8b9a8ca7168468a8c6d1642340c68585ad812a0b5c03088328b43153437e85772366218443191af0ec61684093837b036a025467d45a196322c5c04a8aec86f7049c538436f963634345cf8d291a0a0794111c5510445091e0a4824706de2f3c5bd8ac90dd61bf40f291e9171a09c4ac3436f9c3a159c5bb8b8309ee2dd2111c6fd0aee088a123c14906f60dbc09684ab0a9a159c2d0824705aa0b7c57a45a1991e32142b8c34b2069091e0f186fd0aee46cc4308869235e4afc12381b486df15c46448c9b15ee31e42a880950dfa15dc092836e8ae3078c13881f30a7e2d348f78b248a7f0494814437b83c605241bd8a650a7e16942b3c4ab091a0874108902c8a7f2c345818b07160213de37e85770a92088e21781c282230a5c302860323522ed433786e5172e14fc2dd855f0ace4e3c35a814905a60444111837b09ee2af45848b07161629942d044f783ca13dc6748b8f19c2339c37e8a6509fa15c48d981c32712218c4348427152e1d8c95f81a7104a09ac34744f7829213dc5c68b910ff61686229903a89ef13dc532903b0b421696665824919c916862d084531999168627b8a710ebe47a437581a919d90dee6298c5d18aa316c5b88af118b2297c27882498dd64acc53842238c0618145cb86e50a7e16ec2af856702220b4c19281490b6219bc111824918da2dcc6348c6118ce4cdc57986fd012a15dc27881590b4909261248b7f16fa2dec55d8453025240ea124c095049204b40da876f0ee61dd48f487630fda20441bd8af90dd62bea1bdc4fd030a05444fa81dd257a04e463d8a7118dd09260f18c9718e6325464d8af70ae2056427b86fd024a16840e142238c0618145cb86e50a7e16ec2af856702220b4c0a4827104461bf42d681f306f6078c04a82490f46483a1bdc1f304e20dec2558bab15922ba45e4437b83e616ec1bd92db0152084495e92852b021b2404990cd14d516b633785ad17462e845cf8ac1173215c4278845302b246cc44184be8b5b1bf4169866f03c602542d681b50ca64afc09388691a4615c48d9465383522c7a2d6c6fd05a62e52111c149044634e46948d31174a2c8468184f108a615b404a812702b238b42d2c5a11099088e13881f304462f745e78bd515a6114c09490208447025412487a70eee06d40968125169904460a481111af2323c5e18d1519ba35ec6ba81f30cb104461698149044616b4a4883c1077621b420980050c3e56041bd811105761ab42d286530d76023c3648cf119f63434101902c8d9307cc2e08f7b043e3dd235dcaaf153a07cc25546ad84e209cc5454223829232dc5c58cd719b6315c52f8cd91992078c22991ef2042088c82c45ad829216b432986ad173a2efc5628ae917511ab60f186ad1a1e33ec6868b19013a13c4093876314e11ab60f986ad219a35da356c1e323de35246a38659825a114c8104653991631946388b7703c647ba2d6c14904e2322c6328c8d19122ddc096845320b516965ce8a63177e2ea40f391ee852f0cbc19a8bac83bf17f40ef86af0cb217620efc5fd0d921a6c19682d305f60bd417c82ef0c0618142ec86592aea1ab42dd84ef0a12143c372835d0d6e191435d81df0b4a16b414b8c6d1a16345469c8d291a6209c42178543069615b42298ead0f850a5e32982971a86352c6aa8d5116520e8c6a94653991e329464d8c8519462bec1d1c42f069604a41d1429784e207cc3298e53215e42e414b847b024604942e28bce8ca72ce459f8b4d069642ba2d6c1e5164256ac57d45a58f82194c2d285ad0dd219f474d46e983ca2bd45928b2703e6114c72f45ad8aee16b413886fd2452561a2d6c6fd0dd2219c43492bf04d216b453cca790a86152464b4a79991a150464445ad8dfa207c07a842f190e187c62f45a58aee1bf437488670b4a29e46358c650a8610bc40f45a583ca16942d68b1516322c6c1a58b0494f309c4422c57708f9194e37e884504e2194c6958d0f163a15c42a1842f03ca1f0a422c6fd1916211457c8c9d085e) (ReplayFast.packedGroup 6 0xd1c1a283230dba14cc05e409d802216ec302800b0c0616cc2e9834706820d149e180a50dca14cc1918309017e02f416280f70102027475a819d0f1212aa0cec00b010223b44ed88c713e626a44a3889100c208da05ec1d904de2d6c246834320860a542f19118814b0d1c2dd83450b66174caaf409d868e0d044b6895d125e29cc2e0404f809e0166181865c809f0294000812b0baa004c00481f100b206f4359825503d6052c37b804f0b1a1a640b4830d058d013e0008013001206f4359812b03d609540a686f70ad6052c35a8649024643e404e83a1009e269c4dc899d12121bf40f080bd0c06268204ec5d10c064972027c12b03d6000435990f90dee0c2412a849f0ad61ad41d0809d0b12160c20b86030baa1a6432481f1000203dc30286d50c6e0dec1618a49009e0a5c0ce8957128a24ec0ee893e852f28dc4fb8a1513c2077637e80bc813b127c2b586490cde07c407b86050baa003c31486030daa117c1df86990b0202740ce8a3713ee285449089e10dfa078405e419da1f643340f987eb12c102764ab89451276250c53c88fd127e13e4213923880b302940f8800101ee181400485d100b202740ce85090a1e145c28988b7115e22ac1bf9207117a020409c419d800204ac0ce409d800204ac04e819d8d661bdc0f5409d83e2000407b850f0a2602740ee413983e6092204ec17d0012144c04085d10a1e481c284837f00261754234800103e202743579519059a246c030848e813b05f400485130102143c00985d50a1211a435282971235016605281f1000203dc2ea80130012174404e805902fa067409c850f0a261a94234837f240e02040ee82970b82269c4ce84ab0f563d4ca8f8f58852f00242e8920703e2018453989d883bb00242e892071266251449d81290ae2180c49f41398baa02740ce869902fa07c4000812b00261ad412a81eb02720a0c15a8bd68273004c2ea8469025607ac34c81e502fa07c407b8605001217441bd86030daa43e41858365027218a43d4829d0b06108420b93310b8a20641138131125a24cc4a28877129224fc49d827303b904c60f8813103bd06760be809d03e2000407b8605025600242e8800f0a121a2c35a825503d6162426d858d0b02127c1e68ad90c060d9409c87a90c6e0dec31482632662171440c819d0262077c113c125024e269a0cec17d120e237202cc0a5013a04ac0ce85172352368c0f584df00b10676052809d03e2000407b8605001222dc45788ab03e60674141828f00f6089c34580590d6a1704289885c844f002403d88ab000204ac2ea81f127861a6443c86a51e5a07ac42e84db0751067605288b703e2000407b88ab05ba02743378605025617540ce822727861a6435281eb0b12163451988c2844f234c337868b052e15dc464419d814a181445788b703e2000407b88ab03e602740098009044e1a2c161819d00b205d413286b501b2144c03d885d1e5d089e000812b0baa26549e186a503d50676302834c81ef0a3411940598baa027434c866f0c0a000409586a50cb607ac2b5829702a20b0c1bd828f0506016444089ab134e26e445b897d09e24b844849409086a1df44d2880f0b0612fc22989ae80b30dec141828d051e099c0a8812b03d615ac302800f00b225ec4ab89971142234c0f982dd03ce4b84073892b281203143bd8df50f71016637e837b051a0a3c1338151025607ac2b5860501ee01644c58931131221fc45984f105ba079c0d18051064249c43ed8795098217ac11340f78dfa0dec1338151025607ac2b5860506ba4b840d18051009e0674146828f065e099c496836f10ee23f43bf80c50e4603f407b8433011a023c49f93d311b10dee37081e886df0a3c1468877281223f21aec013025607ac15ad3b302e90a5e00081f11b460adc5eb88b711a622bc185830d04661bf445988a7115609a40f0819da3660b748f6409d8c0a00042ea801303e2540c0e193950d661abc8f3819d0b6613bca8c8649059a0a5c30f82b5013a232445b88bb11a622bc459867d04d23a6c8f7409d83e20b3430281e5013a270c4b58a13134e287c4c4826923dd02760f281f1059a0dfc302835d145625bc4e289ab13160b640948269270a02721aec1e503e20b34302835d02b226644e781290dfa15dc05e8603137d0d760f281f1059a0d744af897f1332273c13482df02521bf470f435da01204a44dc867d2146178c84c42b583e20b344f589d9133a26ec45e89dd0252056433e9014852f07c4166812b0baa174400786030daa0efc299829713c2124c4ec89bb13aa22f44ee83af08a6056484d4297801e180c1df837f001217449038297118a232446588c111860ebc1a5836922790a5e1bf86050dc20a5c147828d0106263a14bc1f1059a0dfc004823303d218a404083110e9e17c43de94f0822310a437e857b02210926111848b07160e1c864424784e209ac657423989fa1a9a111cf312186087c85341df9e3a128478940bd885e152405e41dd8126152421785ed10222bec3f486fd0aee1efa0e3c4f90a022bda0e1c65b2719052617c82328223152427c88170fda204207ac497014d029605281df0bfa476a052c1df0cde2ed40e385cd0c76190c34186810d0a46a43018605052e0444191832d06121b8c35a85b309de143c289814906ba091c0ee80a501ea06d409681291595))) (q (q (ReplayFast.packedGroup 6 0x2b6218cc319079910d628983a0879b00741a38345026a51042ab85348633176c36a863d0cc62b7417a85b30de61a64359401d803a019e36a863d0d81007600e81350bb61b543098445078a18f43318add05ea0a44a2085570b0a07ac28b85130a121a94a6e83190bb2186c37a8637240e07c48cf823303d25464040829f00ce25240c389dc80cf0f3425a84b721964514033916c879b0f34259907a879b3cac83690a32122008439b401da882176c31e85d9025607c41e686d50d8212bc31e94dd08d2176c18c81350daa184c22283c50cc62b7417a82910b0a07ac28b85130d4a03dc040920706fe546437a863703d20a7c00e84351ef212e47ad90d122f21cdc8a94435a0d241cc84a908b0e7a3ca2219c5570b06434a213c57508521bfc07843cd826a176c36a8613088a18f4a208557079a07ac1fec5850d810f362ed86d50c7a198c56e864909de145c28483fd0602176450983cd1192049c47743fd95ba18f42ed86d50cc60ff417a82a087fb04d42ed86d50c26111431e83fd09de109c56c86f303d604ac2ec442787fa13bc56e829f024604d42ed86d50c26111431e86630aae07ac2c0842714261762213c44509de155c0f5852f0b02161c53685a70b3e18f432484f909fa109c365885510ae216440587230eee12041a483f5011a48f421995852b122c245728b4314aa031c13980fa886723bc2ec442785ea35a451491db23cd0ff60918427024604d42ed86d50c26111431e86630c9251042ab81eb0a120ff2213c4270de62b62213c5db0daa18f4324858107fb17641e6ca131452152c23f422380c2088c7a9821d1e710f2601794d6874714c41dd437b87ba17743ef850d06c90dbe321846c827b0bcc09e435da0ea0d0c2f1907085df541c98f90a685bf0214080958c858753b49208dba8583062c05e42b581d252b4075409b868e026a14ed47d23b50a661cf93210332045411692f2852f086c1129030847308e4809908f08ee427211cc239201e11ec845426f844a123212fc863101e130211cc47908ea402a11bc15103b107761b480c71fe906f61b4842907f906a61098232833b163c11c40bd800a01f2052c1e703c63874533409d81b24f5a027c1e7103d002e04e825f00161b7c0f5400b809e0d043018347013a0524052910b04be027405e804f00160d0c1a083a1035201fc14786d5046e1acc37b837b068e05240ce860300b206f4185830d0c52160c0ee89911362253c4fc8a17124628e413582dd085e152427c92368353013c0d4819c846f027405e823684bf027405e86b5046f0bbc0de41498cb6157c25140a5813a02f40ce804f00b2181411b80a502921ad2052c2fb0149052604e86df03d61b54370804f00b2067405e8605046e0d1c1a286b30dee052422f86290b0643344fc834b142d052604e81bd017b0be4146938f02921acc1bd825f017a084a11bc23704de07cc4d4834b134509be4b6834b12cd08de4a3834b12810296005834106861ea405241dd868e0d041a1834503b907de1a38015068621c20eed0fb070a01a20dec04f0422002c0ce8343068202741d085d303521ea403f82fb2352540c147837b0df21b7c34c81eb0b12137c314825104c606f42f1834329a906f61a08343068a445c8858fdb216e4484840802d2a6d06a61a0834313d106760278343068202741d0800b033a06a48d4938f0f5224f410881cf11f106a60278343068202741d08059033a196c4ed81a905f20a341bd946f029106a6324834306820e844cf89bd05aa0d1c2e985cf068a24f430186050dbe124c4b181eb03e615ac8578e4f053242d48598e5308e247741e4419d809e0d0c1a0809d074201644cf82ef26d21ad412a86890d16276c4ef84f1017a06740d482890506258c11e89828353013c02c899f017a24f416e868b13be1a244f685770c9219bc177837b0c0a0b0c4b191b31b4607cc43081230e3d06761a18341074224f44f686fd117e04a49c48889051e4cc41bd82630dbe18a421081ea817b0bbc146837b0582052204ec04f002a016400585090a1e145c28981bd013a02f435582370352277c4ed88bf03ca0b7c09481f7033a0774146820d06f6260c302830f12c627b4134884483ef22fc4ef801502ee09bc4de41a9846e02f404e8059009e005400581bd0a26145c28785090b6616ec1a38341068a06a404081dd0422029430186050daa07dc29982971b6a07cc458897112ce0e8c4ba4297802a05dc4a588ad127204a4137c159201102961a08343014a122a0fbc341068625b409c894683bb1aac0ee804e835302f43558059009e005400581bd0a1e16cc2dd834700220d14146837b0c061b540a4853304be084c18685c5035223b40fb81a7142d06a613789f90352239a137c34706820d141a590fb04d908de05e85130a1e16cc2dd804f00b20d1c1a08345133e26a430186d5134614cc1a590fb136107760ce820f05060c2c1bd419d8a120054a8c82cc817b027402c804f002a002c0de85130a2e143c284834706821abc17c82ef0c0602041088177017a267c4d689a91172268c4cd8935069605645398f24817b002c0408341068617044e983470682276c2b3893c814b0d041a189d2813b01640278015001606f428985170a1e14242dd86a50d52027434480a5061202f2052c01502ee02742dd85b3014a02f637686e4814b) (ReplayFast.packedGroup 6 0x19949f242558002289c00585d50ba207c417682f3138a1a5c4d581af0d7228a4332864d2106085e87182b1226d06be48e81ab144104f637682cc809f0f9c1b0400b827a179c10b813d009e002c2ea81f1035e0b34153837f056e0ab4000825527f629a215bc6730cf2273a156ca410cfa272a153c1f1059a41ec147847f139e19cca8189ca835f085c09e800b0baa004c2b481750d821b1c28d81af054e265c33989930daa282a153c1f121b604ac1298fd50c52108420783f7083207ac889818f03260ed481b82cf1e85085e09e800b0baa085c153856913161b0411e807512dd0a9e515812b03e20b344e28675051e289c1bf919f083623a2147c1f120f60ac486d425586fe144c12a425f8246192432d8661027e28a44d588ef05aa1ebca5042178bce04f602788350016004c0f890e5042e05ec84285f104be056c15688c9145646cc4318721051e04f4416428f8012174427785110a2a145c1bf920713ba289c88d910f070a1a8212fc00b009e085c009817b210a271423f85d500261b0436381af223612d48968469034a238409f85c4842f002c0f885d5059a1b1c0098175035e446c0f894ba835f0dfc28a8254827b07c4872812b289e20240f5404f923a24ac00581f1035e0b34486853910d219f402789190dfa175436090850be2229c09e890905aa3a6c87290bb257e099c1218217120223f4302840900e6249413d887284ab04ac32f41af801617542b489050d8208f448080758c0a1892027c5d51db61b1c00985d508de11a448e84f11256002c0f8804f124e19cc2b188630e421d8c34f890900ea05d445382cd0be24c14173909f08f2061203ac30305e61b54151404f9256004c48e800b03e2013c33e890d059a540c0ba404f8026002c027817b210a17c4a8188a6809f24ac48e8577002646cc43384f10dfa002c0f882cd02ea145c3f78583025629b40f58913084a11042a4804f10e5002e03a8edb23fe00042ea86990256175c009800b06160adc0ba8517035e160c0f58407241a004c12a8174835f1754363400b80ea3b6c8ff84bb087e002a066c0090ba20d8450089eb143e019e1a5806680eb175434c8075061618a203acedb23fe00042ea86990cde07c415b815100ea033441a831911f60c248dc860508be25ec11e8996819b47fc76d80590002175434c866f123a24ac46a89090aee0c248d981e923d2033447e84ed2371033613386fd2b0e079c3ad80cd10e60a3c49240758026175434c91ff00020adc0ba81511db601643378009035e097c03a814d04ab145c000825480eb07c4007937d00ea0a9a17ac0010d69097e12f81a51255097e17a83fd04be069448743fd834a247212fc4f3034a245c1b4825f23650bd62ca85990aee15ec17a89dc863346cc433878103a2030c55f42e385c6261209cc1f112a2278c4bb813913650bd65038917142213cc91c42e3913e2562153c0e9157d0a5e20781ea83071c0c3808a3a80cf07c41248067044a086c875406783e2060c7a9401d8c7a1b5456e85db0cc60bd400e82ff00ce0a2414b81e882231764127893f1286251449d8957011a044214bc6d50c7a3d5a0cfc3130d81060e3d5848a82af09e431840f587fa1b12078c42b0c61020e0f081e714dd019e36a85db0c22114c56e801d05fe18f433182f50c920a5c359950302fe55ac2e185b309de019c153848f06320f948fc8157010647842134083a3f2085404180f50306079403082e301e2124c2408575085211c40cf8ab689032f1c2408d8a833f07942ba847117be33e42a681270192067a249cbd31b3e12063a4882481e32acc5e68d951b1e35fc21b86ff01e10b8e0308828830708540418493086e060c5648b4916962d1c5a0870301e315d40784183886e079c0c18b5316a212045a2418380be10dc2fc917f1eba20bc3db85e7072103d68fc80f509262cbc59b8b31166a2cb40f3849682af0a1c08a81e901120c5407740f58b8e07948fc849f02ae0c549f382c901e9055e0c18d5f154a35746ab8d6318521c0c2a981568307153409381831556359c6b68d5b185e1bfc0abc15714a5060e381818315362a8c53b842b01962a9c0f2857502ae48b20c1c27905c6016c67984390305127e5308bb7175e2ecc5dc8bb1092f10e4240c5750901109e25084271512320c63d8c7f18ee154c24b4427884e127c21b86ff294203c442b882b1812327c2ba8c90884f2a445468427152512865bc8b7514ba2dec5be8b810aea10a40f38470893f32646508c931952153424bc5751955124e52a8a4314a2293c2138a58891f176c36a829715ba18f4331817f0c221b141db831995ba007417f863d0bb61b5433182f505423a9c18c429795ba18f42ed86d50cc60bd400e848f05fe07a437886c083bf077c14b8972891f007413e84ba890313c4238447f839212bc2f8815b117511c637f854b27a9114e56e863d0bb61b5433182f5068a0d1c18cc6c50d82161429a85bb29010b2e2bf91fa854f0c4c153401d8c7a1b5409a801d068a0d1c16583190b261b14a2e853486332b642ab91ce859718f42ed86d50cc604d43098445003a0d0c1a38453002a2b7417a847106321b041878689059511c636a863d02f605d428b86c10d124da2229c509079a2b6434392b4879b155c2c081ea863318f42ed86d50cc6007418c8347068613a42848e3d0d0e)) (q (ReplayFast.packedGroup 6 0x225c2b68543051e20bc21888230c5a0c7443f85f52302188411080c304910a3e000889d030610944b4886b05da0bdc1478876859f226c21285d1048209d430a862f0876110c4138627111a221c3f991810186058211bc44d046d0ae621f82818c3a03ac9f342398daa08e20acc159059d09ae2fb91ac8473056c00085b500160c542ea80130ba2199417482f3014d08de220820301b2189a0adc00b02b64f9a101c1f1088208e4313415b8b861acc10181f100160c54164944f084a030c207810b0466087c30e80d902b6271451389491446224c16d82e70bee079c8d6415b830607c411b815b1476227487981f104d6439410e90ba84d707c4135415b851e056c4e08281141d0a3e442889b0cf2114a0adc42502b6110c14789bb13c60a0633c8280851f09dc1b4806c850307c4140415b83e2003c1df815b137e0a3c4fd415b83ce15d427a85b5084a04ac12482b90d7214d422883b50cf227240ad89cc876b13d4a3384bf0a9e203451e883d0ea50ae60f889c7145e0a3e33c82818bee09ae88190d50436073211bc183084a24dc4a9894312a221dc27a86790aea079c11b8443127e056c4aa82490d722532124c4010a864be211bc93b03720da48b6421f881e003c075844d0c4d042e207800f0215080e2da800b062a08da085c25b021603aa0eed0f70bc6440a09ed0bb043a44ca005c13d0b86002c00084090d65056e2a7870324fe1b42064c15b120a0324439415b8196031c43f40a18012113403cc44900fd002e00586ed084e0ed410f828f027a513c2e180a1001607c4166824904060bdc8e3807900e609ac0ad89bb110a0a0421f81dd13810a064dd89cb03e2272411985f504fe440c801825312fd09ae493890f04d624942fa913284d707c407b420383e20b3420d842b00a20a04486892705b613d422f8905040609ac15c9103124a17ec224890e88bf187449284538bee44ca140c05103e2056c4e584f508a625fc18982650c42187414089c1139222142fb80c70399114e028826b05ca1c040f084250e524afc391884914b61d4c442844d139110ae0f882cd0836170c8e39181085607840ad89cb084a18d442989c8885707c448689051236080c85682252205109e09e800b0ba2003c1fe840f0c3a03a422381050725106e49b815b11f91026376800a87fb003c073844101dd0ed609e800b043e0a3ca2786ed0ac1087e0058013043d0c662a3854311c90ac62a5854f13e10a3e005801303e219bc147817b0f9a05d2147c66f027a513c050800b0baa004c0f882cd0632114498b84690562092425c83b5051e24341f6c1a511c10ed609f945b065a4d22158c66f0cfe0ac21c5c5d1087610fc30842b183e20b34007890d05622704310844112fe221407380c51f690ac648681f107163ed406582b0871724342bc800f0186119c0e889bb0efa13cc1b4880f09790c6633781f1027a513c1c580a08563031c4bf8885062608e61408264827b02842ea801303e204f40bd823906320dfc158851702ce1a5c14d85e907090e762ea801302ce07c41c5c5e905350e162ea85170d2e07c4009816706fe20b414dc29b070a43dc25a90fe85630ac40054385896e12e487843198472002c095851504bd0b3e42d8482856304ac12fc6f303d508e6050813d0492004c0bd800b0256175400485d103e2097c00082b10dde07ac3528a450a2611a4903877904de08e411a809f12890ac60008249002605ec00485d103e2479c359837f0a1e481c1378235013e24ec4e98f2284df00240f892fc84bf028409e8249002605ec2ea81f10d2e097c1378235126e254c33c908484df175409e869701420924009817b03e209bc83b85e120e909be2ea813d0d2e0284124801302f60fb409e80a10492004c0bd800b04de0a9c42d812b073a1b4a153c013262e14b4114426f827a09bc0508249002605ec00585d5001217440f8837f010201f4145823305e241ec84084b320fe4c5c23486b9045211bc3328487210620e4804426f81420924009817b20c9097e2ea813d0d2e0284124801302f6002410a809f0102097c832801302f6092410e908084bf004c09e817b0142002c09581f104be1b4c0f5829b0b0a4c5a12fc1f1073a14b414d424988fe17c4453413d8016004c0f8824905da05d409e424980160c3c09585d5002600242e881f1058e0b240ba86ef0d1207ac0c7851502ce14440c9837f0676481c1498669030e254c499894512761704255864f091a29d41c5904a830f17442ea86690012481c0f88187095609244ec41878ba217543348009240e061c4ce825584de1702050c00b0026028410fc17b03e20c3c0ba82ed042f1bb416441af83e206bc10f82251f7506be0f88fbf04363f2a050c00b0dda085c513800b035e1ae405081f1210a17a483740a183e20b344e2891d0baa17440aa88c91416145c6d1825f0cd60284167421784aa002c15382170d7206ba10bc69b03e20b344e285d50ba228a415889ab0cca193410b42b1923a1a6c15842a78d36095448e800b035e1ae41588a290d3617542e882a713550ac615882cf834a23ba158c5d50ba20c041509255054509560058001144e095446482b113560ba417885f112920b3c173c26b04f2262c30e8a22859f1c042cd86cc8563002c0f8813d052209544648001144e002c2ea85d10be206bc35c8a29054f) (q (ReplayFast.packedGroup 6 0x14442e28662825b002c0ca9273047a059c036812b033a07ac09682b70572171411c42b78caa53040ec4239825a002c0ca9273047a059c036812b033a07ac2ea86c10d8a19549f38535057221b41f281c0825b059c0ce800b0256175409686c10d8a4f9c20c8534825b1714152837f00160654939823d00da04ac0ce81eb0012174411c8519240e04b40c98293056d08e60b3806d025606740f5800b0baa004c00485d10a2212a40bb83610caa10cc363416780da04ac0ce81eb032a002c2ea80130012003c2348167090e143c939823d02ee029c32a83230622189411c86c10afa18a43028603017e560c0498f8e870b446494c90b084471de413782a5046a073c4ce89a7126622dc81684ab03be088c10e847708f645da0e7c1f1046a00242e89207039e170219dc5d5001619540ce86c703ae01b409581eb0bae004c9ff8339241904f611c8517052607c41c28a2713ba25242fd813d220504b6036812b033a07ac288851706760654005823d073a17442ea8669144e23bc50989ab025a1026327903e873b0e741c243d183ce079443542e78c3a03aa167c00f050e09f407541598baa1a5c167815905cd089e1568227116d0ae68cf85d5002600242e8817726f2145c2888193031e481c149833b0cd2061c49988d9128a04b40da423d83e254120cec2b9001506560ce832500da002c09582b903d606540ec419d80020cd4192806d001604ac0098009057207ac05382e905d60d4c0ce80810a3208f46d281f502320e96153839f90ba21dc47888aa856f073c153c5c1123624ca11ec00b057206741928013014e0bac004808106fe073c7a4891b1229073e0f889d3039e24ea0cec00b064a0ae40ed806d02561754153819d1db61b1c29a886d086652320cec12b065a002c19280130572029c174800900da07ac286814b24420a9c000835305d613bc0ed82d3066a4af40ce86b929160e7c1d283d100a201ec06c8101049e0fd452b82b7095612344ad823d12f90e7e28680090ba20d94307839e87a30024009814b05a60cb419a812b074a014403d80d90202093c1fa83d114ae0adc255821d069a24cc49688d90252091492d42b7934e231447582ad0f32496a0cec00b064a0cb415c81db257a004c05382eb000204ac174800900da07ac286814b24420a9c1a983350baa1b1429a886d06f60f941d2824f00a201ec06c83d1033a102415b419d915624cc4a2819d12a90f460f8902d07a1102610e84ab07a325ac11e8988856f0024009850d029613bc000840907a20ada204c9b5116e26dc4d387f711bd1006462894500b6223a1cfc009002614340a58001065a0cd42e881f106ca0e7c3b483f102324f4c1e988b71266237c11381de87a707c415681df12a6251443b88d90c9e023c7b743d183e240b4255821d09190ed6004808100bb22ac49d81b910ee01747a443538baa174436a8664863b17947c042e7944e284c4d5864f06a640fa0acc159139626644e1864f0252414c80984b920c10b3e00981770baa1a5c46488cf116e231445d864f0cf245bc8bd84b521050ae62ea85870b261b1a15bc00105a623ac50e8a1b0aa6193441f42ad86a6168c46240959dfa4c8c77d406d8c6a01b2049c093012a2592139c5d11a4901b603685b500161894311840f26bd08e611c82ad144d08e615b8a2b0cea271211bc237147617e44f342378bee17ec4f1406d8dda01b2110c43b0821056e46d895b024a22ba04ac093012a236a049c093011e056a049c86f01262392102c951126e24cc381878280cf00242e883651116221c033888e82c317441e2861082b7222c04ac791012a21ea07ec87b00ba22ba036c00b062a003c11b82b9001605840ad800100da28ec110832d066a03f44bc824f011a14f207ec15b000201b451d822100160c5411b80fd13fa09cc221863313ce0a3c8bf81b881fb024c29e406d80160c5411b85c3002603f41e282cf081e113c0368205262d01b60ad822100da20bc3a680fd059e030c1da821f081e0f140f38001030608e419683350b86109418e83d1011a4a2450782e70aea09221e8c3c50ba20e4a1dac32d066a288c944808d0126093c4b7431d825613d428184fb144623245099289094e02340488093027e093c46d42cfa7ce002a07ec06d0442056c0058315046e0cb419a827301fa25944fd824f011a14f40b0c0c327cd03f6417874d104e1fcc212843b0886189c8c080c301fa0a3c0b08948851f00240f8831c81fb0cb419a827701f603f4046805f049e2582139c82f0e9a08840ad832d084a04ac0f88273059e10ec22186272302030c07d80fd011a023c0288235038a236402f88e282c3250c0b0893a80db08840368c09144501b6110800b062a16d411b815b065a0cd42e184f5051e01b41da824f06da30244fd43b592ee259431984430bea2582036c2731812109400481f113f610ec2218627141e278c8c08369018601b44a8831d85ee01f411a428f8442056c000818304720cb419a828f078a3024173c5d10e4a28ba167c5d1059d0a3e1e281e7084a175400985d10a3615b42a1846d102e1fb414782cf84821852147c5430b8610940958c0912ee093c04683d307a20d241d784a3141e286421e834b13c508860ad80010306002c18a85b5046e0cb419a85c3084a1744449889b113a13d4167887b049e0db4308888b0d72) (ReplayFast.packedGroup 6 0xa94149806c831f0c1c090416b82d6013c06d800b0286141c28580d90c4e09bc75a416b809e002c0a185070b1a00242e885c308c604ac08383150e8e142c28485050baa004c19a832d0232048419582f1029619a40c7816702d5041e02780db020d05ae0ce81b512d5050e02780d900161634095821f03d5013e005858d0256013c28581eb02d6003c9d2840f056903c63f48810809f002c2c6812b0baa013c0e78301028603c4000850900b207ac360831527ce042c0f44143860204ac0a1922081e3073c027830101e20c9400e82a281e303c40e7804f060204ac2ea8239038a1b041188222847303c4005858d001e076c111861b05cd08c6004800f0c0a180c05d4223801201f402ec05d10ba08dc7a442218442113a0e7c04f039e0c24078800b0b1a04ac2ea8013001217442e2958b1f9a037c11183150d8e1b5404a4223801616340e78013009e0c24ac585c51f9a037c28280f103b60db431a840f089d073e02780f1001617542e880fd0a0a073c332800128f61b020e7c00b0b1a04ac28281eb0baa00242e886c5012b141404a40fd801201f409585d5002617440f8814b0cd64884197832d04620e92027c0f10012002c2c685d500261744007804f017202dc07e8145039e08e4335860702ce00240098145044508e6005812b0baa174428281eb07d253247e0866508ba0004a3d86be839f003c004804f016e183c05c40fd801e002402780b70172183c07e408f8baa004c00485d1011d03f6005858d0256175400980090ba21b141f581eb06ea1424047c1470cc60a92027c0f10016163409585d5002600242e8804f039e0a94396850503d6023c362809588ba3bac25183d506c1023e005858d02560024009804f039e0a94396850503d603c403e80fd00b218d402e885d046e02541228f34809f03c4005801300120514047804f02ce0074111c15b03b300049e0404f8012004c0a280f10016163409585d10a0a07ac0e7804f0959073e005858d01fa0904113408f8016163409585d5001e023c28281eb087e11141df8eeb05021b1a047c01d00161634095808f026318d40f5408f801603f404780f102ce0024009814500fa1424098800900fa07c411a80090026051403e83d31265056e004807d03e204f614981df076903f6078800900fa002c2c6801301fa073c1118145064e0a1414481d903b60b3c1ac813d0a0a14243a38187076904f609581eb0876060413982f481fb023c078813d001616344af800900fa03f4149892c81fb089c43d8961086e140416c80fd001604ac009800904ee056c15281230e5a49b40c4850501261d940f5882b088a45fc4bb4227801604ac2e886d5003a04d4309850515c1056e004807d002607c40a2815b03bd088e04780f1001201f42ea801303e2073c1278145065a1b7411886c104460a9c42e89068447002c39c8352811f03c4004807d07a204f40f888bb117a21ac451808f115e073c45b82d50446093c19686dd0462234445586ff24d609dc9aa422384ce0a1413e8289115621e422a88cc839f002c2c6812b001e0bfc12783270e8609f42db828903b60074a20827301d61264536408f90d6228c004807d052622ac42e808e833b3dac122901a811f023c77f4199939617ec4dd405d83e2002403e823500b902560f88094830307c4004807d0ba208d400580130c2209cc30a86dd049e1d0c0a283b503be059c09680de81e30604078800b0b1a04ac28381eb0892003c0fc84430baa174436393e7072603aa0c7c12b002600249b24181801604ac2c6850703d6110c22485d10e4a06020acc45d242d03c6078800b02b205ac007812b03f2163428381eb08860efc22485d5002600242e880b90c22063c2e28fcd1dd61b1a0c7c00b0b1a04ac28381eb088611242e88611011a063c0c1815902d60f4421281f9062a1ae40ed80c30332073c29e8a3b119a283c0ce89fa839f0f4444e886b111a222c0cec5030ade09220ccc8970a7a28ba0cacb670c4d063e000800b0a0e51ec0c0c00b0b1a04ac28381eb089207e431140f1801604ac2c6850703d6110c22485d101e2016430840f1801605640b581510b1a04ac28381eb0886112421281f900121744007861104e6185418182a50e8647649548123049e0c94169832b011a02e40ed81430186063c07881810eca1c8c07c889d10ee226c2fb8f4881e303c4200418f919e22ac466886b0bee3ba2078c4fd030a1d9441580f110ee30244a840f180b6227444d888d04f217dc0784167855a089c46f41598016163409581f9001e0ad49d2800a827b4e0c005412d8012174402794c8814f17442ea850509921314334806d830e073c499400b8256004c00485d103e2002c0368195033a07ac0b380a70a2e144c287812d06fe481c18682c90d4a088a053c06d025606740f58195001649cc11e80a702b204b40c781990caa04f2096c167033a002c09585d5002603540bb812c82b3059c036812b033a07ac00585d5002614549bc80d5025b195415b84192abd029e005819524e608f40b3806d025606740f5801304720a9409685150a1a4de4053865506760c8c2be81588473002c0ca9273047a059c036812b033a07ac2ea80130ba208e415c86d9054219a428880d502ee106432a955e8573175400985d10cc6199428882a10646029a11cc5d50026174415b81770572))))) (q (q (q (ReplayFast.packedGroup 6 0x142c0048013028e0a940b38509025607c419580a701fd02b6283844b03d501b600585d50b0253e2030c00f01de002405f958101b2024c7af405f8a12142c34a81732b1d0166005812b00be01640fc8507089607ac2c580f5020d0166036805f015a02c4005812b002600242e8836100c2043c02c80fb04de02041788103028a0d4ca524103802603ec0048061010209bc175805f05e201b405680b10ba20d8408780590baa07c40a381671f6203fe82085e9205503ee036805f00c2043c080800b0256142c0f58589020e03ec302862680b3002c095801300120004284939504de07ac26f84d1020e4a540a48059029903c60f5808f8b121f12030c1f1046a01b402f806101ba03ec0828009016217441b080ad001604ac009808f11b224ec49f80f12732162c0f585050a12142c0a38945017222ac093834b209103c6036805f015a018404788d903c6037407d810501620a1c00585d70baa1744302861d049a1afc1ba8110811f017c06e80fb04c601b408280ad001604ac2ea8013001207c407886050c3a041c12586bf03d600041ba850b028e023c0b381de81e301b402f8105015a02c4005812b002600240f893990b1607ac282850b028e077c0b382730549018602f806100da017c05680b1009e002c0958013001207c400783fd01de16240f585050a12142c0a3829301e2077c0b3808f054a181413940f18012004c0a385d106c223644a288ab127624fc093834b20923c641c4841f2089018614383a7022e1104313405f809e003c030825101ce002c02f85070012142c03e850905260e7c07f8103017203c431480d90dda1784787410384a63c3207fc00b00be142c283800900fa0a4c1cf8509009e003c030825101ce07c479e8f0501b202e4078c5d50c0a186c36040b9846e06e2030c00b00be141c004850b00fa1424027800f0526018407f80b901e208dc30f80e901f503fe005805f0a0e0024285807d052603261cf8f4880c3002c02f85070a120024285807d0526013c00783f701d203ec49880c901e2018207dc5d503e22d9c0cf86f501eb181431140f19302264c2fd89308173250c498861f0371017e0788605009e002c09581f1001e017c1428233064a0a3c0fc80f480bf03ec07883070c0a01b4027800b02561754009800903e2003c02f80cd16ce189c31284bb03f21ae40f6807f0db610ec95a80b908d648840e1813f046e0e7c8798f5c819b03a4210829680bf03ec078860500da0234027800b0256175400483250dea189431186d50c1e0c2c0fc85890d6a1b1c34a807f0db608dc0f584e3084a117403380cd04ee040c4328723105603fc0ab805f13c5040ea3f86e7124e19d448640fb81e21814036808d009e07c4041887712a209ec07d827d0daa183c49f84310a7a20ac06191812ac6476410240fb92a210e413d804f11fa24c406280fb0e8a47a408186b91169040ea3f895681e304ac08381eb0c6a041c078806c81eb03a40ca40f18ba20db4308406d809e04ac2ea81f1001e01b4303860f020e03c407a81eb071603a4313819f16cd03d6078806d0c1e040c30380090016142c03e850900b903c6143812101ea057417f80f08207002c2838102827b118c1fa4113846e0182083c00b0baa160436740f580da183c09585d5088e03d40f54103801604ac2ea844306521b3c0f540f180da181c0058013001207c42e185050a12142c283814d02ce03c424d813c81e30024137807d065a0482036c04f0baa003c036860505121a8c0ae8323065a0bfc360861d01e2560430d80ee81e3175436086c501ea003c078861b077d03c6027800f01ce004c005812b001207c429a8eeb003a053407882c90c6a07ac0d4850b0a0e548c1d240f1802600240a6812b098a13640f59295089201f40b38293073e3c5a036c00b0ba20e4c03685890c4d03660648917111a03144c3406d8ba21844183824f066a063c139800b0256004c004806d03d6037c284850b0a0e06043bc814e80db09cc2e88611060e093c3a1828504ce013c1c9800f031e039c0958425038a01b404e80d90206079c078892512121c0c16e8c48820721cc0d2886e81e306943fc40d9835e3c1a04ec8fd00eb069446c406d801604ac004807f03f2189a030c1af1e19013e005806d00c2013c04e959480db0184036804f0016163409585d50012003c22081eb01b24e9404e81db27ce0de426383230d8248842198075017d03660f5850b01b1036e0da847908f6442206cc11502260a2c195406d80c217549f386c680c3013c06d80d900da0184301862680c3013c06d800f020e01b435c83c30016050c285850702d63b642c680090ba2170c231850503e208d4030893b1286251449f894d06960ebc88340618016050c285850702d63b6402780db01b2041c081806d0d7201842c683150e8e0df42848505030e51041524061811a0c54283850b0a1214142778013001207c40918147036e02bc05681e90caa08d41698151039e0d340c280610ec2279c50d80f113f9018638081e5030a1d9c03082470641018603085fb1e91073e4a9893b128622ac49f894d14f210bc2b7884280db05ac005858d0286041c18a87470a16141402780db025617540098009001e01b40a380af2a961b12036c00b028614142ea85090ba2198c285850702d63b642c68107062a1d1c02780db06fa) (ReplayFast.packedGroup 6 0x7ac92b8639046a0cbc13f828b0c4e07e421d840b04de02ec275818b029d019e00580130012019c04f850b00da14140a3406d8016019c04f85070a1614242ea86c70d8201b40008059025600242e8809500ea029c04e80b1012614d2058c04f00161754009800f069e0edc02f40a783e202861758232813f01b4095811103d5024e00485d10256003c2e185090986024c04e813d0c064e6405b409d8012003c05f809d0012003c05f82a5033a25e4204895a813b06744b540938b8607c421186290c46460407b4067801601b4095804f00b2000437a86ed00ce07ac28280130a1600240a381f101fd01d6145828d02b5019e2e8805d0c7209fc030c1070c4d01762e1883b0256004c0f8800f24ae0bdc0b980930db613aa000c059009e002c09585d50026002402e82a501f601b400082a306020c0c36286c10dda2004033850b028207ac03a891911fa249c486892909f6152c32582d700c220fc2fb892480eb10941f6806100ea078404182d7013a027c4f2826b12ed027e0f082710e5220ac04f85f70c61027e0d288f480c3186c30e844500c102760d288f681071bfc3808a3e80cf05cc94e87788003017403682a5024603ec3a1804f001604ac00481f1001e0c94169800105e6037c19580670126020c04e8937033222ec4888f3d0bd23d7204ec1e100b2167449d892d12a622ac27f870102aa06143b3832104ea09a44a8861d1261020e04188fc812707e428380ad03d603a4224956481070bcc45389ef121d019e004805d00da04ac00582f30656004c02780fb02e6000416982a50246019c2cb808311fa249c495890d114e19d42bd86e7122e218c0fc8763169e243a041c2f30afe0272033c00900ba01b4095800b05e60cac00983250e8607c403380c304ca189431483a703f210fc0f58505014e3b6c118936480cf017407d82a502460b4c00082f30106019c004806d0256002c1958013009e05cc02c811103d613bc2838093013b255c4e788d302aa027a049c1e128fe07444318763012605544888188812722ac457827108f9020e02e82f3009e0b4c02c890111fa24ac453827115f9019e3be87810ec6219ca3f8a41139e234c0aa850303090176036800b00ba141c09580590ba207ac22184490c290176033863700ba019c19a832f001604ac04781eb001604ac00980090b66141428580a70ef2488202ec067066a0c9c02e8059009e002c2ea80130ba210942da85c3014218e408581050db61ad4101817301be068c27187090272027449b89331276254c43b808305aa0592033c05d00b2013c005812b0baa1744064850b0db60374191832d00da04140f58151084a46a406f84e30142068c0918709022e02e403384410c46024c35c809d126624ec4a9895509fe1eb204ec0b901f9024e22385d10baa1c24009846b027e0422033c0b90142002c28586db00b2013c09585d5002600240f8800f019a09943128627087602ec033846b027e024c04e879301b207cc7bd406780b2013c005845d0d7202c4171811300ce05840628912822f0324005850b025601b409841098172060c05084250882080c061810901fb03f416b82e51395042649d88fd12a625344a184ff03c20c6452640fd827227948d681f11b6a3982050c00900fe0284084820281bb002c064850b025603740f480fd00da07aa07ec6f50221037602e80c901ba002c28586db009e04ac19280010322063406f80fd03d6138c096801300b2175423581110d7218d42e88612822301642e886350c46041e21d861481fb054436d812b03e216242c584d30c52129c0c38265126e23f44a98957018619d416540dd8016142c36d80dd0002037c03684ea81bf17547d840c980ba013c0058013001205cc06f80c90ef2141406ec06d02090326064805d01be07a4005804f00da004c0b98105014e0c242e880090102037402c80fd25361862082c00b0baa1b6ca3084ea82070c2476d40df80020bf206ec00b0256004c00485d10a0a12b425386db06c211741548ae309d6162c38c40c9801604ac2ea80090ba21bd406480df0a0a12b4253836108ba180c35f40c98012020431181d90172189406e80c881bf1bd4192805d0baa4f0c37a83250646013c005812b25ee4884081405d809e002c09585d500260024763805d06460c9437a830b0d821894314806d0d8e10fc06f837523fa516c081405d8016004c004805d020e3034082814a820f00240f8808125ea4f62082c00b0a0a017402c804f025607c40078105094611742dc82c9059a134c0f581070c6a189c0889181088e03a2088c0590821041e220843b087e0882082c00b020a175400485d10e120d8408386911db6180c1f38a470c45041e00584e3256a16242c0871880bb002c763812b002600242e881f123fa02040838505095a129c1b0845d05522b8c16684d303d6111c222805c820f002400591fd0102041476381f1020e24cc4a988ab128a04a432790330bd6414a083c00b23fa04ac0f881df02ce17149108edb065a085a082c1f10db6132426582cc820700242e89207010207c40b381df043224cc49d88fd12ae21044a288d90b7e12341c681c703c215fca3f854d2485037e0f580df0a161de204ac159012a0dd207dc00b0baa07c417488f305461a4418186c081eb0a5453a40d99212237c0d389ae81633b5449f40a78a0a)) (q (ReplayFast.packedGroup 6 0x27c009811b023e015400a80070c4208340f8827f042a09842ec86b700b24ad40bc817d189601c40cb872b030e066485f878b2089066625983fb1fd1065e0c39147227a12cc8a641878c92061c0cb864b0c9a3484acb8b5a832f310c0d58d9a830f31140d58d9c80b3046c08f837d00b201549508faa80b3016494991090c9212a429080c51fa62ac40638c3c80d3027c009811b023e0154106827f00d2312c0bc858b09c6487406fd2932219027e2c9826126bd01a608f862106fa4ad408d8055000e00341068179278a03a490e806900e3481c0df836080d3450c8a583fb1fcd004e08d811f00aa0054003800d02a209fc18981e90c4208340f886fb243616c42b585b30b161614009861d0da60f640bc85d9278a068c625864700a21924359818708de12940388349078a06640ce819700d204846cc81a51b3501a6214836901be13cc03487d50fe6203404f91c50979065e0d3836900d2340469a81971a65069e6978d2d032e33fa0cec121185a35945548d411ad619e40638fde833306646ac81ab184d06660cc819d1a3a346c0cb8cfc833b06740d281ab1871069617087d8833b06ac61b41999b0a361c6a6819785b61f620c3c6e10ccd05be0c3816e831f358468486511add06367bb81818bb63e340c08f8b031a05947c485dd1f06063c01685db00aa17342f28f7d0e7603b47b98f5f0086065c1c1837f095e200c93e4197805a4bc403a41958bca3df20c7c0550b9a11bc23a8fc91f1106367c585e11f1d060e021818283134cf403a41878bc20c720c2c055032d060e23a84b7261906067c585e31f09034e0c582c101020a2c0698233064a076a026c045009a3d820b8d38127ba467a0b7cf7f02d717a47d2416580aa05920b3c00123b5059626a819682c305bc37691b9098a2b44a61415d93ae11aa0adc3cb25824d720acc055010e3f120abc02f1149053e2c6817082930d0c90c407380e605ca0a2c50709c9050e2e4820e81b70f8c946935c813b027406d414187c207aa09fc39709860dfa09ec41703d504b601482d1095e04b2089c113293504e61cc92c2826f007c0128efe825b11e414a930f025a1ff410a87512a2a207209ac049008a3eda096cdbb258e4c3a095c50b1db104a62f290de824f4e940eb8591233d048e17b93ea824344bc08bc521224d04561f7835e8227007c01e871a820f142c93d40558bba015205ac73f2b1d015602a81150f96041c05a8fd282230a5468b40b5808602d2083c10700aa0444085c5e521b102d60a880b500aa4414857810b220e044c08b949b0e36009400f8f8329963d0208bc11300aa54fc02a80d10e2e1e3440d90af022236ec86c821d020d044e02a90af0216441c0a88fd30396044c2ed910d022a206c068860d052a1c5438787111f0646243b687410f3a090423083b2822b015408580b5220a11448888107020a1784887411380aa3f4c290881b221203448888c172a7e1c443ce870f0e821c543b687170f1a015485780b5220a192414a91852a563eb41208f8308c20ec460883f707d617fc1f983168223015405a952f2209042e05a805502064412084c5212ab504162e68104820f01548854105a1f21bb4a5985b88207003419f40ff8a4a07aa07ec001068651ca07dc4e126e6172c0c5859101a903c6186936a81df0cb409b91e681bf0da4279838e81bb0c8c197876a81b700cc168839901b6291c1be40db97b64c0206cc1e10f49033698a801c819300eca2c40c58c92036a05cc5c30531008601094d08163274442740af8aaa0562053c5db15b5027e2ba81bc813b0e644284095801a533a049c6450d19020e00a860a80ef17748d04075805a0d5a036c03729cd019e3218a7e80c3143451a405d8c7a1f92011c023292d01662258077106d013e34c86951f522b9c2c6850903d5004e006826101dd002e188830b02e5002617482c88003000400480590b66089a004c00100b204d40048001001604ac22283cd03d6162c56c4009801604ac078800100b216d4113400180b2002c09585d100020024027805d0b16004c0f5828d00c10176004809e809f0024000827f013e004e0048001009e002c095858b0dea1bb402e81ea8013019c09182a50002002c095800903e21414285850702ce01b437a807500fa0a2c009826502020702009c05900ce048c152800b0a0a142c049804f010601d402880128127256c457812912d5020e0f081e5114d01d61498000802701b437680010dea20ec005850b0a12019c09182a5009e004c4848999136a22dc4be81550e0209a436640138026013c005850b00da1bb400086f5107605cc0338123054a14140b385070a1213bc2d985c300b204ac004800f0b8201f403a834f098607042e282df015e020c54280931176234446287bb1165024e0948919138627645018989143a055421480cb0562293203ac28b02460a940b385d12b1e13a430d841f022a02bc30a406d80ce048c152800b0a0a142c0b3812b02064882033c06700da040c04f800b0a0e142c0368001001207c411a80750c4609bc03e841d0c4901d60f88001001604ac11a850500ce004c146823305e22084910406d80ce0004027800b0256004c004858b0dea1bb40368335065a0bdc178805d03d614140a5922080db002c37680010b16019c02c806d0a16141c137829280db04ac00481f1001e) (q (ReplayFast.packedGroup 6 0x13741be8ab9015e11240f5801307c22b5c05481870026037c55c8acd0206104c8cf84cb09ba0df4057844903d60f841dd855b15ae02a41d5926328763dc456681030826037c8cf84cb09ba0df455c80af089207ac1f083bb0ab62b5c05483ab24c6156428d8637287612bc19f800f0706016c009834526da029c077906308ee45f486b40ef8bb6199c30c80ef049d029e20980df233e132c26e837d157202bc22481eb07c20eec2ac8ad70c6e50ec0bf81411496029c1274141959a040c20980df233e132c26e837d157202bc22481eb07c20eec2ad8ad701520eac93182a481bf50ec009841301be05041dd837d1d32141c0bc809109b6061e8ae85e122b105e620983dd0775050628d80df00b6004c20983391d3212bc0bc817d02820fe422d8feb21261ffc0e580430eb105060a08e9882f3146c06f805b08a2004c0818acd08260ce42c085370ab615540a3814107f23e4c8278f7103623fac47f90928283016c22880130b0214dc2de85bb08260df41d5801300b611442c085370aaa104c42f83b9159a4a9207fc5e51fc9037e00980df004e3e4206fc05b08a2004c209834501be0efc1dd800f0a360df474c8383095e1604ac7936d2751037e1e2801308260ce41be838306aa1f3c843945f1fc1036e9f3817280b7004c02d912e81b317a489640af8026104c313862301b20f3a056c6fb04ca18a2052c52b01fd016e009841306fa3a6428384d5099e02441dd852500b607aa048c3e107ae07aa02dc4490e95004e07e80db0bba036c2e6841306fa3a64283833f070650ec081801306720c6c0c685310a5e0ee40578529015a07040f580a5084a11241cd84952946189c9f982411506094413e832d05fe068c11d80df29b2016c54385c1028212ac5bd8091151d05069ae87870e6252a401d93d080b70294a6c805b095609548d381fe80b70504048805b0b822e7a0a0cab310a62ad202dc09100b62b2206fc0df0282170412a84ab167a016c55741419a22214c68940df9912319454584ab0b7e03cca5440db88260df474c8507063e037c06d83ba81bf104c1be8e990a0e14bc42340138826037c19c837d077614a42978e990a0e07ac22486230dea189c00986b90282185a0a6c5e91f4d05062328b668217042c885412f8bca4542088c03b2469037e209837d1d320cdc28380db8886050496f858b0c061b0a009cacd0826036c191832f065a037c0a5814d288a0c240dd801306fa0cdc221825f0d85004e209944506720eec297837d1d3207ac224839b092a189c31191c7181a099435e80130421037e2098e0106fa3a6406f83a307762b5c2aa83950221037e1be835b01bd036e56680db08260df4097840506b62b5a097cacd01b6104c7008e9901be0e8c1dd8555022303f425140df86fa380419b80610aba133c2c58ad90945036e209814b029a51141a881c5245e15941dd40d98826023c2c28380818b3bc43cd409fa316036a037c2450f1e1c748ab406982020c1202cc12f0e3651da009c01300de0162009c0c504c2004c1068555013e2a040b9817b00d24824385409f88ba027c0bd40598c42083400982610b0a037c06c8c4b06fa016206cc261041a004c06c40df84c2004c10680df01b101be062861d04c216140098621041a11a42638093013e08a40b992090b9e07c462593c50346113c037801706da022a06fc27f031608ea06cca8102e503161308585002608340f885d917de0d1c02cca8100b101c63588a0b0a1205da02cc173268e05ea009c1f1002a015400980590d7a176202cc09f0026015400a800d02a209fc310820d03e208041e1805909de098430e921d0bb21adc0348071018a3a5406f811102f2345c68e8d1919fa304c68d8d1f0a820b6c2b980d9107e18ac9ea4179801a0f0c0bc8d7d1b0e35346c482e10566152c3d886ca82f3448c2909538822300341e18055000e448ca9c8fdd00ae0fec88693a32231037e38186ff0e023682062c0690402037c06281930475031603484ef0236047c0a8817915d6141c06281111a6a06ac60d41118222192c60a81ab1a45044660e81ab1a6d031602a8007240e0314327864d1b2606ac61f40c5831e10a408880c51b2d044637f86511a9e364416a82b30ade15143da85ae80e31ce4505817880d314140d64059813e046c08f8055000e09fc10680690c9201640388c4b02f2162c94984e281bf037c68b8d1d0c96347a06fc0df030e360206fc64f0ca2363202cc05900d21924358811b023e054431084a901be35f468c864f1b0d037e088805701bd044632484a9018a40ec0888372830f19346c140df8a42441a034c09f0026046c08f8055000e09fc18981e90c4208340348197233e0df439c818701bd065e95a817918961acc0c380712286179c8ad41878c7a1b6433240698236047c02a834900ae061c8cf86b300ba45ec2f3916680b3027c009811b023e01540068621041a01641a4805700d2061c8cf8179278a03a4359805d22e6459c1fd8ffc830f0d2439c805d225501a602c80570026046c08f805504fe0c4c0f4825100d20e0c30e903b12061b7430987c9048221d2034c6490d62016402b809f0026046c08f800d0c4208340f8837d256a05e49e280e9223e015c88a83490c9212a402a801500d20da41fd94371ff63ffc34e8d6080d34ad42ec86b7030d016603486490d62) (ReplayFast.packedGroup 6 0xfc0128007036a0812070c03f004a00b400c8007018b0534882403f800e00fcabe870d009b1794840403f807e179400381b5018a05aa01fc21701c2001c1068477007e55e4026957d021242047b99307038a3c8a084c1b326e60e0c1fb83570f921e749ac404d87960914084403f800e080c0268135038a17a42f28f5d007e060209ac0c50311038610b8135000e05bc19980e1043655f40e7815b0e1a3dca070c0072afa073c0cc821d02b63dcc0708efe83333d24070908083031c6ca4d820282df04d4199816f07961484122952d233206043f3416f800e080410181cf02dd0626100816e826b001c106804d026a41f2070c0e1037d0426993833d03021f3a062c0c50e2e1e3408441818f1e1c749a041538e361f9c1e5932b2a5905360e08f82826b1c34889410987c6081c9ae40c584160824062823e81ff0a440be951081a31bb490f85b8804717ac88b4007804603fc2f580d1000e007c016802300aa17947f8814d1fc90346003801f005a008c02a810901a244540d48f4682131794003820d004655e40149513039604d425b93090fc246c2003c20d004655e4084860900aa001c02b85e51fe23f9401c803f029b06a478641098f3e008c1069579008a148408492af0bca04d6011812f80aa00540b391328213011438d88070bca544c0848055243a44c207fc0550055008e2f58023068e55f4000816501b103ee1a3816709b24e440a9927281bf037c7b540f5879652c2032c64503c1008e0118065013203662f280918bd244ca032c02d042d01361068c30804717ac011404b8a4250f2011c79f00463f1a01cd39308de0d941e2919880470114011820d007200dc1f892a508de4e4cabc4039aafa083402680450e2a468c00187c70bca452407e939b22e9008e01c80230132036201cc0230072080404c816e8073008c01c8099249100e6011820d008a024407a8221008a1c548d180030e5e177407d8109272611bc98185e5008a3d2481e821b01e600e4025806481f7179489840f59862026632081a4812317741a0911702ce55ca045c63d0199013602294aa8047008c097802301fe008c1068045012252ac2f291488047013401180991f12083407a80fb026a4e4c01f808b1ded04d62378475003a3d9a07dc1810686011407e87152346329c0b3814c81eb3e747b1804500061c543e391a3273603f47cf40998046013404c83cb041a03d409a80c1007e03ea09ac3cb100903ee785808b811606fa07ac52127be0d0c07a85e5033a400207ac045233102661068755004601341068099008a00fc09a8f0901f617a47fc4099809a083438a91a300061f1c0c4846f08ea00748914023809a0d0c1068023008a02647d78f651fee30d40ce8ffc813301141068f5f008a026429083cb285a14849ef81991f6502660228fd68047008c7c4820d223e1c6c3f3952d041a447c1e5932708de4c4c00187350e2e1e3428f851d207606c461a809903ce10dc00e84f91dc203d440b866d03f9008e10687152346013401181ef194e0794a1c80fd1edd07be38a91a303de116423b847520ad07be985801c83cb1c6c0f24023841a14847c3852103de008c07e91228047008c81c41ef88de11dc23a801d20ad013610681ef008a01347f68fef079614849ef8ff3033306649d641ef841a1c6c3f381ef043e3e5ca96915e83fb1f5c0fe8390843f1c548d1821f1f2a329c7cd8221803a11bc9c9421f8e361f9ca968715234611642378475003a45820f7c20d222a1484889406d806e07bc036421983763c6210bc5e5221508362f5800f2af908162f28f98838f00d40e342038bd250120ffcf5520a200c400b40918bca4502047c0910bfe023a0fcc5dd035104565e882c502664dcc08a859126c107d602084b3247507c61cc837d05a200e408d818b00fa1dc426e844103e907b699a8ad50455068e32281a283b302140ec41e58fce54b20f1c4af0a360dba0c3c18700aa059a0f0c5272649016e1a3805a83bf190c0d241d9806a005a0ebc3f124bd07460b2809a839f00d40e0405988ea0162000c001293d071e00088a4838b00041e4409b8002026a0e1c0010539070600094d6837f000493441bd8002537a0ddc001286506e60009448836b00043d040178002005a0d7c0010bb106b62fe843f04521afa0b0c00100aa19040b041ab82ca00aa0d4c03305a20e642d5837c834f000462641a58002475a0d1c4d71cca047c53d419d800251ca0ccc46f0039034e000934f0316496408d8085057e05cc26f81da81430e6416092f501a60a2c05040d3800249a40189259159e137406940b38002190c1a380b30bb1065e9788c46831f0e1c03a41878c8629f2070c4e126e603ec07085ca82ff07ac36b947082af00040ab41798dda49cc287811882eb0434116807a8283178c246413d854219a206ac0d502e9000600081f121ce179489a405b83e2016a08cc693272e1a6208ac4e102f502ae22481ea814f0eec203813c803710fc224801a80ef177403b94530c2a0c1c5cb4053806e021c02940a5891202940f583c1014e0034236402b800200aa035c28b088e02ac03581188207110c1d040ef8066141c282836281bf1244019839906c502be01b8489022902a6054848907461c9c1b040a987b62b7a053c5810b120eea02dc63f23a9004e8e8804e801f104c06f919f0996)))) (q (q (ReplayFast.packedGroup 6 0x1c6c09385e1100e1f3c9cd910a8067042c2ee83ad002e00cc0138f4c806700cc01b8111003e00e2088c3ad002e0382019c3ad002e04dc08885e11e9a00cc7c74111826e3d240198f8a82170004085800f223d042e1a1800f002e448c7a2810b0132070c883912120fa11d4927410b801e4b32083c47501fb00ec0cb40ef81e6204a076d105005a3d0c058803b044a0444409800326ee03cc81b81c71f0903262ee802a815746c422b912308ea441a036d10b1e9244c401d88d6801b015400685ef07be01b41e04095853e4dd2042c18b26a602aa037c03b0b520322033c64300dd012605c80d7026a035c05c80b3068e03bc076953504c24f3496282ab042a03f404680850376076402494e1020e0254a8583f70516039c0e48066820f41e48048f230586016c84140fd81fa063404d40fd8c8653dc037c0f100de11bc3f3815c81df01acaa84049805a00a400f804880cf019c0b140ed8172077c06b40b981ae000407e406b817201aa06bc0ed01de015400a80d702ce518c00a805502ce03aa07ac01d223103c6016806f01e903be03580d701de03c407ec0eb28c503c696293cd04c2190412e945109761bb427686290dba108435f85350b763ea408c40ef8116035a075c5e70bc644ca071c0411f9e0dc4a7240a9803e02a206bc0ed29124472066c5e7226502e613093cd08321c149d980f08153010438b409f8bc6027c7c540a58062048ca0b822f25e6208428687a88147045c89281f51e890276259879681130404017807a80d71054044841904c201ac436409584ba0aec10995a32a160a2c075406b81d601ac107406783c6465a022c3dd0bba19149ce931d014a00142da80a8807f04cc0d984e1058a1fc201cc03b007100ce01d809e804f00ec00f94aa802f009c890956f008a0e649618045004e00fc8598001013a177c891812d207207c404a924d20fa0d0c0198055002e0e641be83f706fe12bc7eb80cf004a3e1c033849d0dad02561a180330002027402a801707320dfc0519311012a02e2051c033073200041a1809d06fe0df402a858901de005c27380e301ae084c0b6927a80cf00cc1cc835f07de028c08386d6808b009cabd80272166009c022811520fa19bc01f91072ae200b4000945f100e1f3c9cd912300ce03348934045804e4b3201fc001223e009e0fc80452586559c1c180fd0216015c0e2852100a20d0c0138195007d03f60229567027103660949128818302142ab855b2ad9011600080c101fa048409781390c0200b402b83431fc2439c022871b100e329c89c81b9227648eca1c92af095e410c06c90868273000486f80010f3d04be06080fd025e04e485e8115005a0d0c7f0908728be201c65381b9227104e6060814c825f000489740fda22203060608001068604140b340c18182024206cc18b0271030606080d9005a4b3c1c180fd234a049e89885e1226d030600080c081570afc05581e881bf062c9ba40c1953e44a2000c00122ca0302013c02701bd03060609171106203042f491708183049c000841f279a030413081710c51049e8e0800081bf0f2c8c8952c8003000400781d1224a003c95040b58c8606ba000c1d1000102be54c90af003e3d02000c001016a024400f80df015e3d34070c5e11e91037e014802501be04da057c399027e0df405786d6816b000405a80d9a21e178488540b5805a0246a1090ba8003074406c8000806b07a412c814280030d0c0a88187025e05440009479296e03040d180b500861c543ae80030056061426784af012201540d186450bc244dc88790bb02a604247c7904103964cfc032803502be0aac0bf817d042252547a683ff22aa493a060c02b266a01540c280e104550006097815128f205440979133216e3f6c0d1908100863a441a1800100aa061404884af27e607b488580c1078e049c0e5933f05560abc33b867b04261c4c62882430c3a46b46274151868605343218165035d053689a85e12275046e3218167023601542344139a18e0352097c12f035645c209ac055013504be0e890f52269047e32281ac8153121405440a5890a029207dc11f01f5034e16280d2823719040bc407787ba01da084c2952a8d032601380c881c3121456a40d18bd6080a055c02f02e9028608d8ace8123015460c4067a24618ec892405f8b66017a026c325155900f601e8f0700863c8a01ec03b007a3ed2003c0070bca0282024c2191ed9001e2f580068033058404d40078bca013400c80072252445c033903d00ca073c7c59117068e01241f1825100024b0c95e841f0c4e306426780aa80cf00648948347222e013402480070052000c3c280672a56551400040679f1607040338090809b17ac068957d03460132068c019000e44a488a907f0e1a2a7a062cf8503763d0a05ac5e1210900662f28019014317a4097403f9f1606ec7a44019807e03142f280070bd6007c01480190682028404281c103fd028600f80251f3204e4780403f818a179401f820d000e0284228802300921c443ce8151036a3e2c1f18251257a107c06880b4814344840508f87006e178c0e09112818b001c0708019005a00942f580c481c3179401f80492216008c00187c70e2a468c1a1939b033a44c2050c245266500fe2f58007040200fc00c80250052007c07083410212070400b8f731ed6028477f410981c2) (ReplayFast.packedGroup 6 0x1761a3800d21be0d141a08347001a43649ac87e32346329c873808b21c500e61a383450a7643b401c405ba1da3f0c1ae81d50ead001e0178081068e0d042e780070952143402e4007805e01ec0878021068e00341a085d30b9e19a481680071352251c0f9896c80b30644192801502ee05cc0fb81da804f009c4d4403382020d1c006801501123b6402c940b02ee013401982c880b300440e98058809704041a3800d068600440c580891db2012c28387f509c601660d080e880af174c2e780470279014e1a083432a621ea2027c3470682174c2e7801109524e2c252855d0abe02fca268664809b00540c882eb02ed01261a3800d002a0d0c017818b0092012c0268871280e0bac03e810d046501361a3800d002a0d0c017940b081a01f40a5810d2a19012e92c95990b9501260c5801506820d0c3ee92f30b66141c06a402186860082023c5d30b9e19a4181866280870d041a18011005e043413e807f020602ea009c045068e174c1a18013008501161a0834305f20bec35487a880870cd41928347002a174c1a1869729de3ea4272850b0a0a0cac19882f102960e144cd890b02aa22e2020c3470ba60d0c01f80370d2e53bc2728145025500fe17c82fb011100f632a804e807326c44a781f312e900de17682eb011100ce008830b061a039a018c06b000500b60a0800480574384014c5e321b5009e0138384800f0a94006802f011201ec00292b7000e40b44d488c711da04948154027a1b2429486f902b21ca02748704025808e010c838402388e61794003913480431794011401d805e030200dc0490005006605c8002801b035c00140058c02000e00c953500325264002802d0036000c002802900320074013950080070064006801d0042548400c8341000649e42f180eb01a64202010c019000a00a4a80401d803200140129532801b000c0028025003254cc0069550800b0194002801900b60074a4483470bc603ac89080fb02360fec0159080803b000c002801901d600740ac809a800b006400280212a42011c38d80330f9e201c0759489011602aca3a803080671f9c883803d221100860018019006e0082018c031006500dea90805702ae0072019d0830e664202018c5e327de44c2010c01929ee001600c9499003200840018019000a003400ec047013d006ea7b80188007000c00f8a950031000e00c8003003a006c7eb803100b63f62018c0e31e0d007600e805b0005007600c800300361f443e78031006600dc0c7846f003a0484a1e9126806f441c0259108806701347a240318682069c090943d223e06e4051401b8032000c1a281b901d5000e00c949900060064018801b0fa21f4c3f387cf152a55441fd8033222244e4a768377023a410a019c3fb0bc61f3c3f387d30c8a020c01f403180360064010c0c90bce077c89d401b80060064002c5e32242012c89440038032006c0018f07000a3f4c020871b00421f3c1e2818f08de4c747f04005808a3f82001c01b0032001454a800328aa5222001c36b0f1a1f443e7804706ce00c42f9918903f6274c88582551f1601d42378002806309147c5818d0bc2026c7c7401b8032006c0188f071fba3f649a28fd3008200e2018c01b003200c4a90400380061cd439780f3048a550c04b80ff00c500c601b8031010e178c0364031808e0d9c4e9803300723e0c018910a806744c488680331f1900de7a580591e81006e00c80051e0e02a43c680531ebe091496b8fda800b0064037834506ce00dc00280870bce01cc2ee83dd0fbe4a941bd93712ac2006c1d440739f1e00c48994037803217742f18037037a0332037c019068a17742f38f4d26e23d3a032d499003101360258f46807f0ddc885403d87f64d6201cd2f10e0d00de9bf80770c6e187ca8540318712089401840278922075a00cc027003242f2013c0270032447201ac4e50d2d00360068156806700940374027804e00647f040278032003c89380171e9e0004013912e806300ec077401980323ef401890b1001e005c79780af215e000485a90b728f2041c85c4031803202640484019806600e47ea9117006200d400c9114805712bc067401980b600ac882802d1faa178488d80190dda51f41fb8a85023e41ec99c84ba806b444c882803501e23e1401b8451011500de88b9105006a00dc88c803d00ae00b465393930ffa010ca2b907b0522037c042403da232441481b81090ffa329a01bd105005a03f47a1403588de11d407a4031806600c488a8531290e3e14015805b00aa024c9de846f0a0a00dc0478065014d00c60198fd50072445c88280570062055c076403180663f5401c910500ae0d1488b802d1f0a091401e819d223211d4018907b0086060ca2f951b2236201c81b86410dda013422c80a50a3600d436e86be806300cc01c9105223211d47ea8f85048a00f402b834524ca4d4c01a832f006e00c4454818b2a460854a7a8383017a5494ac080dd00e619c4313403da20a015c07640398066445c1a085dd26e255ca01bd037070a4e1a019d4790686042c01980371fa6095c7af813b26e252da01bc099296d00ce0858001006644a400083ad06861784896810526e100ce08583ad002e00cc01b803f007a0eb400b80af295500de04c8033821600cc1d68017015e00dc89b910f1e9a041c8994037875a005c05780e10076)) (q (ReplayFast.packedGroup 5 0xb412580be805b0d1c1a085d30686173c1a2860300c200a6335902d135228141c283fb21b9009e5778038804b51349e34013803a043402e800b0c4e001c37b86f90012030c1a3800d004200542e9802f01ee0bac17c86970026036c0a4401385f2174c175869705e20d1c0068341042a030c002801506862914266833110420d74012801305de00b48c6401d80ba002c3138007068e00341a085d3068600bc0138449003a01ec1d0843501ee141c1758696804f01740058627068e0034017955900c6391a00ec05d0016189c1a08343089254f2005c0070dee1be400480c3068e0034008802f04ca09fc13e8065021a01fc05b80bb0a2a110c5634009800e01740108347001a00441a280511f8604048c780e900121bb400580e521da2262004c00900ba463c12d8011020203a41a3800d003a00dc0b482330111007602e86230202463c131801101d2001c1a3800d0ba61a6434a814f007e03dc044400b868a0d1c1a186ed0c3a03948768a31223a178c0e6400980ba463c1318011020203a40038347001a174c1a18041058e00f2003c05d00420d1c0068343011a014400380c30202463c00484e90536282444a842d01f21d148f487f3001628b430e8a2500520732005c57b236a179c201400980ba001c8c7826304b6004408080e900420d1c00683410ba60d14017804b0066074c0c9819103d201a400486230d66180c222804f008e07ac816801d142e1afc8764009800e01748c7826304b600cc0c881e900d2064c008810101d2012c97081d300420d1c0068015005e486c0138071001251740f5400984b60d1c1a285bd0a6a4aaa003c347002a0d0c0058057000e0c54187806b02f6064c95a40078012002c02b804300ba0d1c006802f04ca189c003810f00f10026005805700860d1c006823305d60162003c05d0016015c0218347001a00bc02685b3015a064c0248005002a0d041a18081086a4de40048006809b0d1c1a08343256a01b41d0804d03220202021c05d008618dc313404380ca09fc0c9804280db0d1c1a192b5001a005416493e702f501ae18a830f02e50126024805680cb0d1c006802f06260994086852280af002c0108347001a3f0c02e834309d20a6c8e88a09123e032c063898d112a0c4c0868264801700841a3800d1f8601741a186290c4627fc141956304ca0c4400580a106ba13a414d81cb123d002e1a3800d1f860d0c1a2800b09d20a6c50490dd07f6436a005c311068e003400a85d306860d14005817b0326138c2c085b10d8e4884876826c804f0d1c1a08343009e015c81682a5004d018e03f82f700f901761fb802100ba0d1c006834521b9) (q (ReplayFast.packedGroup 4 0x760108055002a007c00e4021803a000486d9297026a007200fc0b50031007600680d8802741fc000907a8023007c00880010e1a4dcc86f8fc307ee00eca7240118022044c83740118002437a005c1df00310026000802a800f40ac00d9036800b06ec1a3800d002a174c010805d000e002406180050c52188c14182652ac60c4434c805f0016137c00886c7033e156409840118686545c88e400b80ba174c0028007068e003400480c30c52188c14195630d320054132831100be00841a1834506ba38f42dc81cb21da248a002c0090186001c0108347001a1be43768027000e1be400e810d005e1bdc002801303d2043c00586ed0012030c02e8021068e00341a2818b032607ac00893e721da28344c880cb124500461a383410ba60d0c2e78011068a155c1de8559004a00a2009c3470ba60d0c0c8819b008a0bb401a4005800e1bb437c8009018600841a3800d000a004c15e8027868e0d1429d805a8027001c002802f008a004c2e980530d2d001601780130102007408680070dee1be400a801103d2001404a81b726ea051c8ec8061017d001600386f9003a04340f4802f0026020408786f706820d0c0088005054a00940308435008d001600386f9003a00bc009808100ba002c31386f70dda0024061800500420d1c0068011004e) (ReplayFast.packedGroup 3 0x1180050006000400686008007002486e8007002e000c8b84009801e001e0038001001a12c2003c5eb0bc64384002c0010019000e0088f368003002401080090002445c0048001003202cc858800b08a2004c0018201068e00540468005003e00740588007044a3a8a00ac009000242c40059105002a00c488940098bd60022005c00b0002069432180d10035005600080211f0a005400c4021800212c200ac01500cd007e00a81d8803b00540624005802a001200dd0f303b9005601180150036114400690e0802b006c228800d0bca015400a85e121ca059c873401b80460072004c01b0011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34429 : (runProg 6 (evenMask 217) (s34429,get4 s34429 0) p34429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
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
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h9 h13 h21 h29 h50 h51 h57 h67 h77 h82 h85 h89 h116 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u29 (R u21 (R u13 Z1474 13) 21) 29)
  have u31 := (R u29 (R u21 (R u13 Z1480 13) 21) 29)
  have u25 := (R u29 (R u21 (R u13 Z1483 13) 21) 29)
  have u61 := (R u29 (R u21 (R u13 Z1486 13) 21) 29)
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
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s34429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3701,(R Z7160 u116 116),(R u1 Z3 1)⟩,⟨Z936,Z4618,Z936,Z936⟩,⟨(R Z2001 u55 55),Z5222,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u118 Z2773 118),Z6132,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z191 u67 67),Z3998,(R (R (R Z7347 u25 25) u89 89) u116 116),(R Z191 u67 67)⟩,⟨(R u96 Z1235 96),Z4779,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2161,Z5379,Z2161,Z2161⟩,⟨Z3026,(R (R Z6494 u25 25) u89 89),Z3026,Z3026⟩⟩,⟨⟨Z380,Z4194,(R Z7617 u61 61),Z380⟩,⟨(R u96 Z1557 96),Z4956,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2260 48),Z5593,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6725 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z586,Z4382,Z586,Z586⟩,⟨(R (R Z1817 u67 67) u115 115),Z5086,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2428 112),Z5820,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3465,Z6969,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R Z7208 u82 82),(R u1 Z39 1)⟩,⟨Z1001,Z4674,Z1001,Z1001⟩,⟨(R u119 Z2023 119),Z5249,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2833 119),Z6197,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z276,Z4046,(R Z7385 u116 116),Z276⟩,⟨(R (R Z1354 u82 82) u89 89),Z4840,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2182,Z5406,Z2182,Z2182⟩,⟨Z3077,(R (R (R Z6530 u25 25) u61 61) u89 89),Z3077,Z3077⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4234,(R (R (R Z7706 u25 25) u89 89) u116 116),(R (R Z455 u77 77) u89 89)⟩,⟨(R u32 (R (R Z1642 u30 30) u31 31) 32),Z4990,(R u32 (R (R Z1642 u30 30) u31 31) 32),(R u32 (R (R Z1642 u30 30) u31 31) 32)⟩,⟨(R u13 Z2313 13),Z5632,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3333,Z6766,Z3333,Z3333⟩⟩,⟨⟨Z616,Z4434,Z616,Z616⟩,⟨(R Z1865 u116 116),Z5121,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u48 Z2462 48),Z5869,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3525,(R Z7016 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R (R Z7246 u25 25) u89 89),(R u1 Z92 1)⟩,⟨Z1095,Z4726,Z1095,Z1095⟩,⟨(R u112 Z2065 112),Z5298,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2930 113),Z6253,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z299,Z4086,(R Z7524 u82 82),Z299⟩,⟨Z1404,Z4908,Z1404,Z1404⟩,⟨Z2214,Z5439,Z2214,Z2214⟩,⟨(R (R Z3153 u93 93) u117 117),Z6590,(R (R Z3153 u93 93) u117 117),(R (R Z3153 u93 93) u117 117)⟩⟩,⟨⟨Z501,Z4280,(R Z7735 u116 116),Z501⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5029,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2349 48),Z5667,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3384,(R (R Z6829 u25 25) u89 89),Z3384,Z3384⟩⟩,⟨⟨(R Z719 u77 77),Z4482,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R Z1922 u117 117),Z5160,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u112 Z2480 112),Z5998,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3618,(R Z7093 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z161,Z3882,Z7290,Z161⟩,⟨(R u119 Z1193 119),Z4758,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2122,Z5340,Z2122,Z2122⟩,⟨Z2988,(R (R Z6377 u82 82) u116 116),Z2988,Z2988⟩⟩,⟨⟨Z341,Z4142,(R (R (R Z7582 u25 25) u89 89) u116 116),Z341⟩,⟨(R u32 Z1426 32),Z4929,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,Z5488,Z2235,Z2235⟩,⟨(R u118 Z3202 118),Z6643,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z535 u9 9),Z4330,Z7773,(R Z535 u9 9)⟩,⟨Z1761,Z5065,Z1761,Z1761⟩,⟨(R u112 Z2387 112),Z5771,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3433,Z6892,Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4570,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u118 Z1958 118),Z5193,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6063,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3665,(R (R (R Z7127 u25 25) u61 61) u89 89),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R (R Z7177 u25 25) u89 89),(R u65 Z22 65)⟩,⟨(R u51 Z946 51),Z4628,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z2007,Z5230,Z2007,Z2007⟩,⟨(R u118 Z2777 118),(R Z6146 u116 116),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4012,Z7353,(R u65 Z233 65)⟩,⟨(R u96 Z1242 96),Z4789,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2167,Z5383,Z2167,Z2167⟩,⟨Z3032,(R (R Z6502 u25 25) u89 89),Z3032,Z3032⟩⟩,⟨⟨Z386,Z4202,(R (R Z7690 u25 25) u89 89),Z386⟩,⟨(R u96 Z1561 96),Z4960,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2274 112),Z5614,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6740,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z591,Z4394,Z591,Z591⟩,⟨Z1828,Z5092,Z1828,Z1828⟩,⟨(R u112 Z2432 112),Z5830,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3491,(R (R Z6985 u25 25) u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R (R Z7214 u61 61) u82 82),(R u1 Z43 1)⟩,⟨Z1014,Z4686,Z1014,Z1014⟩,⟨(R u48 Z2035 48),Z5270,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6205,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z283,Z4056,(R Z7494 u82 82),Z283⟩,⟨(R Z1359 u82 82),Z4863,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2186,Z5413,Z2186,Z2186⟩,⟨Z3088,Z6538,Z3088,Z3088⟩⟩,⟨⟨Z475,Z4246,(R (R (R Z7712 u25 25) u89 89) u116 116),Z475⟩,⟨(R u96 Z1646 96),Z5001,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2329,Z5637,Z2329,Z2329⟩,⟨Z3340,Z6772,Z3340,Z3340⟩⟩,⟨⟨(R u29 (R u13 Z628 13) 29),Z4444,(R u29 (R u13 Z628 13) 29),(R u29 (R u13 Z628 13) 29)⟩,⟨(R Z1869 u116 116),Z5129,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u48 Z2467 48),Z5955,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3536,Z7040,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R Z7251 u116 116),(R u1 Z102 1)⟩,⟨(R (R Z1121 u30 30) u54 54),Z4736,(R (R Z1121 u30 30) u54 54),(R (R Z1121 u30 30) u54 54)⟩,⟨(R u112 Z2073 112),Z5304,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,(R Z6349 u82 82),Z2946,Z2946⟩⟩,⟨⟨Z310,Z4098,(R (R Z7533 u82 82) u116 116),Z310⟩,⟨(R Z1408 u89 89),Z4914,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2223,Z5445,Z2223,Z2223⟩,⟨Z3158,Z6601,Z3158,Z3158⟩⟩,⟨⟨Z508,Z4290,(R Z7742 u116 116),Z508⟩,⟨Z1712,Z5038,Z1712,Z1712⟩,⟨(R u48 Z2359 48),Z5675,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,(R (R (R Z6833 u25 25) u89 89) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z724,Z4498,Z724,Z724⟩,⟨Z1929,Z5172,Z1929,Z1929⟩,⟨(R u112 Z2485 112),Z6018,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3635,Z7100,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z178,Z3886,(R Z7313 u82 82),Z178⟩,⟨(R u32 Z1203 32),Z4762,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2133,Z5346,Z2133,Z2133⟩,⟨Z2996,(R Z6392 u82 82),Z2996,Z2996⟩⟩,⟨⟨(R Z348 u67 67),Z4158,Z7590,(R Z348 u67 67)⟩,⟨(R u96 Z1440 96),Z4933,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2239,Z5498,Z2239,Z2239⟩,⟨(R (R (R Z3235 u31 31) u55 55) u61 61),(R Z6664 u116 116),(R (R (R Z3235 u31 31) u55 55) u61 61),(R (R (R Z3235 u31 31) u55 55) u61 61)⟩⟩,⟨⟨Z544,Z4338,(R Z7781 u61 61),Z544⟩,⟨Z1770,Z5069,Z1770,Z1770⟩,⟨Z2399,Z5777,Z2399,Z2399⟩,⟨Z3439,(R Z6903 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4582,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1963,Z5198,Z1963,Z1963⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6077 u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3672,Z7135,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,(R Z7182 u116 116),(R u65 Z30 65)⟩,⟨(R (R Z986 u67 67) u115 115),Z4646,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z2014,Z5238,Z2014,Z2014⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6178 u82 82),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z262,Z4024,Z7360,Z262⟩,⟨Z1307,Z4793,Z1307,Z1307⟩,⟨Z2171,Z5393,Z2171,Z2171⟩,⟨Z3044,(R (R (R Z6509 u25 25) u89 89) u116 116),Z3044,Z3044⟩⟩,⟨⟨Z398,Z4216,(R (R (R Z7696 u25 25) u61 61) u89 89),Z398⟩,⟨(R u96 Z1606 96),Z4970,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2281 112),Z5621,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3321,Z6748,Z3321,Z3321⟩⟩,⟨⟨Z599,Z4404,Z599,Z599⟩,⟨Z1843,Z5097,Z1843,Z1843⟩,⟨(R u112 Z2436 112),Z5844,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3508,(R (R (R Z6991 u25 25) u61 61) u89 89),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R Z7221 u116 116),(R u65 Z63 65)⟩,⟨(R Z1036 u82 82),Z4696,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u48 Z2044 48),Z5274,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2865 u55 55),(R Z6212 u116 116),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z289,Z4064,(R (R (R Z7513 u25 25) u82 82) u89 89),Z289⟩,⟨Z1380,Z4884,Z1380,Z1380⟩,⟨Z2202,Z5423,Z2202,Z2202⟩,⟨Z3101,Z6557,Z3101,Z3101⟩⟩,⟨⟨(R Z481 u9 9),Z4258,(R (R (R Z7720 u25 25) u89 89) u116 116),(R Z481 u9 9)⟩,⟨(R u96 Z1650 96),Z5015,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2338,Z5642,Z2338,Z2338⟩,⟨Z3352,(R Z6796 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u13 Z676 13),Z4452,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5150,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2472 112),(R Z5973 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3572,(R Z7047 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R Z7259 u116 116),Z141⟩,⟨Z1148,Z4743,Z1148,Z1148⟩,⟨Z2083,Z5311,Z2083,Z2083⟩,⟨Z2965,(R (R (R Z6358 u25 25) u82 82) u89 89),Z2965,Z2965⟩⟩,⟨⟨(R Z326 u5 5),Z4114,(R Z7550 u82 82),(R Z326 u5 5)⟩,⟨(R Z1412 u89 89),Z4919,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2227,Z5467,Z2227,Z2227⟩,⟨(R (R (R Z3182 u30 30) u54 54) u61 61),Z6617,(R (R (R Z3182 u30 30) u54 54) u61 61),(R (R (R Z3182 u30 30) u54 54) u61 61)⟩⟩,⟨⟨Z512,Z4298,(R Z7748 u116 116),Z512⟩,⟨Z1730,Z5043,Z1730,Z1730⟩,⟨(R u48 Z2363 48),Z5692,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3412,Z6841,Z3412,Z3412⟩⟩,⟨⟨(R Z749 u31 31),Z4554,(R Z749 u31 31),(R Z749 u31 31)⟩,⟨(R Z1948 u54 54),Z5178,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2510 113),Z6033,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3644,(R Z7106 u61 61),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z182,Z3980,Z7323,Z182⟩,⟨(R u32 Z1212 32),Z4769,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2138,Z5354,Z2138,Z2138⟩,⟨(R u51 Z3004 51),(R (R Z6406 u25 25) u89 89),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z353,Z4170,Z7598,Z353⟩,⟨(R u96 Z1450 96),Z4937,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),Z5512,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3250,(R Z6708 u61 61),Z3250,Z3250⟩⟩,⟨⟨Z557,Z4348,(R Z7797 u116 116),Z557⟩,⟨(R u51 Z1782 51),Z5073,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2404 48),Z5796,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3452,(R Z6916 u61 61),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4594,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u118 Z1969 118),Z5208,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u51 Z2637 51),(R Z6113 u82 82),(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3679,(R Z7139 u116 116),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,(R Z7202 u82 82),Z35⟩,⟨Z991,Z4658,Z991,Z991⟩,⟨(R u119 Z2019 119),Z5242,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6183,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R Z269 u5 5),Z4032,Z7368,(R Z269 u5 5)⟩,⟨(R (R Z1329 u25 25) u30 30),Z4808,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨Z2178,Z5401,Z2178,Z2178⟩,⟨(R Z3051 u115 115),(R (R Z6523 u25 25) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z405,Z4226,(R (R Z7702 u25 25) u89 89),Z405⟩,⟨(R u32 Z1637 32),Z4982,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2292,Z5627,Z2292,Z2292⟩,⟨Z3326,Z6754,Z3326,Z3326⟩⟩,⟨⟨Z606,Z4422,Z606,Z606⟩,⟨Z1848,Z5115,Z1848,Z1848⟩,⟨(R u48 Z2458 48),Z5853,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3515,(R Z7003 u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3849,(R (R Z7240 u25 25) u89 89),(R u65 Z70 65)⟩,⟨(R Z1040 u116 116),Z4708,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u48 Z2050 48),Z5289,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2876 119),(R Z6237 u82 82),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z295,Z4072,(R (R (R Z7519 u25 25) u82 82) u89 89),Z295⟩,⟨Z1394,Z4904,Z1394,Z1394⟩,⟨Z2209,Z5435,Z2209,Z2209⟩,⟨Z3134,Z6570,Z3134,Z3134⟩⟩,⟨⟨Z489,Z4268,(R (R (R Z7731 u25 25) u61 61) u89 89),Z489⟩,⟨(R u96 Z1654 96),Z5020,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2345 u77 77),Z5646,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3375,Z6808,Z3375,Z3375⟩⟩,⟨⟨Z715,Z4466,Z715,Z715⟩,⟨Z1906,Z5155,Z1906,Z1906⟩,⟨(R u112 Z2476 112),(R (R Z5986 u25 25) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3614,(R Z7062 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z152,Z3878,(R Z7272 u116 116),Z152⟩,⟨(R u119 Z1181 119),Z4749,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5320,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2973,(R Z6366 u82 82),Z2973,Z2973⟩⟩,⟨⟨Z334,Z4126,(R (R Z7578 u25 25) u89 89),Z334⟩,⟨(R u32 Z1419 32),Z4923,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2231,Z5475,Z2231,Z2231⟩,⟨Z3191,Z6624,Z3191,Z3191⟩⟩,⟨⟨Z522,Z4314,(R (R Z7758 u61 61) u116 116),Z522⟩,⟨(R (R Z1737 u33 33) u50 50),Z5059,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z5763,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3424,(R Z6863 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z773 u77 77),Z4562,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1954,Z5184,Z1954,Z1954⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R Z6048 u82 82),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3656,(R (R Z7121 u25 25) u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z187,Z3988,(R (R Z7343 u25 25) u89 89),Z187⟩,⟨(R u32 Z1219 32),Z4775,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2146,Z5375,Z2146,Z2146⟩,⟨Z3009,Z6418,Z3009,Z3009⟩⟩,⟨⟨Z375,Z4182,Z7609,Z375⟩,⟨(R u96 Z1457 96),Z4946,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),Z5582,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u119 Z3255 119),Z6714,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z563 u67 67),Z4358,(R Z7821 u116 116),(R Z563 u67 67)⟩,⟨Z1796,Z5080,Z1796,Z1796⟩,⟨(R u48 Z2408 48),Z5806,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3458,(R Z6950 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z900,Z4604,Z900,Z900⟩,⟨Z1988,Z5214,Z1988,Z1988⟩,⟨Z2647,(R (R Z6125 u25 25) u89 89),Z2647,Z2647⟩,⟨Z3684,Z7150,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3703,(R Z7161 u116 116),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z941,Z4622,Z941,Z941⟩,⟨(R Z2002 u55 55),Z5225,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 Z2774 118),Z6134,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z192 u67 67),Z4000,(R (R Z7350 u25 25) u89 89),(R Z192 u67 67)⟩,⟨(R u96 Z1236 96),Z4780,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2162,Z5380,Z2162,Z2162⟩,⟨Z3028,(R (R Z6497 u25 25) u89 89),Z3028,Z3028⟩⟩,⟨⟨Z382,Z4196,(R Z7621 u116 116),Z382⟩,⟨(R u96 Z1558 96),Z4957,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2261 48),Z5597,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6732,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z587,Z4384,Z587,Z587⟩,⟨Z1818,Z5087,Z1818,Z1818⟩,⟨(R u112 Z2429 112),Z5821,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3467,(R (R Z6982 u25 25) u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R (R Z7209 u82 82) u116 116),(R u1 Z40 1)⟩,⟨Z1002,Z4678,Z1002,Z1002⟩,⟨Z2025,Z5251,Z2025,Z2025⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z6198,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z277,Z4050,(R Z7386 u116 116),Z277⟩,⟨(R (R Z1355 u82 82) u89 89),Z4860,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2183,Z5407,Z2183,Z2183⟩,⟨Z3078,(R (R (R Z6532 u25 25) u61 61) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z459,Z4236,(R (R Z7709 u25 25) u89 89),Z459⟩,⟨(R u96 Z1643 96),Z4993,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2316 u61 61),Z5633,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3335,(R (R Z6768 u25 25) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z617,Z4436,Z617,Z617⟩,⟨Z1866,Z5122,Z1866,Z1866⟩,⟨(R u48 Z2463 48),Z5879,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3528,(R Z7024 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R (R (R Z7247 u25 25) u61 61) u89 89),(R u1 Z99 1)⟩,⟨(R u21 Z1096 21),Z4733,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u112 Z2067 112),Z5300,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2933 113),Z6261,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,Z4090,(R (R Z7525 u82 82) u116 116),Z300⟩,⟨Z1405,Z4911,Z1405,Z1405⟩,⟨Z2217,Z5440,Z2217,Z2217⟩,⟨(R (R Z3155 u93 93) u117 117),Z6594,(R (R Z3155 u93 93) u117 117),(R (R Z3155 u93 93) u117 117)⟩⟩,⟨⟨Z504,Z4282,Z7738,Z504⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5030,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2350 48),Z5671,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3385,(R (R Z6830 u25 25) u89 89),Z3385,Z3385⟩⟩,⟨⟨(R Z720 u77 77),Z4486,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R Z1923 u117 117),Z5164,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u112 Z2481 112),(R Z6005 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3619,(R (R Z7096 u25 25) u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z163,Z3883,(R Z7291 u61 61),Z163⟩,⟨(R u119 Z1194 119),Z4759,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2128,Z5342,Z2128,Z2128⟩,⟨Z2993,(R (R Z6378 u82 82) u116 116),Z2993,Z2993⟩⟩,⟨⟨Z342,Z4150,(R (R Z7585 u25 25) u89 89),Z342⟩,⟨(R u32 Z1430 32),Z4930,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2236,Z5489,Z2236,Z2236⟩,⟨(R u118 Z3204 118),Z6646,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R Z538 u9 9),Z4332,(R Z7775 u61 61),(R Z538 u9 9)⟩,⟨Z1762,Z5066,Z1762,Z1762⟩,⟨(R u112 Z2388 112),Z5772,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3434,Z6893,Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4574,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1959,Z5194,Z1959,Z1959⟩,⟨(R u51 (R u49 Z2578 49) 51),Z6065,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3666,Z7130,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z7178,(R u65 Z23 65)⟩,⟨(R u51 Z955 51),Z4630,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u119 Z2009 119),Z5233,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u118 Z2778 118),(R Z6148 u116 116),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4014,Z7355,(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1244 96),Z4790,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2168,Z5384,Z2168,Z2168⟩,⟨Z3035,(R (R Z6504 u25 25) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z389,Z4204,(R (R (R Z7691 u25 25) u89 89) u116 116),Z389⟩,⟨(R u96 Z1603 96),Z4961,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2275 112),Z5616,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6741,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z593,Z4398,Z593,Z593⟩,⟨Z1834,Z5093,Z1834,Z1834⟩,⟨(R u112 Z2433 112),Z5833,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3493,(R (R (R Z6986 u25 25) u89 89) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R (R Z7216 u25 25) u89 89),(R u1 Z44 1)⟩,⟨Z1015,Z4690,Z1015,Z1015⟩,⟨(R u48 Z2038 48),Z5271,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2859,Z6206,Z2859,Z2859⟩⟩,⟨⟨Z286,Z4058,(R (R Z7495 u82 82) u116 116),Z286⟩,⟨Z1360,Z4864,Z1360,Z1360⟩,⟨Z2187,Z5416,Z2187,Z2187⟩,⟨Z3094,Z6541,Z3094,Z3094⟩⟩,⟨⟨Z476,Z4250,(R (R Z7715 u25 25) u89 89),Z476⟩,⟨(R u96 Z1647 96),Z5012,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2332,Z5638,Z2332,Z2332⟩,⟨Z3341,Z6777,Z3341,Z3341⟩⟩,⟨⟨(R u29 (R u13 Z634 13) 29),Z4446,(R u29 (R u13 Z634 13) 29),(R u29 (R u13 Z634 13) 29)⟩,⟨(R Z1870 u116 116),Z5131,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u48 Z2468 48),Z5958,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3543,(R (R Z7042 u25 25) u89 89),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,Z7254,(R u1 Z103 1)⟩,⟨(R u118 Z1137 118),Z4737,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2074 112),Z5305,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2958,(R Z6350 u82 82),Z2958,Z2958⟩⟩,⟨⟨Z320,Z4102,(R Z7537 u82 82),Z320⟩,⟨(R Z1409 u89 89),Z4915,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2224,Z5447,Z2224,Z2224⟩,⟨(R (R Z3179 u54 54) u61 61),Z6602,(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z509,Z4292,Z7745,Z509⟩,⟨Z1723,Z5040,Z1723,Z1723⟩,⟨(R u48 Z2360 48),Z5679,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,(R (R Z6836 u25 25) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u13 Z735 13),Z4502,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1931,Z5173,Z1931,Z1931⟩,⟨(R u112 Z2487 112),Z6022,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3637,(R Z7101 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z179,Z3974,(R (R Z7314 u82 82) u116 116),Z179⟩,⟨(R u32 Z1206 32),Z4763,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2134,Z5347,Z2134,Z2134⟩,⟨Z2997,(R Z6393 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R Z349 u67 67),Z4162,(R Z7591 u116 116),(R Z349 u67 67)⟩,⟨(R u96 Z1444 96),Z4934,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2240,Z5499,Z2240,Z2240⟩,⟨(R (R Z3236 u31 31) u55 55),(R Z6668 u116 116),(R (R Z3236 u31 31) u55 55),(R (R Z3236 u31 31) u55 55)⟩⟩,⟨⟨Z545,Z4342,(R Z7784 u116 116),Z545⟩,⟨(R u51 Z1771 51),Z5070,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨Z2401,Z5780,Z2401,Z2401⟩,⟨Z3445,(R (R Z6906 u25 25) u89 89),Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4586,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u118 Z1966 118),Z5201,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6078 u116 116),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3674,(R Z7136 u61 61),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,Z7185,(R u65 Z31 65)⟩,⟨(R (R Z988 u67 67) u115 115),Z4650,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u119 Z2015 119),Z5239,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6180 u82 82),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z263,Z4026,(R Z7361 u61 61),Z263⟩,⟨Z1321,Z4797,Z1321,Z1321⟩,⟨Z2172,Z5395,Z2172,Z2172⟩,⟨(R Z3046 u115 115),(R (R (R Z6510 u25 25) u89 89) u116 116),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z401,Z4218,(R (R Z7697 u25 25) u89 89),Z401⟩,⟨(R u96 Z1607 96),Z4972,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2285 112),Z5622,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3322,(R Z6750 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z600,Z4410,Z600,Z600⟩,⟨Z1844,Z5101,Z1844,Z1844⟩,⟨(R u112 Z2437 112),Z5845,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3509,(R Z7000 u61 61),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,Z7224,(R u65 Z65 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4698,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u48 Z2045 48),Z5279,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2866 u54 54),Z6221,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z292,Z4066,(R (R (R Z7514 u25 25) u82 82) u89 89),Z292⟩,⟨(R (R Z1381 u25 25) u31 31),Z4885,(R (R Z1381 u25 25) u31 31),(R (R Z1381 u25 25) u31 31)⟩,⟨Z2203,Z5431,Z2203,Z2203⟩,⟨(R Z3103 u116 116),Z6561,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z483 u9 9),Z4262,(R (R (R Z7721 u25 25) u89 89) u116 116),(R Z483 u9 9)⟩,⟨(R u96 Z1651 96),Z5016,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2342,Z5643,Z2342,Z2342⟩,⟨Z3359,(R Z6797 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u13 Z678 13),Z4454,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5151,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2473 112),(R Z5974 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3575,Z7050,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z146,Z3875,Z7262,Z146⟩,⟨(R u21 Z1160 21),Z4744,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2084,Z5314,Z2084,Z2084⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z6359 u25 25) u82 82) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z328,Z4118,(R (R Z7551 u61 61) u82 82),Z328⟩,⟨Z1413,Z4920,Z1413,Z1413⟩,⟨Z2228,Z5468,Z2228,Z2228⟩,⟨(R (R Z3184 u30 30) u54 54),Z6618,(R (R Z3184 u30 30) u54 54),(R (R Z3184 u30 30) u54 54)⟩⟩,⟨⟨Z517,Z4302,Z7752,Z517⟩,⟨(R (R Z1733 u33 33) u50 50),Z5052,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z5697,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3417,(R Z6842 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z768,Z4556,Z768,Z768⟩,⟨(R Z1950 u54 54),Z5179,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2518 113),Z6035,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3651,(R (R Z7118 u25 25) u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z184,Z3982,Z7325,Z184⟩,⟨(R u32 Z1215 32),Z4770,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2141,Z5356,Z2141,Z2141⟩,⟨Z3005,(R (R Z6407 u25 25) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z354,Z4172,(R Z7599 u116 116),Z354⟩,⟨(R u96 Z1451 96),Z4939,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),Z5543,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u119 Z3251 119),(R Z6710 u61 61),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z559 u67 67),Z4350,Z7800,(R Z559 u67 67)⟩,⟨(R u51 Z1784 51),Z5075,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2405 48),Z5797,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3454,(R (R Z6921 u25 25) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z894,Z4596,Z894,Z894⟩,⟨(R u118 Z1970 118),Z5209,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u51 Z2638 51),(R Z6114 u82 82),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3680,Z7142,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3760,(R (R (R Z7204 u25 25) u82 82) u89 89),(R u1 Z36 1)⟩,⟨Z992,Z4662,Z992,Z992⟩,⟨(R u119 Z2020 119),Z5244,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2821 119),(R (R Z6190 u25 25) u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z270 u5 5),Z4034,Z7370,(R Z270 u5 5)⟩,⟨(R (R Z1330 u25 25) u30 30),Z4816,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨Z2179,Z5402,Z2179,Z2179⟩,⟨Z3052,(R (R Z6525 u25 25) u89 89),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z434 65),Z4228,(R (R Z7703 u25 25) u89 89),(R u65 Z434 65)⟩,⟨(R u32 Z1638 32),Z4984,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2295,Z5628,Z2295,Z2295⟩,⟨Z3327,Z6757,Z3327,Z3327⟩⟩,⟨⟨Z611,Z4424,Z611,Z611⟩,⟨Z1851,Z5117,Z1851,Z1851⟩,⟨(R u48 Z2459 48),Z5854,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3517,Z7006,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R (R Z7241 u25 25) u89 89),(R u1 Z89 1)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4710,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u112 Z2058 112),Z5292,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2921 113),(R Z6238 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z296,Z4074,(R (R (R Z7520 u25 25) u82 82) u89 89),Z296⟩,⟨Z1395,Z4905,Z1395,Z1395⟩,⟨Z2210,Z5436,Z2210,Z2210⟩,⟨Z3137,Z6574,Z3137,Z3137⟩⟩,⟨⟨Z491,Z4274,(R (R (R Z7732 u25 25) u61 61) u89 89),Z491⟩,⟨(R u96 Z1655 96),Z5021,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2346 u77 77),Z5663,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3376,Z6809,Z3376,Z3376⟩⟩,⟨⟨Z716,Z4474,Z716,Z716⟩,⟨(R Z1918 u117 117),Z5156,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u112 Z2477 112),Z5992,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3615,(R Z7082 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z158,Z3879,(R Z7277 u61 61),Z158⟩,⟨(R u119 Z1184 119),Z4751,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5321,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R Z6369 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z335,Z4130,(R (R Z7579 u25 25) u89 89),Z335⟩,⟨(R u32 Z1420 32),Z4924,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2232,Z5476,Z2232,Z2232⟩,⟨(R u118 Z3192 118),(R Z6632 u116 116),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z531,Z4318,Z7766,Z531⟩,⟨Z1749,Z5060,Z1749,Z1749⟩,⟨(R u112 Z2378 112),Z5764,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3425,Z6867,Z3425,Z3425⟩⟩,⟨⟨(R Z774 u77 77),Z4564,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1955,Z5185,Z1955,Z1955⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6050,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3658,(R (R (R Z7122 u25 25) u89 89) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3990,(R (R Z7344 u25 25) u89 89),(R Z188 u67 67)⟩,⟨(R u32 Z1221 32),Z4776,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2156,Z5376,Z2156,Z2156⟩,⟨(R u51 Z3017 51),(R Z6425 u116 116),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z377,Z4186,(R Z7611 u61 61),Z377⟩,⟨(R u96 Z1458 96),Z4951,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),Z5589,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3260,(R Z6717 u82 82),Z3260,Z3260⟩⟩,⟨⟨(R Z564 u67 67),Z4366,Z7830,(R Z564 u67 67)⟩,⟨(R Z1812 u115 115),Z5081,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2409 48),Z5810,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3460,(R (R Z6953 u82 82) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4606,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1990,Z5215,Z1990,Z1990⟩,⟨Z2648,(R (R Z6126 u25 25) u89 89),Z2648,Z2648⟩,⟨Z3688,(R Z7152 u116 116),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3704,(R Z7174 u82 82),(R u65 Z20 65)⟩,⟨Z942,Z4624,Z942,Z942⟩,⟨Z2004,Z5226,Z2004,Z2004⟩,⟨(R u118 Z2775 118),Z6138,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u65 Z221 65),Z4002,(R (R Z7351 u25 25) u89 89),(R u65 Z221 65)⟩,⟨(R u96 Z1238 96),Z4782,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2164,Z5381,Z2164,Z2164⟩,⟨Z3029,(R (R Z6498 u25 25) u89 89),Z3029,Z3029⟩⟩,⟨⟨Z383,Z4198,(R (R Z7688 u25 25) u89 89),Z383⟩,⟨(R u96 Z1559 96),Z4958,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2269 112),Z5610,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6735,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z588,Z4386,Z588,Z588⟩,⟨Z1821,Z5089,Z1821,Z1821⟩,⟨(R u112 Z2430 112),Z5828,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3488,(R (R Z6983 u25 25) u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R Z7212 u82 82),(R u1 Z41 1)⟩,⟨Z1005,Z4680,Z1005,Z1005⟩,⟨Z2030,Z5253,Z2030,Z2030⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6201,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z281,Z4052,(R (R (R Z7490 u25 25) u82 82) u89 89),Z281⟩,⟨(R (R Z1357 u82 82) u89 89),Z4861,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2184,Z5411,Z2184,Z2184⟩,⟨Z3081,Z6533,Z3081,Z3081⟩⟩,⟨⟨Z471,Z4238,(R (R Z7710 u25 25) u89 89),Z471⟩,⟨(R u96 Z1644 96),Z4995,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2326,Z5634,Z2326,Z2326⟩,⟨Z3337,Z6769,Z3337,Z3337⟩⟩,⟨⟨(R u29 (R u13 Z621 13) 29),Z4438,(R u29 (R u13 Z621 13) 29),(R u29 (R u13 Z621 13) 29)⟩,⟨(R Z1867 u116 116),Z5126,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u48 Z2464 48),(R Z5951 u61 61),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3531,(R Z7025 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3862,Z7248,(R u1 Z100 1)⟩,⟨(R u21 Z1101 21),Z4734,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 Z2070 112),Z5301,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),Z6265,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z308,Z4094,(R Z7528 u82 82),Z308⟩,⟨Z1406,Z4912,Z1406,Z1406⟩,⟨Z2218,Z5442,Z2218,Z2218⟩,⟨(R (R Z3156 u93 93) u117 117),Z6596,(R (R Z3156 u93 93) u117 117),(R (R Z3156 u93 93) u117 117)⟩⟩,⟨⟨Z506,Z4286,Z7739,Z506⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5032,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2351 48),Z5672,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3392,(R (R Z6831 u25 25) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R Z721 u77 77),Z4490,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1924,Z5167,Z1924,Z1924⟩,⟨(R u112 Z2483 112),(R Z6006 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3620,Z7098,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z164,Z3884,(R (R (R Z7309 u25 25) u82 82) u89 89),Z164⟩,⟨(R Z1195 u85 85),Z4760,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2130,Z5343,Z2130,Z2130⟩,⟨Z2994,(R (R Z6380 u82 82) u116 116),Z2994,Z2994⟩⟩,⟨⟨Z346,Z4154,(R (R Z7586 u25 25) u89 89),Z346⟩,⟨(R u32 Z1431 32),Z4931,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2237,Z5493,Z2237,Z2237⟩,⟨Z3207,(R Z6649 u61 61),Z3207,Z3207⟩⟩,⟨⟨Z539,Z4334,(R Z7776 u116 116),Z539⟩,⟨Z1763,Z5067,Z1763,Z1763⟩,⟨(R u112 Z2389 112),Z5774,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3436,Z6894,Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4576,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u118 Z1960 118),Z5195,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u51 (R u49 Z2579 49) 51),Z6066,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3668,(R Z7131 u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,Z7180,(R u65 Z28 65)⟩,⟨Z967,Z4632,Z967,Z967⟩,⟨Z2010,Z5235,Z2010,Z2010⟩,⟨(R u118 Z2779 118),Z6158,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z247,Z4018,(R Z7356 u116 116),Z247⟩,⟨(R u96 Z1245 96),Z4791,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2169,Z5385,Z2169,Z2169⟩,⟨Z3037,(R (R Z6505 u25 25) u89 89),Z3037,Z3037⟩⟩,⟨⟨Z391,Z4206,(R (R Z7694 u25 25) u89 89),Z391⟩,⟨(R u96 Z1604 96),Z4965,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2279 112),Z5618,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3317,(R Z6742 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z594,Z4400,Z594,Z594⟩,⟨Z1837,Z5095,Z1837,Z1837⟩,⟨(R u112 Z2434 112),Z5835,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3495,(R (R Z6989 u25 25) u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,Z7217,(R u1 Z45 1)⟩,⟨Z1021,Z4692,Z1021,Z1021⟩,⟨(R u48 Z2039 48),Z5272,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2861 u54 54) u55 55),Z6207,(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨Z287,Z4060,(R Z7499 u82 82),Z287⟩,⟨Z1368,Z4865,Z1368,Z1368⟩,⟨Z2188,Z5418,Z2188,Z2188⟩,⟨(R Z3099 u116 116),Z6543,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z478,Z4254,(R (R Z7716 u25 25) u89 89),Z478⟩,⟨(R u96 Z1648 96),Z5013,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2333,Z5639,Z2333,Z2333⟩,⟨Z3343,(R Z6793 u82 82),Z3343,Z3343⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4448,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨Z1871,Z5133,Z1871,Z1871⟩,⟨(R u48 Z2469 48),Z5962,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3564,Z7044,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,Z7255,(R u1 Z104 1)⟩,⟨(R u118 Z1141 118),Z4738,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2076 112),Z5306,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2959,(R Z6351 u82 82),Z2959,Z2959⟩⟩,⟨⟨(R Z321 u5 5),Z4106,(R (R Z7545 u61 61) u82 82),(R Z321 u5 5)⟩,⟨(R Z1410 u89 89),Z4916,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2225,Z5449,Z2225,Z2225⟩,⟨(R (R (R Z3180 u30 30) u54 54) u61 61),(R Z6606 u116 116),(R (R (R Z3180 u30 30) u54 54) u61 61),(R (R (R Z3180 u30 30) u54 54) u61 61)⟩⟩,⟨⟨Z510,Z4294,Z7746,Z510⟩,⟨Z1725,Z5041,Z1725,Z1725⟩,⟨(R u48 Z2361 48),Z5682,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,(R (R Z6837 u25 25) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u13 Z737 13),Z4506,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R Z1945 u54 54),Z5174,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2508 113),Z6029,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3639,Z7104,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z180,Z3976,(R Z7318 u82 82),Z180⟩,⟨(R u32 Z1209 32),Z4765,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2135,Z5351,Z2135,Z2135⟩,⟨Z2998,(R Z6394 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R Z351 u67 67),Z4164,Z7594,(R Z351 u67 67)⟩,⟨(R u96 Z1445 96),Z4935,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2241,Z5502,Z2241,Z2241⟩,⟨(R u119 Z3248 119),(R (R Z6672 u61 61) u116 116),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z548,Z4344,(R Z7785 u116 116),Z548⟩,⟨(R u51 Z1773 51),Z5071,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2402 48),Z5784,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3446,Z6907,Z3446,Z3446⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4588,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u118 Z1967 118),Z5202,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u51 Z2634 51),Z6094,(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3675,Z7137,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,Z7186,(R u65 Z32 65)⟩,⟨Z989,Z4654,Z989,Z989⟩,⟨Z2016,Z5240,Z2016,Z2016⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6181,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z267,Z4028,Z7363,Z267⟩,⟨Z1327,Z4800,Z1327,Z1327⟩,⟨Z2176,Z5397,Z2176,Z2176⟩,⟨(R Z3047 u115 115),(R (R Z6521 u25 25) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z403,Z4220,(R (R Z7698 u25 25) u89 89),Z403⟩,⟨(R u96 Z1608 96),Z4979,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2286 112),Z5624,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3323,Z6751,Z3323,Z3323⟩⟩,⟨⟨Z601,Z4414,Z601,Z601⟩,⟨Z1845,Z5105,Z1845,Z1845⟩,⟨(R u48 Z2456 48),Z5848,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3510,Z7001,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R (R Z7238 u25 25) u89 89),(R u65 Z66 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4702,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u48 Z2047 48),Z5280,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6226,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z293,Z4068,(R (R (R Z7515 u25 25) u82 82) u89 89),Z293⟩,⟨(R (R Z1383 u25 25) u31 31),Z4886,(R (R Z1383 u25 25) u31 31),(R (R Z1383 u25 25) u31 31)⟩,⟨Z2204,Z5433,Z2204,Z2204⟩,⟨(R Z3104 u116 116),(R Z6566 u61 61),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z484 u9 9),Z4264,(R (R (R (R Z7722 u25 25) u61 61) u89 89) u116 116),(R Z484 u9 9)⟩,⟨(R u96 Z1652 96),Z5017,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2343 u77 77),Z5644,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3372,(R (R Z6800 u82 82) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z697 u30 30),Z4458,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5152,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2474 112),Z5977,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3579,(R (R Z7057 u25 25) u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z149,Z3876,Z7263,Z149⟩,⟨(R (R Z1173 u31 31) u55 55),Z4745,(R (R Z1173 u31 31) u55 55),(R (R Z1173 u31 31) u55 55)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5315,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6361 u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z329,Z4122,(R (R Z7555 u82 82) u116 116),Z329⟩,⟨(R u32 Z1414 32),Z4921,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2229,Z5472,Z2229,Z2229⟩,⟨(R u118 Z3189 118),Z6620,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z518,Z4306,(R Z7753 u61 61),Z518⟩,⟨(R (R Z1735 u33 33) u50 50),Z5057,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z5701,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3418,(R Z6850 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R Z771 u77 77),Z4558,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1951,Z5182,Z1951,Z1951⟩,⟨(R u113 Z2519 113),Z6037,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3652,(R (R Z7119 u25 25) u89 89),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z185,Z3984,(R Z7326 u116 116),Z185⟩,⟨(R u32 Z1216 32),Z4771,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2144,Z5357,Z2144,Z2144⟩,⟨Z3006,Z6414,Z3006,Z3006⟩⟩,⟨⟨Z366,Z4174,Z7602,Z366⟩,⟨(R u96 Z1452 96),Z4940,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),Z5548,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u119 Z3252 119),(R Z6712 u61 61),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z560 u67 67),Z4352,(R Z7805 u116 116),(R Z560 u67 67)⟩,⟨(R u51 Z1785 51),Z5078,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2406 48),Z5801,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3455,(R Z6946 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z895,Z4598,Z895,Z895⟩,⟨Z1972,Z5212,Z1972,Z1972⟩,⟨Z2645,(R Z6115 u82 82),Z2645,Z2645⟩,⟨Z3682,Z7143,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3761,(R Z7205 u82 82),(R u1 Z37 1)⟩,⟨Z993,Z4666,Z993,Z993⟩,⟨Z2021,Z5245,Z2021,Z2021⟩,⟨(R u119 Z2822 119),Z6193,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z272 u5 5),Z4038,Z7380,(R Z272 u5 5)⟩,⟨(R Z1333 u30 30),Z4829,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2180,Z5403,Z2180,Z2180⟩,⟨Z3054,(R (R Z6526 u25 25) u89 89),Z3054,Z3054⟩⟩,⟨⟨(R u65 Z441 65),Z4230,(R (R (R Z7704 u25 25) u61 61) u89 89),(R u65 Z441 65)⟩,⟨(R u32 Z1639 32),Z4985,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u13 Z2304 13),Z5629,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3328,(R Z6758 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z612,Z4430,Z612,Z612⟩,⟨Z1853,Z5118,Z1853,Z1853⟩,⟨(R u48 Z2460 48),Z5855,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3521,Z7009,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R (R (R Z7242 u25 25) u89 89) u116 116),(R u1 Z90 1)⟩,⟨(R u29 (R u21 Z1044 21) 29),Z4714,(R u29 (R u21 Z1044 21) 29),(R u29 (R u21 Z1044 21) 29)⟩,⟨(R u112 Z2061 112),Z5293,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),Z6241,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z297,Z4082,(R (R (R (R Z7521 u25 25) u61 61) u82 82) u89 89),Z297⟩,⟨Z1396,Z4906,Z1396,Z1396⟩,⟨Z2211,Z5437,Z2211,Z2211⟩,⟨Z3143,(R Z6578 u116 116),Z3143,Z3143⟩⟩,⟨⟨Z497,Z4276,Z7733,Z497⟩,⟨(R u96 Z1656 96),Z5022,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2347 u77 77),Z5665,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3378,(R Z6812 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z717,Z4476,Z717,Z717⟩,⟨Z1919,Z5158,Z1919,Z1919⟩,⟨(R u112 Z2478 112),Z5994,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3616,(R (R (R Z7084 u25 25) u82 82) u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,Z3880,(R Z7280 u116 116),Z159⟩,⟨Z1191,Z4752,Z1191,Z1191⟩,⟨Z2110,Z5326,Z2110,Z2110⟩,⟨Z2985,(R Z6370 u82 82),Z2985,Z2985⟩⟩,⟨⟨Z336,Z4134,(R (R Z7580 u25 25) u89 89),Z336⟩,⟨(R u32 Z1424 32),Z4927,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2233,Z5480,Z2233,Z2233⟩,⟨(R u118 Z3193 118),Z6641,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z533 u9 9),Z4320,(R Z7768 u61 61),(R Z533 u9 9)⟩,⟨Z1759,Z5063,Z1759,Z1759⟩,⟨(R u112 Z2385 112),Z5768,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3427,(R Z6872 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z775,Z4566,Z775,Z775⟩,⟨(R u118 Z1956 118),Z5186,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z6058 u25 25) u89 89),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3660,(R (R Z7125 u25 25) u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3992,(R (R Z7345 u25 25) u89 89),(R Z189 u67 67)⟩,⟨(R u96 Z1229 96),Z4777,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2158,Z5377,Z2158,Z2158⟩,⟨Z3018,(R Z6426 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z378,Z4190,Z7615,Z378⟩,⟨Z1463,Z4953,Z1463,Z1463⟩,⟨(R u48 Z2255 48),Z5590,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6718,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z565,Z4370,(R Z7840 u116 116),Z565⟩,⟨(R (R Z1814 u67 67) u115 115),Z5082,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2410 48),Z5818,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3463,(R (R Z6960 u25 25) u89 89),Z3463,Z3463⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4610,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1998 u55 55),Z5216,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u118 Z2771 118),Z6129,(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3697,Z7155,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3706,Z7175,(R u65 Z21 65)⟩,⟨(R u51 Z943 51),Z4626,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u119 Z2006 119),Z5228,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u118 Z2776 118),Z6142,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u65 Z227 65),Z4010,(R (R (R Z7352 u25 25) u61 61) u89 89),(R u65 Z227 65)⟩,⟨(R u96 Z1241 96),Z4786,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2166,Z5382,Z2166,Z2166⟩,⟨Z3031,(R (R Z6501 u25 25) u89 89),Z3031,Z3031⟩⟩,⟨⟨Z385,Z4200,(R (R Z7689 u25 25) u89 89),Z385⟩,⟨(R u96 Z1560 96),Z4959,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2273 112),Z5611,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6737 u25 25) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z590,Z4390,Z590,Z590⟩,⟨Z1822,Z5090,Z1822,Z1822⟩,⟨(R u112 Z2431 112),Z5829,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3489,(R (R Z6984 u25 25) u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R Z7213 u82 82),(R u1 Z42 1)⟩,⟨Z1010,Z4682,Z1010,Z1010⟩,⟨(R u48 Z2032 48),Z5269,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6202,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z282,Z4054,(R Z7491 u82 82),Z282⟩,⟨(R (R Z1358 u82 82) u89 89),Z4862,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2185,Z5412,Z2185,Z2185⟩,⟨Z3082,Z6536,Z3082,Z3082⟩⟩,⟨⟨Z472,Z4242,(R (R (R Z7711 u25 25) u61 61) u89 89),Z472⟩,⟨(R u96 Z1645 96),Z4997,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2327,Z5635,Z2327,Z2327⟩,⟨Z3339,Z6770,Z3339,Z3339⟩⟩,⟨⟨(R u13 Z622 13),Z4442,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R Z1868 u116 116),Z5128,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u48 Z2465 48),Z5954,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3533,Z7034,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,Z7250,(R u1 Z101 1)⟩,⟨Z1107,Z4735,Z1107,Z1107⟩,⟨(R u112 Z2071 112),Z5303,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2942 u89 89),(R Z6272 u116 116),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z309,Z4096,(R Z7531 u82 82),Z309⟩,⟨(R Z1407 u89 89),Z4913,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2219,Z5444,Z2219,Z2219⟩,⟨(R (R Z3157 u93 93) u117 117),(R Z6600 u61 61),(R (R Z3157 u93 93) u117 117),(R (R Z3157 u93 93) u117 117)⟩⟩,⟨⟨Z507,Z4288,Z7741,Z507⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5036,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2352 48),Z5673,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,(R (R Z6832 u25 25) u89 89),Z3393,Z3393⟩⟩,⟨⟨Z723,Z4494,Z723,Z723⟩,⟨Z1925,Z5168,Z1925,Z1925⟩,⟨(R u112 Z2484 112),(R Z6008 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3632,Z7099,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z165,Z3885,(R Z7311 u82 82),Z165⟩,⟨Z1201,Z4761,Z1201,Z1201⟩,⟨Z2131,Z5345,Z2131,Z2131⟩,⟨Z2995,(R Z6390 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R Z347 u67 67),Z4156,(R (R (R Z7587 u25 25) u61 61) u89 89),(R Z347 u67 67)⟩,⟨(R u32 Z1432 32),Z4932,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2238,Z5494,Z2238,Z2238⟩,⟨(R (R (R Z3233 u31 31) u55 55) u61 61),(R Z6662 u116 116),(R (R (R Z3233 u31 31) u55 55) u61 61),(R (R (R Z3233 u31 31) u55 55) u61 61)⟩⟩,⟨⟨Z541,Z4336,Z7779,Z541⟩,⟨Z1765,Z5068,Z1765,Z1765⟩,⟨(R u112 Z2390 112),Z5775,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3437,Z6898,Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4578,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u118 Z1962 118),Z5196,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6070,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3670,Z7134,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,Z7181,(R u65 Z29 65)⟩,⟨(R (R Z985 u67 67) u115 115),Z4634,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u119 Z2013 119),Z5237,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u118 Z2780 118),Z6162,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z261,Z4022,Z7359,Z261⟩,⟨(R u96 Z1247 96),Z4792,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2170,Z5389,Z2170,Z2170⟩,⟨Z3038,(R (R Z6506 u25 25) u89 89),Z3038,Z3038⟩⟩,⟨⟨Z392,Z4214,(R (R Z7695 u25 25) u89 89),Z392⟩,⟨(R u96 Z1605 96),Z4969,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2280 112),Z5619,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3319,Z6746,Z3319,Z3319⟩⟩,⟨⟨Z595,Z4402,Z595,Z595⟩,⟨Z1840,Z5096,Z1840,Z1840⟩,⟨(R u112 Z2435 112),Z5839,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3496,(R (R Z6990 u25 25) u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,Z7220,(R u65 Z62 65)⟩,⟨Z1023,Z4694,Z1023,Z1023⟩,⟨(R u48 Z2041 48),Z5273,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z6210 u116 116),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z288,Z4062,(R (R (R Z7512 u25 25) u82 82) u89 89),Z288⟩,⟨Z1370,Z4869,Z1370,Z1370⟩,⟨Z2189,Z5421,Z2189,Z2189⟩,⟨(R Z3100 u116 116),(R Z6548 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z480 u9 9),Z4256,(R (R (R Z7717 u25 25) u61 61) u89 89),(R Z480 u9 9)⟩,⟨(R u96 Z1649 96),Z5014,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2335,Z5640,Z2335,Z2335⟩,⟨Z3351,(R (R (R Z6795 u25 25) u82 82) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z671,Z4450,Z671,Z671⟩,⟨Z1873,Z5149,Z1873,Z1873⟩,⟨(R u48 Z2471 48),Z5963,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3566,Z7046,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z113,Z3873,(R Z7256 u61 61),Z113⟩,⟨(R (R Z1142 u82 82) u85 85),Z4741,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2079,Z5307,Z2079,Z2079⟩,⟨Z2962,(R (R (R Z6357 u25 25) u82 82) u89 89),Z2962,Z2962⟩⟩,⟨⟨(R Z322 u5 5),Z4110,(R Z7549 u82 82),(R Z322 u5 5)⟩,⟨Z1411,Z4917,Z1411,Z1411⟩,⟨Z2226,Z5466,Z2226,Z2226⟩,⟨(R (R Z3181 u30 30) u61 61),(R Z6608 u116 116),(R (R Z3181 u30 30) u61 61),(R (R Z3181 u30 30) u61 61)⟩⟩,⟨⟨Z511,Z4296,(R Z7747 u61 61),Z511⟩,⟨Z1727,Z5042,Z1727,Z1727⟩,⟨(R u48 Z2362 48),Z5690,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,(R (R (R Z6838 u25 25) u61 61) u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u13 Z739 13),Z4510,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1946,Z5177,Z1946,Z1946⟩,⟨(R u113 Z2509 113),Z6030,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3641,Z7105,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z181,Z3978,(R (R Z7321 u25 25) u89 89),Z181⟩,⟨(R u32 Z1210 32),Z4768,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2136,Z5353,Z2136,Z2136⟩,⟨Z2999,(R (R Z6405 u25 25) u89 89),Z2999,Z2999⟩⟩,⟨⟨(R Z352 u67 67),Z4166,Z7595,(R Z352 u67 67)⟩,⟨(R u96 Z1446 96),Z4936,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,Z5511,Z2242,Z2242⟩,⟨Z3249,Z6702,Z3249,Z3249⟩⟩,⟨⟨Z550,Z4346,Z7794,Z550⟩,⟨(R u51 Z1775 51),Z5072,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2403 48),Z5786,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3451,Z6914,Z3451,Z3451⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4590,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1968,Z5203,Z1968,Z1968⟩,⟨(R u51 Z2636 51),Z6102,(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3677,Z7138,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3758,(R Z7187 u61 61),(R (R u65 Z34 65) u67 67)⟩,⟨Z990,Z4656,Z990,Z990⟩,⟨(R u119 Z2017 119),Z5241,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6182,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R Z268 u5 5),Z4030,(R Z7364 u116 116),(R Z268 u5 5)⟩,⟨(R (R Z1328 u25 25) u30 30),Z4807,(R (R Z1328 u25 25) u30 30),(R (R Z1328 u25 25) u30 30)⟩,⟨Z2177,Z5398,Z2177,Z2177⟩,⟨(R Z3049 u115 115),(R (R Z6522 u25 25) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z404,Z4222,(R (R (R Z7699 u25 25) u89 89) u116 116),Z404⟩,⟨(R u32 Z1636 32),Z4981,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2287 112),Z5625,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3325,(R (R Z6753 u25 25) u89 89),Z3325,Z3325⟩⟩,⟨⟨Z605,Z4418,Z605,Z605⟩,⟨Z1846,Z5110,Z1846,Z1846⟩,⟨(R u48 Z2457 48),Z5850,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3514,Z7002,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3848,(R (R Z7239 u25 25) u89 89),(R u65 Z68 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4706,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u48 Z2048 48),Z5288,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z6230 u61 61),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z294,Z4070,(R (R (R (R Z7516 u25 25) u82 82) u89 89) u116 116),Z294⟩,⟨(R Z1385 u31 31),Z4899,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2205,Z5434,Z2205,Z2205⟩,⟨Z3132,Z6569,Z3132,Z3132⟩⟩,⟨⟨Z486,Z4266,(R (R Z7730 u25 25) u89 89),Z486⟩,⟨(R u96 Z1653 96),Z5019,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2344 u77 77),Z5645,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3373,(R (R Z6807 u25 25) u89 89),Z3373,Z3373⟩⟩,⟨⟨Z714,Z4462,Z714,Z714⟩,⟨Z1899,Z5153,Z1899,Z1899⟩,⟨(R u112 Z2475 112),Z5978,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3613,Z7060,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z150,Z3877,Z7269,Z150⟩,⟨Z1180,Z4746,Z1180,Z1180⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5318,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6365 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z330,Z4124,(R (R Z7565 u61 61) u82 82),Z330⟩,⟨(R u32 Z1418 32),Z4922,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2230,Z5474,Z2230,Z2230⟩,⟨Z3190,Z6622,Z3190,Z3190⟩⟩,⟨⟨Z519,Z4310,(R Z7756 u116 116),Z519⟩,⟨(R (R Z1736 u33 33) u50 50),Z5058,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z5761,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3420,Z6854,Z3420,Z3420⟩⟩,⟨⟨(R Z772 u77 77),Z4560,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u118 Z1953 118),Z5183,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2520 113),(R Z6046 u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3654,(R (R Z7120 u25 25) u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z186,Z3986,Z7330,Z186⟩,⟨(R u32 Z1218 32),Z4774,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2145,Z5374,Z2145,Z2145⟩,⟨(R u51 Z3008 51),Z6417,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z374,Z4178,Z7603,Z374⟩,⟨(R u96 Z1456 96),Z4945,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),Z5554,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u119 Z3254 119),Z6713,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z562 u67 67),Z4354,(R Z7820 u116 116),(R Z562 u67 67)⟩,⟨(R Z1787 u33 33),Z5079,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2407 48),Z5802,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3456,(R (R (R Z6948 u25 25) u82 82) u89 89),Z3456,Z3456⟩⟩,⟨⟨Z897,Z4602,Z897,Z897⟩,⟨Z1977,Z5213,Z1977,Z1977⟩,⟨Z2646,Z6118,Z2646,Z2646⟩,⟨Z3683,Z7145,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3762,(R Z7207 u82 82),(R u1 Z38 1)⟩,⟨Z999,Z4670,Z999,Z999⟩,⟨(R u119 Z2022 119),Z5248,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2823 119),Z6194,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z275,Z4042,Z7381,Z275⟩,⟨Z1352,Z4831,Z1352,Z1352⟩,⟨Z2181,Z5404,Z2181,Z2181⟩,⟨Z3075,(R (R (R Z6529 u25 25) u61 61) u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z447 65),Z4232,(R (R Z7705 u25 25) u89 89),(R u65 Z447 65)⟩,⟨(R u32 Z1640 32),Z4986,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u13 Z2310 13),Z5630,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3331,(R Z6765 u82 82),Z3331,Z3331⟩⟩,⟨⟨Z614,Z4432,Z614,Z614⟩,⟨Z1859,Z5120,Z1859,Z1859⟩,⟨(R u48 Z2461 48),Z5858,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3524,Z7013,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R (R Z7245 u25 25) u89 89),(R u1 Z91 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4722,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2064 112),Z5296,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),(R (R Z6250 u25 25) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z298,Z4084,(R Z7522 u82 82),Z298⟩,⟨Z1403,Z4907,Z1403,Z1403⟩,⟨Z2212,Z5438,Z2212,Z2212⟩,⟨(R Z3152 u117 117),(R Z6580 u116 116),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z498,Z4278,Z7734,Z498⟩,⟨(R u96 Z1658 96),Z5028,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2348,Z5666,Z2348,Z2348⟩,⟨Z3380,Z6816,Z3380,Z3380⟩⟩,⟨⟨(R Z718 u77 77),Z4478,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R Z1920 u117 117),Z5159,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u112 Z2479 112),Z5996,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3617,(R (R Z7089 u82 82) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z160,Z3881,(R (R Z7282 u61 61) u116 116),Z160⟩,⟨(R u119 Z1192 119),Z4754,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2121,Z5331,Z2121,Z2121⟩,⟨Z2986,(R Z6373 u82 82),Z2986,Z2986⟩⟩,⟨⟨Z340,Z4138,(R (R Z7581 u25 25) u89 89),Z340⟩,⟨(R u32 Z1425 32),Z4928,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2234,Z5483,Z2234,Z2234⟩,⟨(R u118 Z3201 118),Z6642,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z534 u9 9),Z4322,Z7769,(R Z534 u9 9)⟩,⟨Z1760,Z5064,Z1760,Z1760⟩,⟨(R u112 Z2386 112),Z5770,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3432,(R (R Z6890 u25 25) u89 89),Z3432,Z3432⟩⟩,⟨⟨Z777,Z4568,Z777,Z777⟩,⟨Z1957,Z5188,Z1957,Z1957⟩,⟨(R u113 Z2556 113),Z6061,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3661,(R (R Z7126 u25 25) u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3994,(R (R Z7346 u25 25) u89 89),(R Z190 u67 67)⟩,⟨(R u96 Z1232 96),Z4778,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2159,Z5378,Z2159,Z2159⟩,⟨(R u51 Z3019 51),Z6440,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z379,Z4192,Z7616,Z379⟩,⟨(R u96 Z1556 96),Z4954,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),Z5592,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6720 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z567,Z4374,Z567,Z567⟩,⟨(R (R Z1815 u67 67) u115 115),Z5083,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2411 48),Z5819,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3464,(R Z6965 u116 116),Z3464,Z3464⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4614,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1999,Z5217,Z1999,Z1999⟩,⟨(R u118 Z2772 118),Z6130,(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3699,Z7156,Z3699,Z3699⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34429 ok34429)
