import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s12137 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 14027399365) (lf 139105067163867) (lf 17314168838)) (node (lf 79724190736521) (lf 16174948497) (lf 3424585) (lf 79724190736521)) (node (lf 828759099802157192) (lf 16711884953) (lf 8855247889082935050268) (lf 828759099802157192)) (node (lf 12416639145) (lf 16242262244) (lf 7231799294908138962958) (lf 12416639145))) (node (node (lf 40133852274697) (lf 1053955576194228362) (lf 3227907) (lf 40133852274697)) (node (lf 47832447049751) (lf 1089990970819895442) (lf 3391835) (lf 47832447049751)) (node (lf 15906349229) (lf 6241869901) (lf 9297969755648862617644) (lf 15906349229)) (node (lf 12685107373) (lf 68727060930605) (lf 115458251046926) (lf 12685107373))) (node (node (lf 5033287691) (lf 130305886871693) (lf 3293461) (lf 5033287691)) (node (lf 1288081174635470870) (lf 1540282755513507862) (lf 3178869) (lf 1288081174635470870)) (node (lf 11879702697) (lf 1826911) (lf 9150539935839179931724) (lf 11879702697)) (node (lf 12819226783) (lf 16175169744) (lf 134154512400466) (lf 12819226783))) (node (node (lf 7527046286980775231620) (lf 5436465169) (lf 3326245) (lf 7527046286980775231620)) (node (lf 810742502202318980) (lf 8120901719) (lf 6641602564839673528336) (lf 810742502202318980)) (node (lf 134702591025317) (lf 17114587343) (lf 115457848393736) (lf 134702591025317)) (node (lf 117111747322053) (lf 9298262528114529304756) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 9799024772) (lf 972891882211803272) (lf 139105067245789) (lf 9799024772)) (node (lf 14161207443) (lf 185823237144659) (lf 3244363) (lf 14161207443)) (node (lf 128655344124076) (lf 12765696389844770185298) (lf 6641602578033813061672) (lf 128655344124076)) (node (lf 12416622745) (lf 16443547845) (lf 111060204470286) (lf 12416622745))) (node (node (lf 110512261111941) (lf 59928551710789) (lf 3326211) (lf 110512261111941)) (node (lf 963870386419859607) (lf 5704933445) (lf 3375457) (lf 963870386419859607)) (node (lf 8707709976289488437388) (lf 6241820701) (lf 8043699249423435006004) (lf 8707709976289488437388)) (node (lf 16980091061) (lf 9298240007368016167116) (lf 1228822) (lf 16980091061))) (node (node (lf 1171595) (lf 8707854109071898083468) (lf 3391773) (lf 1171595)) (node (lf 122056462221454) (lf 14564384919) (lf 3424633) (lf 122056462221454)) (node (lf 11879686289) (lf 6376087583) (lf 78074452492296) (lf 11879686289)) (node (lf 1564857) (lf 16846332147) (lf 137455329034356) (lf 1564857))) (node (node (lf 81605370723237347941498886) (lf 7583965257) (lf 3326259) (lf 81605370723237347941498886)) (node (lf 1026919682631049348) (lf 5973385241) (lf 6641602569237720039448) (lf 1026919682631049348)) (node (lf 134152768102564) (lf 761945) (lf 7231763265011608305676) (lf 134152768102564)) (node (lf 954875284611965060) (lf 139654621479094) (lf 954875284611965060) (lf 954875284611965060)))) (node (node (node (lf 11074117765) (lf 1486237360290627659) (lf 139104664527037) (lf 11074117765)) (node (lf 5704687641) (lf 118211795902611) (lf 3227987) (lf 5704687641)) (node (lf 1417261) (lf 138003542139083) (lf 7379508371979579588652) (lf 1417261)) (node (lf 16711622809) (lf 16846266603) (lf 137448483930126) (lf 16711622809))) (node (node (lf 110512261243017) (lf 114912724082885) (lf 3514795) (lf 110512261243017)) (node (lf 10330573028832560988168) (lf 121510330785989) (lf 3490145) (lf 10330573028832560988168)) (node (lf 1564847) (lf 16980353243) (lf 8855364995867386429492) (lf 1564847)) (node (lf 4228341791) (lf 9298226494919463764140) (lf 111063828348996) (lf 4228341791))) (node (node (lf 15944059559947) (lf 14966972619) (lf 3359007) (lf 15944059559947)) (node (lf 1351717) (lf 122609976631447) (lf 3219847) (lf 1351717)) (node (lf 20535754804) (lf 8523603999) (lf 1114120) (lf 20535754804)) (node (lf 1515697) (lf 16846315731) (lf 134153975529546) (lf 1515697))) (node (node (lf 927828394321764490) (lf 14027448521) (lf 3522881) (lf 927828394321764490)) (node (lf 1491112) (lf 14564384981) (lf 7822230218754297856024) (lf 1491112)) (node (lf 1515703) (lf 1827025) (lf 115458116829196) (lf 1515703)) (node (lf 14430101705) (lf 206716306915384) (lf 14430101705) (lf 14430101705)))) (node (node (node (lf 1006706695) (lf 120410416455883) (lf 1139544861982818492) (lf 1006706695)) (node (lf 1237015) (lf 133605361344659) (lf 3359063) (lf 1237015)) (node (lf 12684992677) (lf 9224371956933029675210) (lf 7896017206044386557996) (lf 12684992677)) (node (lf 16845889723) (lf 2056427) (lf 7748515294555805351950) (lf 16845889723))) (node (node (lf 900812294652559497) (lf 130305886871749) (lf 3244303) (lf 900812294652559497)) (node (lf 118759605084296) (lf 1098999269854716100) (lf 3375473) (lf 118759605084296)) (node (lf 7583703087) (lf 14832803997) (lf 9298113875234985246772) (lf 7583703087)) (node (lf 12819325103) (lf 1974385) (lf 1654858) (lf 12819325103))) (node (node (lf 95118293082253) (lf 1712209) (lf 3522847) (lf 95118293082253)) (node (lf 125905692598437) (lf 1761431) (lf 3383707) (lf 125905692598437)) (node (lf 434213) (lf 14967070879) (lf 8707745983091911983112) (lf 434213)) (node (lf 1459212463857270853) (lf 139104664576213) (lf 1459212463857270853) (lf 1459212463857270853))) (node (node (lf 26939175854093) (lf 16174948557) (lf 3227973) (lf 26939175854093)) (node (lf 12416524453) (lf 16711885013) (lf 6641602571436743295004) (lf 12416524453)) (node (lf 3825541145) (lf 122060556402896) (lf 111060070252556) (lf 3825541145)) (node (lf 1646665) (lf 2056315) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 1138821) (lf 14564270277) (lf 9298289549712696230074) (lf 1138821)) (node (lf 936845489248256140) (lf 1728595) (lf 3457353) (lf 936845489248256140)) (node (lf 12550791341) (lf 1794139) (lf 9297969746852769595420) (lf 12550791341)) (node (lf 12416639129) (lf 16443613413) (lf 7453160223793056235534) (lf 12416639129))) (node (node (lf 9740061028098951421958) (lf 1053962173263995018) (lf 3260675) (lf 9740061028098951421958)) (node (lf 118208171548823) (lf 1089990970954113170) (lf 3490139) (lf 118208171548823)) (node (lf 15906218125) (lf 6241869853) (lf 9371756731943835041836) (lf 15906218125)) (node (lf 12685107357) (lf 62129722466349) (lf 129751902421006) (lf 12685107357))) (node (node (lf 9597722763) (lf 8707854109071898132676) (lf 3326229) (lf 9597722763)) (node (lf 1288081174635470862) (lf 14564384979) (lf 3277173) (lf 1288081174635470862)) (node (lf 11879702673) (lf 6376087639) (lf 76974940848136) (lf 11879702673)) (node (lf 17114325167) (lf 16174940336) (lf 1933420) (lf 17114325167))) (node (node (lf 1171471) (lf 5436448841) (lf 3162419) (lf 1171471)) (node (lf 1026919682631073957) (lf 5973401625) (lf 7527082309176361648144) (lf 1026919682631073957)) (node (lf 134702859460773) (lf 14966972575) (lf 129751499767816) (lf 134702859460773)) (node (lf 125907840344261) (lf 17114800343) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 9463472261) (lf 1663051) (lf 139105067245757) (lf 9463472261)) (node (lf 14094090387) (lf 185823505580115) (lf 3342667) (lf 14094090387)) (node (lf 128654538801290) (lf 12765696389844770185290) (lf 6641611587432091074604) (lf 128654538801290)) (node (lf 16711622837) (lf 16443547813) (lf 1163278) (lf 16711622837))) (node (node (lf 92919001391241) (lf 42336231399437) (lf 3350935) (lf 92919001391241)) (node (lf 963870386419851410) (lf 7852433491) (lf 3408225) (lf 963870386419851410)) (node (lf 1433647) (lf 6241755165) (lf 8855355988668131672116) (lf 1433647)) (node (lf 12684992669) (lf 9298240007368016167084) (lf 134150485868566) (lf 12684992669))) (node (node (lf 13624270987) (lf 1695823) (lf 3440925) (lf 13624270987)) (node (lf 122058542669974) (lf 14564384919) (lf 3449251) (lf 122058542669974)) (node (lf 16174686381) (lf 6376054863) (lf 82472499068936) (lf 16174686381)) (node (lf 1564849) (lf 16443662547) (lf 111063828348996) (lf 1564849))) (node (node (lf 113810124972175) (lf 5436416017) (lf 3522875) (lf 113810124972175)) (node (lf 12282355881) (lf 8120901705) (lf 7822194189957278826520) (lf 12282355881)) (node (lf 134153036538020) (lf 1585318752055656528) (lf 78074720927756) (lf 134153036538020)) (node (lf 1026932878649892996) (lf 139654218825910) (lf 1026932878649892996) (lf 1026932878649892996)))) (node (node (node (lf 13221601413) (lf 1486230763086635018) (lf 1139548161054703836) (lf 13221601413)) (node (lf 5704687645) (lf 120410819158163) (lf 3277139) (lf 5704687645)) (node (lf 59926403915789) (lf 138003676356819) (lf 7527082324569524437036) (lf 59926403915789)) (node (lf 1531963) (lf 15906726091) (lf 90169483231246) (lf 1531963))) (node (node (lf 756688309946753156) (lf 130306155323595) (lf 3547567) (lf 756688309946753156)) (node (lf 101165338640520) (lf 134704470319301) (lf 3514795) (lf 101165338640520)) (node (lf 1433743) (lf 14832853149) (lf 9298086853637220974644) (lf 1433743)) (node (lf 8523341883) (lf 9298240007367613317292) (lf 115461874925636) (lf 8523341883))) (node (node (lf 42333143965709) (lf 13893197967) (lf 3408159) (lf 42333143965709)) (node (lf 160532187643941) (lf 1761491) (lf 3244411) (lf 160532187643941)) (node (lf 20535787572) (lf 14967070935) (lf 134149546344456) (lf 20535787572)) (node (lf 104466222612656) (lf 2007157) (lf 104466222612656) (lf 104466222612656))) (node (node (lf 927837190414786698) (lf 16174948559) (lf 3547567) (lf 927837190414786698)) (node (lf 1491118) (lf 14564384969) (lf 8855247886883911794712) (lf 1491118)) (node (lf 12819292311) (lf 1810649) (lf 1146892) (lf 12819292311)) (node (lf 1687752) (lf 1693419988130136120) (lf 1687752) (lf 1687752)))) (node (node (node (lf 1543577607) (lf 129207314784459) (lf 1720444884831944766) (lf 1543577607)) (node (lf 47830836387863) (lf 1089990970954121427) (lf 3424599) (lf 47830836387863)) (node (lf 11611185293) (lf 1126021967399051474) (lf 8043591158634331406380) (lf 11611185293)) (node (lf 137451705696443) (lf 1925323) (lf 107761669537806) (lf 137451705696443))) (node (node (lf 1138699) (lf 112713566560397) (lf 3408145) (lf 1138699)) (node (lf 1279072875734867980) (lf 1761367) (lf 3457393) (lf 1279072875734867980)) (node (lf 3288670225) (lf 16980353229) (lf 8855419039062914973748) (lf 3288670225)) (node (lf 12819292335) (lf 7584194641) (lf 129755928952906) (lf 12819292335))) (node (node (lf 6346382602072256233604) (lf 5436465229) (lf 3178789) (lf 6346382602072256233604)) (node (lf 125906229469349) (lf 1777753) (lf 3408255) (lf 125906229469349)) (node (lf 7852171301) (lf 14967038159) (lf 9002893888271801679880) (lf 7852171301)) (node (lf 178125984563269) (lf 139104933028053) (lf 178125984563269) (lf 178125984563269))) (node (node (lf 10035389090457605750796) (lf 14027432081) (lf 3260741) (lf 10035389090457605750796)) (node (lf 11342749833) (lf 14564368537) (lf 7822194192156302082076) (lf 11342749833)) (node (lf 8120639529) (lf 1925349) (lf 115458116829196) (lf 8120639529)) (node (lf 12101460473106039078920) (lf 69827243499579) (lf 12101460473106039078920) (lf 12101460473106039078920))))) (node (node (node (node (lf 1204357) (lf 13490495625) (lf 2072701) (lf 1204357)) (node (lf 936845489248256136) (lf 50033618231379) (lf 3539273) (lf 936845489248256136)) (node (lf 11745468555) (lf 52232909905995) (lf 6641602572536254922782) (lf 11745468555)) (node (lf 16711622839) (lf 15906676933) (lf 7748308128972945932302) (lf 16711622839))) (node (node (lf 9740205152083657170950) (lf 1053962173398212746) (lf 3293443) (lf 9740205152083657170950)) (node (lf 118209782210711) (lf 1744981) (lf 3539291) (lf 118209782210711)) (node (lf 130304007577765) (lf 6241820749) (lf 7600977391653600460852) (lf 130304007577765)) (node (lf 16980091067) (lf 68726792233005) (lf 134149948997646) (lf 16980091067))) (node (node (lf 1155211) (lf 8117504253868195217548) (lf 3424537) (lf 1155211)) (node (lf 10551960982613777367054) (lf 14564384979) (lf 3309941) (lf 10551960982613777367054)) (node (lf 16174686383) (lf 6376087631) (lf 78074452492296) (lf 16174686383)) (node (lf 1441185969646010416) (lf 132506990543024) (lf 1998964) (lf 1441185969646010416))) (node (node (lf 25840603766799) (lf 7583965261) (lf 3277107) (lf 25840603766799)) (node (lf 1026915284316102788) (lf 5973385289) (lf 8855247882485865283600) (lf 1026915284316102788)) (node (lf 103366442524836) (lf 17114587295) (lf 134149546344456) (lf 103366442524836)) (node (lf 125908377215173) (lf 139654621708502) (lf 125908377215173) (lf 125908377215173)))) (node (node (node (lf 11074084997) (lf 50033081294923) (lf 139105067180221) (lf 11074084997)) (node (lf 3557007385) (lf 185823505596499) (lf 3457357) (lf 3557007385)) (node (lf 128655344107658) (lf 121510733439179) (lf 6715425585324827770924) (lf 128655344107658)) (node (lf 12416524441) (lf 15369543845) (lf 129751902421006) (lf 12416524441))) (node (node (lf 110511187435657) (lf 59928551661581) (lf 3449251) (lf 110511187435657)) (node (lf 1677910025) (lf 7852433477) (lf 3440993) (lf 1677910025)) (node (lf 1450159) (lf 14832853205) (lf 9298077846437966217268) (lf 1450159)) (node (lf 16980091053) (lf 8855504637150434525356) (lf 111060741341206) (lf 16980091053))) (node (node (lf 1663115) (lf 5302214671) (lf 3473693) (lf 1663115)) (node (lf 122058542669966) (lf 14967038163) (lf 3506553) (lf 122058542669966)) (node (lf 11879653521) (lf 8523604055) (lf 82472499068936) (lf 11879653521)) (node (lf 1548473) (lf 2056435) (lf 115462277578826) (lf 1548473))) (node (node (lf 113811198713999) (lf 7583965201) (lf 3350935) (lf 113811198713999)) (node (lf 12215238824) (lf 5973286937) (lf 7527082313574408159256) (lf 12215238824)) (node (lf 1499191) (lf 1827037) (lf 107761535320076) (lf 1499191)) (node (lf 1026937276696404100) (lf 2039929) (lf 1026937276696404100) (lf 1026937276696404100)))) (node (node (node (lf 13221798021) (lf 1486237360156401674) (lf 1139548161054703804) (lf 13221798021)) (node (lf 151738242007064) (lf 120410953375891) (lf 3293523) (lf 151738242007064)) (node (lf 11879686309) (lf 138003676356811) (lf 7600869300864496861228) (lf 11879686309)) (node (lf 1414197357364871227) (lf 1941739) (lf 9002749776382260445198) (lf 1414197357364871227))) (node (node (lf 900812294115631236) (lf 114912724082829) (lf 3211529) (lf 900812294115631236)) (node (lf 118757524684936) (lf 990910679573217476) (lf 3539297) (lf 118757524684936)) (node (lf 12819226767) (lf 14832804045) (lf 8043735278220454035508) (lf 12819226767)) (node (lf 8523341855) (lf 925775) (lf 1605700) (lf 8523341855))) (node (node (lf 112709673787531) (lf 14966972559) (lf 3440927) (lf 112709673787531)) (node (lf 160532187676709) (lf 14430134423) (lf 3416479) (lf 160532187676709)) (node (lf 20535787574) (lf 14967070927) (lf 7748515291257270468616) (lf 20535787574)) (node (lf 1613893) (lf 1675405039931916340) (lf 1613893) (lf 1613893))) (node (node (lf 927837191354310794) (lf 14027448465) (lf 3178821) (lf 927837191354310794)) (node (lf 1384489) (lf 14564384921) (lf 9297969744653746339864) (lf 1384489)) (node (lf 1564855) (lf 1810641) (lf 134149814779916) (lf 1564855)) (node (lf 1753288) (lf 16712114393) (lf 1753288) (lf 1753288)))) (node (node (node (lf 1543626759) (lf 129207314800843) (lf 140204511576254) (lf 1543626759)) (node (lf 30238247673863) (lf 981902380739747986) (lf 3490135) (lf 30238247673863)) (node (lf 15906218149) (lf 1126021967399051466) (lf 8855247897879028072492) (lf 15906218149)) (node (lf 1548349) (lf 1941613) (lf 9224254820455253835790) (lf 1548349))) (node (node (lf 1006739467) (lf 130306960629963) (lf 3457297) (lf 1006739467)) (node (lf 12617752716) (lf 1540282755513507922) (lf 3482023) (lf 12617752716)) (node (lf 7583703057) (lf 14832738461) (lf 9298140896832749518900) (lf 7583703057)) (node (lf 12819292319) (lf 7584194609) (lf 134153975529546) (lf 12819292319))) (node (node (lf 7526974222789667537028) (lf 5436465225) (lf 3260709) (lf 7526974222789667537028)) (node (lf 125905424130181) (lf 5973401685) (lf 3506559) (lf 125905424130181)) (node (lf 958517) (lf 17114587351) (lf 9224254817156718952456) (lf 958517)) (node (lf 178126521434181) (lf 139104664461525) (lf 178126521434181) (lf 178126521434181))) (node (node (lf 10035389090457605750792) (lf 16174948553) (lf 3293509) (lf 10035389090457605750792)) (node (lf 11879653513) (lf 16711885001) (lf 7527082315773431414812) (lf 11879653513)) (node (lf 8120639513) (lf 1990885) (lf 9002956940865608237068) (lf 8120639513)) (node (lf 1477229061658451976) (lf 1702428837122097210) (lf 1477229061658451976) (lf 1477229061658451976))))) (node (node (node (node (lf 1204363) (lf 14564270217) (lf 68727732084845) (lf 1204363)) (node (lf 936845489248239752) (lf 1522266157846528083) (lf 3162443) (lf 936845489248239752)) (node (lf 102266259734666) (lf 67626072694859) (lf 7527082316872943042590) (lf 102266259734666)) (node (lf 12416622761) (lf 15906676901) (lf 8707538820807587446798) (lf 12416622761))) (node (node (lf 92918464454789) (lf 1679437) (lf 3318163) (lf 92918464454789)) (node (lf 819742003801809042) (lf 64327135158341) (lf 3318163) (lf 819742003801809042)) (node (lf 130304812884133) (lf 8389369941) (lf 7822338320538517733428) (lf 130304812884133)) (node (lf 12685058221) (lf 139104396091597) (lf 137448483930126) (lf 12685058221))) (node (node (lf 13624254603) (lf 8707854109071898132620) (lf 3375389) (lf 13624254603)) (node (lf 104464276177038) (lf 1777879) (lf 3252619) (lf 104464276177038)) (node (lf 11879686313) (lf 8523604059) (lf 7231763262812585050120) (lf 11879686313)) (node (lf 1564861) (lf 2007283) (lf 2048122) (lf 1564861))) (node (node (lf 43432789811215) (lf 5436448785) (lf 3309875) (lf 43432789811215)) (node (lf 1026919682362613892) (lf 8120901717) (lf 6346382606463792283672) (lf 1026919682362613892)) (node (lf 134153036562613) (lf 778333) (lf 78074720927756) (lf 134153036562613)) (node (lf 1026937276964864197) (lf 136355683942582) (lf 1026937276964864197) (lf 1026937276964864197)))) (node (node (node (lf 13221568645) (lf 50032947060747) (lf 139105067049149) (lf 13221568645)) (node (lf 5704491033) (lf 120410953392339) (lf 3162451) (lf 5704491033)) (node (lf 128655344124042) (lf 138003542139091) (lf 6862999537914772619308) (lf 128655344124042)) (node (lf 16711622825) (lf 1099008066820014244) (lf 134149948997646) (lf 16711622825))) (node (node (lf 110512261177481) (lf 100344237589254090412032012) (lf 3482023) (lf 110512261177481)) (node (lf 3825410071) (lf 134704738771155) (lf 3473761) (lf 3825410071)) (node (lf 11879702671) (lf 14832853197) (lf 7822347327737772490804) (lf 11879702671)) (node (lf 16980091037) (lf 9298240007368015970476) (lf 1343524) (lf 16980091037))) (node (node (lf 1155085) (lf 14027448523) (lf 3522845) (lf 1155085)) (node (lf 999903581552427150) (lf 14967038163) (lf 3187075) (lf 999903581552427150)) (node (lf 16174686377) (lf 6375989279) (lf 107761266884616) (lf 16174686377)) (node (lf 1548465) (lf 1990867) (lf 129755928952906) (lf 1548465))) (node (node (lf 783713206245908618) (lf 14027448525) (lf 3375425) (lf 783713206245908618)) (node (lf 1425576) (lf 8120901657) (lf 7600869289869380583448) (lf 1425576)) (node (lf 12416639127) (lf 1827033) (lf 111060070252556) (lf 12416639127)) (node (lf 1026937276964839556) (lf 206716307144792) (lf 1026937276964839556) (lf 1026937276964839556)))) (node (node (node (lf 882795696314450053) (lf 1486237360290619402) (lf 1139548161054572732) (lf 882795696314450053)) (node (lf 151738242203672) (lf 133605092909203) (lf 3342675) (lf 151738242203672)) (node (lf 15906250925) (lf 138003407855819) (lf 7822230229749414133804) (lf 15906250925)) (node (lf 16845873339) (lf 16846250187) (lf 7453367389375915655182) (lf 16845873339))) (node (node (lf 900812294652502148) (lf 121509793849541) (lf 3326217) (lf 900812294652502148)) (node (lf 118759605084310) (lf 1098999269854716114) (lf 3285391) (lf 118759605084310)) (node (lf 3288719401) (lf 16980353237) (lf 8855392017465150701620) (lf 3288719401)) (node (lf 12819325111) (lf 8523751503) (lf 137452107808836) (lf 12819325111))) (node (node (lf 112709673787525) (lf 999913480378728590) (lf 3473695) (lf 112709673787525)) (node (lf 95119098552453) (lf 1827031) (lf 3359103) (lf 95119098552453)) (node (lf 1482805) (lf 17114587355) (lf 107761266884616) (lf 1482805)) (node (lf 46734412161093) (lf 1675407238955171892) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 9346855575561) (lf 14027432137) (lf 3195205) (lf 9346855575561)) (node (lf 11879653541) (lf 14564368585) (lf 7822338305145354944536) (lf 11879653541)) (node (lf 1499287) (lf 1777873) (lf 7453367388276404027404) (lf 1499287)) (node (lf 1753294) (lf 136905573990584) (lf 1753294) (lf 1753294)))) (node (node (node (lf 1122313) (lf 981897982156300426) (lf 3162371) (lf 1122313)) (node (lf 47832447000599) (lf 1089988771796639890) (lf 3359067) (lf 47832447000599)) (node (lf 12684992653) (lf 1810525) (lf 9150395803058917769260) (lf 12684992653)) (node (lf 12685107381) (lf 68727060930637) (lf 111060204470286) (lf 12685107381))) (node (node (lf 5033271307) (lf 121509793849485) (lf 3522833) (lf 5033271307)) (node (lf 14765490333) (lf 12617996333166656897046) (lf 3506545) (lf 14765490333)) (node (lf 11879702701) (lf 16980353181) (lf 9298239976024551850036) (lf 11879702701)) (node (lf 17114325175) (lf 1657386792527724592) (lf 1720402) (lf 17114325175))) (node (node (lf 7527046280383705464964) (lf 7583965263) (lf 3309861) (lf 7527046280383705464964)) (node (lf 125905692565637) (lf 5973401673) (lf 3539327) (lf 125905692565637)) (node (lf 7852171301) (lf 14967038111) (lf 111059801817096) (lf 7852171301)) (node (lf 178126521466949) (lf 9298276040563618513108) (lf 178126521466949) (lf 178126521466949))) (node (node (lf 10035389090457605734408) (lf 14027399313) (lf 3342661) (lf 10035389090457605734408)) (node (lf 12416524425) (lf 14564270233) (lf 7600869292068403839004) (lf 12416524425)) (node (lf 12416639157) (lf 1990891) (lf 129751768203276) (lf 12416639157)) (node (lf 12101460473106039078920) (lf 140204713140443) (lf 12101460473106039078920) (lf 12101460473106039078920))))))
set_option maxRecDepth 524288 in
private def p12137 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4940e941bd808604d403781bd01e51a860258253044118be340862f07850bce0f981f705e608220a2c1450ce61a040f9417382e603ca34fc33f017d0f0613983c08d3b0e340734037801a00dc34dc18301e11a6608d810c806f00cc30d80368d2f08240fa465f89b205fc32f4695821a043c08c81150d2704c40e9416b823605aa343c11d070e0eb20b5c10b021a05ac3434691828601b404145d985fa0be42ec44a7809a0e6c25386768d1f0d4c1bc82f305e2176231dc61706b617641788378894f00541c684a7044618ec17b8355065a10f2346c39b0cee11c4345c1f303ee17ae1a985ea8d1304741c383b08d0f004408d864b0d061a1c07440e5821a042c07280e90d0a067c3444687833e1a1a344c1b90d0f05040e9468581d2061c072468382360044325818701d11a0613e83c28cfb003407d867c8cff0cd41bc467d81ca069c0734671870e0e5408c81cf021a000c07481a90ce119de026822089b3003426c461f8962004403080e104f603ec042436186c21072012c0ad0049184633b861089230c5c24841a1821e068408545eb85e6187a146c5eb051919ee1ca83808243048433cc1970219033e07780cf021d132611b84c88c9f01341cd864f0cef03bc067c10b036e060433b40a5837a02941af80ce8ca30e6c3284677828e06840e94675826601ba2f0c5e105150eae1d583ad03520cec20b467384e605141e14671876219be1d5866d84f20f0a335c27d078103261af80c88cd30d6c1bc4667862e088a0c2c18507ed063e0c783f68c7b08e431e4665860202da331c2d903ed198618083f682d7011408581b902190176030805d029202120b4c16b039a05a208bc10b01de03cc08b818103a5140e29c84f5011e140a2fcc5f903b9197e07d80f08cbb0f442f4465b879a17a21d0c39f0742144a03dc0bb00f610bc22644bd802a0392143c4bd050d196623e81dc8caf01240854655885a12aa232c46502a1194e02682228ca30134086464f809a043a326c04704760882325c11b0022039201bc00d01f600da324c00d01f60392323c3830701191611381da8c870e5409180450215190607d80ee8c7f0e4c0238241044118f61c982208c7700540f5463983820332018c031031a02e231bc1f903e918d617a80b88c6705b4078457d8352059a23ac01d0811084e156857c83b3076423c84610426092c23a81f68c630bec05b462f84e607ca0ecc1d903f207d423ac2bb08e918b6144862b83f20aec0fa462984de095a310c22903bd1026210862108c21022313c20503e9000600081de881310241094313861e0c4c1bc4625871207aa311c2b3053e07be00281ee89230f44151447585121244247846108ea084c20481d88c4300040ed461d84f20f1210bc5eb042d181e0fb81f5049607e424382128c0308040f9400188ea000226cc0fb01c113560b080f90c0113460ae815089470e3425144cf84f60212265c0f701dd130e11482a903bd130610b84bd8576092c0fb440983f2092c0f944038792102420144b78552126222cc3c908b112ce21884dc894f0e340f744a3802a03a224cc2890bc2077a239c3c909310ece1d984ac88d711cc235444f88e6113a24ec4b3094511b6259849c885311b4214446988da11a2221c46d088510de23684368883129c220448d897a123224dc4cb09351206265848089431354250449f89b2127a25ac4b7098510d62688434895f133c260436b896a0daa256c4af06d512ae256836a895312ac1b5441f89520daa000c41f000110a621480008bcf0d7c30e45d9802a181a122c277048912c600885d887bb01141ee4471809a179a0e2c1c506d612c4238446f88de071203ac04900e91846024861087bb0e54091810c80ef04cc079406980ee01a21ecc3d907ba0e0230fc277065e0de230ec0a3019d186e13f80828c330e140f7424786da0dc4123461785e60d6c21ec27106f103161b5843d01891856023821e8c270bd405b46118266043a03dc13d04da01ea117c321045d01d609980748c1f003c10281ea8c1b0f1c1c0445987120e02219c43308b1182e02680088c1301240044607871a07b2222c4cb0889181609c83be8c07019c1b5807b085e12ba21ec451095110be217843c88a3136422846018716039a2fcc5f901a512ee09980ee887f10cc21f43b3885e12ea1d7c3b306f60eba241c4bd090517fe00680088bfb011c00445fb827a09b41df45f988be11f6253847c89270a34211c001092612dc21145f786c20de22fac1a3017d17ce17b82b68be30d542f985f0848b078419a82448be70cb419781ee8be309c4264c20306f111261708448896310cc25a442d885a1322224c36b089213542554431886212c41b544d789b2135a2f7c283011517b61e683808bd7118424845e987320e02263c39b070110e626384388bcf0e6c112422f841a08ba2f2c4d50891134e24884c709a51766022811b00b512661c58380892b136424c4427851612541eb84270989175e2eb821688431084000448980861762212c001084e1092230c4c7091110ae21584608bc7004c11d81ee8bc311d424745d38002174c06a45db82a6176c14545df894e12522eec4b70925176e24a84a708cd1766009800888b7133c22d4465896e11922ebc0010912131c210448783b6121c23ac4cf08e91756021808100e5174e22d84cf083d) (ReplayFast.packedGroup 6 0x16bc31f82d3011207d430381f9008200fc0ed858b0ae611dc25d8033086a03d40128550847f0e642394235803a006c2cf855f026619020dfc3e707ca06fc0fb402580360092107c16301d1048e04581810245077e1cb85928247048c33140a981521ae40c0866306c618e20dec6c70535060e01a83cf098d057e01a80070736131c14b829903ea088c0fc864482bb0c4c15783f5053610041ef4035800e057431e803482bb00d423e84c5055219640ae83d507da033c23484d102da057c1be82d907cd057e2f78035806a18fa091c1230d7102a60bb82d9015217ea0a1c19302a9048e0bb82d90bf6094431c80a981e200c405440cf8552165201ac1230c5a1b0401a403381f600cc0784035806a18b4091403582461acc01a801d055a1b3403185b907160dec0038573019e046c0a18698806b00d432c4123806a16ba04ec42b08d21b2a01ac235067a1104201847f006a056c1e980d106f6001c091816902be17d411f82ad03f2077c0fa81f3044e0a54148809d044614d432f820f0b11057e11a83d301a21a2c0ea869b02bd0276113815b055a027422d84628247100c23f837b000a001c00e865f007a01040c1856f0b760ab406783dd0246077c0a28227075d060e2f482410ae500d611a83d301a217e2019c005010206f42ea80eb006a00cc10381828bab020400385d500de09540654679884a19e216bc2d7070709540fb431783ee191c1be8251062d08d611a83830d831acc22fc2290d4108d63458235054a16fc33c82910d8508d6068868b03aa0df41bd80070b720e0c33c839d071e16fc36086bf0b16093c128801d084a00f406782d30ae604c414d8317061a107422f82348d9f0d7c038463d88fa18f20a8c47d0cf1027604b809d02a118b61c385c286db04b41b6440382b618b2143c19708050846143821086db04c41b646cd845a00f400046c186f6001c33946bd845207622c9c593062a0c4411a46b38d36162a350c04108e9027e25b81df08fe110c234809e8b2708942c982228b2b125c23f859488fb0aa423e436187ce06fe0df83608d3f0b1c0fa468b8506166a25ac2c7096919ce35082530d150a2e155828a891b1234256465f884a0cf232cc5af0716171231fc5bf011216a211fc2ad047d162634d85888c3f0d8c06545f58d3616321c1c5c50706170a2f4c3d303aa03441c7459b8132022a258c38d0b3508fe32c833c82cf11fc2f486bd03bd050e11f85f50962050c08d8005000e133c30f865f033e059a120c005000e090431f812307ba190c33983ae867b056c19e446d88da133222fc37d07ea0f9219ec45f08ce0cf211fc005000e08fc359833300c11a6e00386328bb705742ed467982b21b2231ec46708be0dec34d463782e203ca319c37b0c2304cc30880768c5b10ac234833c830304cc35c410181de03cc0c081008bf307541ce838e8bbf05dc078433d800e0dec31e415f82be16620e0c1c10195017e17882b480b7016c02f833d017d11f623e85df0b2b18b40ee4235808e08d41bc824f0441164e1288234899f016c26780608317062c1fb435184420d5418d41a7860e0d420cfc1a7033e19420afc15f055a169211ac2350d81101e0db840688cb0df423244b5840e07d2247c375024e0bca1d7c3af00c2069434f446585861a9414f4407837203ca04fc151013e025a1b6c40703a50ae61b6836f057111761ba83770571101e0b880ff01e1060e0c180b682bf057c16981f503f211740ac81dd0bf211fc07a8469080d11761be85950c6e057423f847b08d212d40a8867907a9047e022811e81a7034c232845c8387070c20e415f82be1682088c111032619420afc5a503aa0e3c2c9815f091e11fc257c42b08d218ca247c15f03be077411381f903ea07cc15d845b091e0a2222dc45b095e034c06a83d701ea044420280ef0ce60eba365c15b0c651b2622f84670c67034c07a84078c6605421fec40707f91b1e196833504451b1619683788d8711f431bc63703b919e60b683ed07cd047e08f86788d8308fc1bc46bd86061af235fc2210d171a2c11246bd844e088a211c4230515045e1ca81168c3f046c30f45f1808e17c2356c25d0d5900de07d80368993080426440cf819e03ca213c239084d1ad609880ee8c9f193c07944cb825a132a311c3890c4508be12d822e8d530e5435a467587261aa210fc047043d04861cc81208ccf0e5c3334661809219d2329c39b0ca5063e17e818e83230644330466583221992018c2ff00611aee07880f301f203dc3494679873219e235cc17701e51ade17583f08bf70b640fa43b384da0ecc2fd46b5823a0422359c04704450a3614682148cab13341f9464d82fa0bbc32a83f08be308ec009864d044617c40f54317800e0e5c18b866705360cd4358c6a506f11abe19980be8d2f191c34b46ad85be0d2c1b54677873619da355c149010d1aa611c82228baf01042eb464783ea09c40fb4165834e05921e3c3c70c8d1a9e2f382f50146072405b45d7803209342eb437f86fe0dec1ef818b07c1087e11d821e8d37056431ec0d502a604440c9810c8bd30aa414544d385a607da1fec28b09a60ff2213c63d06aa088a1e4c3c9070617a21a8c407084d06d61a881b5018500e607f869b00711a4613a8690830f061c0bf80f08d4b0bdc17881f48d470b340fb412786da0dd412b4125824e)) (q (ReplayFast.packedGroup 6 0x99c09d807e818b02ec029808d09c202be01680b880db0bdc17f808c80ab06b40d48079005614540d2850f036206bc27c819d039e0c7c1b4832906560c8c28b85130a360d5410c81f906f2146417d82f709d2144404d817d01821154228844508de0ce400f802109c2021c042805700aa01b4004850b052604e418c851d081a187203cc1ad035206bc27c81c706e201e419583230a26146c13c826f0a3a14541db852301270ffc20e407984b206b40d281a9035e13e40e6840500f202bc228841f05d60b8417785110a3213a413b86130126144a057c25906ea143c0d880c3015e179425482eb05c2144428c861704fe145403384e0815f143c0d880c30182007412c8079054a067405d803d00ca109427484c505de02bc13684cd07ae0fca03cc51705ce0dac2198065011900ae03c802a816706b40d281a90a1e07e414c851b06ba148c050c3fb049a0c2a03cc1a9035a01e428c81af09f20ca405982f10a2d00ae0d481ad00f214640d2850f036206bc27c81cd0142145c04682e70c26019404c802b018a1382050c1a9035a01e428c81a50a1e06c40d784f9039a067419b81f905e20a6428d835d0a4605ec17784e90c26026416880a082f706b40d281a90a1e0fec0e7818f0a260edc09bc51d074e0f1203cc1ad034a06a428781b1035e13e40e681cf05c204dc228817b083e097c12d807882f7073c0e681a9035a06bc27c81a50a1e06c409b845509360b84194851701660bec274809b058102ce0d681a9035e13e4191851b063e02cc1bc413785c2030c060806300ce026404d84e109d2021400f802d0a2209740fe8483095a0ca43188516816706b40d483570a4606b40d481cf076e0f0c28e40a18182114c2f2845101760ad4050841f05d60bbc28884e903c202e4289802d00a61382050c25d04b614440f08512812702640d681a50352143c0d880c108a61794219845106ee09641ba81af09f2067419580bb00a6138413f82750a221454356841f0a320bac28f83db05aa0ada015c19d08a6179405d804f086611440d681a901260a9404681cd039e00ac05c802d0a220b941b581ad0352073c131826900f3144c28e83a70c3900ae1bb830105fe0bd4043851f0a22146401585090d5a05ec28a846f0d2204dc28540658a1e06c40e6819d039e0304061809900c602dc05986650c260ddc16d82ff0a3e146428880a10a1a0194270802b01061424027817b0176112c21683f080cb143c0d8819d00ca09ac28584a90bca02ec03c81c502f603ac284433584c612a42f280bb009e014c04184e0811b0234274808f0a2d0236049808d09d503161308067069e031202fc33503c209dc1bc82cd00bd09b6177843080fb09b403e4339813602c210fc5e303f2087a199c27505590c8617e843c838716f42e083070b91063e1a2825b048503fe16d808d011e146c28b851106860be4255851f085a05f435b407d827a01f2014c1f501e603c400480290d2e0dbc17e818f03860fa207ec0fd01fe074a0f5c33f035e02fa0eec35b03d609bc0ee431783ee0d54323829f08ca1b120a5c239070a18640f38003040608040c1867506f20cc41d483b102961a02146c30705190c4e1c4860c860b0e3425e42d987a20a6a144c23907260ea2116c2a9051101a60348420831f0f341f3409189f2139c04884fa831717640c7818b04590ab60a6808685330bc419b8378852f06a420b4295856a189415b4243841a0c8425484a1061509061428308846b16dc2d983070b6108b600a869c82930e543444129809a0e6c085405982920164094406f80de187c039410f82520e540874215859202e40534211875a0ea40d68337082d07e619682f106a60de20f6c03f045608520eec1ed03d60bc433f41db847607aa034c43900d10576153815c83a30c5c248403783a200da04fc387013d060e1c9842682d70f2c3114027804e04020b3c0490c210596022816a82bf0124319415d892e059a025c04b0ce5054e33e80fb0c9204540a9413582ea04d40794143860e050a0a9c6b503a5050e2f0862082470a0c02e4111803a03d60208424813b0a9c04e859481cb0e541e3409f872a027a06ac5bd0082163a069c2a70b29033e21484930916130204fc005000e04740724097860e175a04ac3ab01d10176054808a8047008c0ac805d012e025423f815e80bb008c0ac805d095e11fc01180d1006a001400382d3079e07dc0fa8647070207e40ee81db054a0ab4113822d04520a6c2de856f06aa027c18e8333066201841f0837f02c9027e1e7815c812b10ac2348094812f048c02e409582a6044406a405d80ba173402e809508be008c2d08159097601dc07a816d01a5025631f805d82a2008a019c36107c9008e01982830246008a028c33900b9008e01985af004616e411482a9098611e4230847b0bba08441828005006a04fc1ce81d5096e0aec32381f50d2e0dcc16d86a505fa0bfc121854109ee05f4160846d07e100960b6814280470aa40118229098611dc21a84b703b20aec01f81f503f200d41548005004a055c04f402581ce03a407a80fb023600942a14023855200d40028235019e04fc21484370886157c0568097012a055c07380e901ea046c01180510af100ce31f80330b3504fe33e864101f6192407880e7027e06ec0c381d28067060c019408984ee0bca019c5b90452) (ReplayFast.packedGroup 6 0x14c05d807b0bca018c25486a705de13a2021c1ad034a06a428781af09f200c428d832300560ddc1ba81b307f60d1c021851f07b6106c26d84a100ab0c2414182b680870d1c0d681a50352143c1fd81b3035e13e4191802b04b2073403c850508361374218826d05c213a40338518806300ac1bb8375035e06b40d484f9005e147c018840d08160ffc29180430a260cac02a8519051e0ada021c26f076e1452018c1ad035200bc28f802b06e209641ba803104f609dc13784e10a22145409e82eb0086104c1ce8233077e0c6425c8283051e125428c834b0579010e015837106ea0c74018821b07b100c60d681a9005e00ac1b88375035e13e4289832b008600c4147831a806310440d681a90a3e00ac1b881c70a3200c402ac2e1005609641ba81ad0352069428781b300f9010e0d683b900560dd42098043072a0eb2021c38508b900be0158377039a015a015c1a9035a06bc27c81cd00560ca428b802f0a3e0be402b402f835a06a40d784f900560c8c28d83290a2e07e41b3831f00aa14141ac837905ee07d2015c1ad0352071c01780610a46010c0d681a900d6145c16d80610a4600ac288805f0a3a09a401781c700da107c24f80830a3210740d681a907f20ffc120851a810706bc0d681a9010613e2036c1ad03520184291802f038e10741ff851b06860d2428c85050596032a035c1ad03520184291802f038e024c0354061835a06a4017806106f2021c17c806d0a3d021e017806106f20b6c0d681a90056144402f851d04d206bc27c81a50142147c04d80af069a021a057c39d08620ecc25f84e10c0a0edc285851507ba1a42050c301011901860d681a9005614440d784f9034a143c0ce81cf06760cdc19885130a2e146c1728060813706b40d4802b0a220bac01781af09f20694287819d039e026c1bc833b0662144c030851a813706b40d4806d034a143c0d9802b0a220bac02f851d04d206bc27c837300fa021e28c808385ea023203ec34d08621374266841b07de0fe41e9841280db06b40d4802b0a22017c28e8269005e0cdc14c83790a320bec1a6864d09d101ae0d681a90056144402f851d04d200bc0d784f90532146417d80ff09d1019e051861280c3098c1fd818f068e0cd428a836b00c6113c219813901761414029806b09c1017e0e783c280870de4207841c805f06b40d4802b0a2206bc27c81a50a1e06740e7802f0a26010c1b781ad0352073417282eb0a2e147c02bc3db07ed010e1318341066a0dac0318433027214141ac836506c6146c291851507f6090a017c1a9035a069428781af09f20d040158511033a073c01784e1008614140d8805709be017c1b58269026d017e1a081ad034a06a428782df0a320d4c1ae806080af06740e7844f086602ec09c804f00c6020a021c35906ca0d8c1af851b0a46145428c83fb03661ab42358194805f06a40d68341005614440e6826b005e010c27482ed095612040fe4043835e06b40d484f9034a143c0158511039a00bc1358341039e017c282806500ae010a02fc34106b20d941af851b0a4614641fd81b305be12cc20d405784d60d0403380650a2a11441ad851905be107a017c36f005b007c01080b909d100ae0d781ad035213e40d281cd033a00b401784e100be0de403680bb009e014c289802b003e02e404681e105721044124402b833a06a40d681a50a1e06bc27c802d005e138402f837900da02ec029851300fa0d040e7802b0a460d9428281b10186010e02b8456805706740d481ad034a143c0d784f9005a00bc270805f06f201b405d80530a2601f41a0804306b20d542f585050a2a14640da802b04c2114428f841f05ba0b8c28b808189d20f6c0c84043833a06a40d681a50a1e06bc27c802d005e138402f837900da02ec029851300fa013c1a0851b07f6010c184830b0416091c1228411081a145c15585c8808706b40d481cf094a10fc021407d809e0de41a080810a0a0d641b2835f0a36148c28c81b300f902061bc83410362019c28a86170bee0d5428c85230a3601f61fd807d093a137420d407d86120c2c142820b048a145a036c50f06f20d0422384d7093e01b403e85050362019c28a85f706aa018629180610a3501f61a0835906ca0d8c28d852301421452036c44708a2135c2878341027214141ac83650a36148c0d9806187f6106a02fc1a9035a06bc03684f880af10bc021c07d026d00be0d781ad035213e403681a9035a02bc0d784f9011a06b40d481cf0086021c01785090c3602bc2748057005a0de412a86a280af05e40168379068206b40d481cf056a17cc0f083d308220f6c28983c50a3e1474177826504da1952021c02d06f206a40d680af09d2013c021801f005e02042848179035a06a40ce81af09f2023c28b81c70176111c2258451093e111402b850506be031c28c809905c602c202bc341035a06940d4850f03620304061809b0a320d6c0598514808700b40d481ad015e06bc0d281cd033a073c042805f0086018c1bc84f90012122402b83830a260b3409d82b508a61794062405f805a0de402181a9035a06bc27c800500c2017c046413b8682143c1af8505027306c4061405f80be0e0a057c1cd05fe02ba016c1af035a06a427c81cd033a0dcc19d83370a260314226842f005900c620e8522805b023405c8031003e00b428484e100a6))) (q (q (ReplayFast.packedGroup 6 0x51c0cd810680db16bc01185b9073202a40b384590159015e09880fc804f006c06740238b6a16e405880570046048c0548027014602ba013c0a9026a0b5c065802680af008c05885af00da0a0c2dc80a901ca015c04e85ab0386163c00e80ce816302c405485b90732059c057839902ce01042c540af8b52162c05785c28163008c2d783c9013a1712036c3950266012403b8643034201b408b40a380821634051859080af027406a40238b7e16d41e78057003e19ec01185c2804f19840998049097605340138008815f08a423a40ad8b8a16a42c5815b02221b22033c3cf06e60dbc18e806681470aa40a140238046015a029c00f0c4e08140ee81f280270b4c009816b00b2014c0fb4057879e015a04fc3d30cb102661f2818507d5023e1c9821080270acc1e5829a800b001400985fc811b00442fe406b846e01aa045c67700f6194a041c23d04660de2036c1bb036e072c0e3810f020d017e07b80f903a501460208566809f007c2ff4043803e0b4c021400b801617f2015c1b90055001e0e5804e800b007c00280070476178c041805f0c2a183c352820104a60944028837880bf007c2f8821d00bd019e15782c50535016610182c303e9007e00f809f071a16ba027c14d00dd00b6101869e803f057c04f837b000e016400f806704a200b40fa81e30406088c1bc830d00b900b604f806704a207c4016823706f20b0c164808a803f0164046809f003e0e14036804f0ac5023604f82050c4e00b41ad862880db027c00f83850b9d016600f809f03e608141c285630132027c1c285cf009f168c0208035803219e2016c09f06f6001400381e903e607d43528291052a1b1c093401f815202bc04f8203040a02d40f281e3070a028c0ac838d071205a4003808b006a013c00f852709e20e8c1cf808d0a7206b420c8415061e199c01685350a5e08342d680ad0abd007e04f838d071205a40ac83850146079402781e300b2023c276801f073e140c20c8415061e00b41da84ee80b3027c1c6838902d205641c280a303ca013c0f184fd07460e7c0468503035a106420a830f005a0ed427f404f8a6e140404784f2806b027c1c2838d006a07ac03685370a7e14ac2798327074a0ba428e81ab00b202fc05e86af09ca013c016853b04ce02c4298406d813e0e141c6803506fa0ef41dd80b3073e0e8429384ed0356016419382e9017e02f435784e3009e0a6c016852900da149406483450c06141a059c1eb0a7214b427a83a3064a0ba429081ab017e02f4357804f005a14f429980b1868a123411740af813e00140f981f506b6022c161829103d209bc1bc823702be049a051c66b078207ca038c07109a5028610b828a813f00d42da409b80e61aea04cc1f306f6001c0fb82250bd60882036c00703ee1b3c036402f805e0432048c2150155007e1d1839f003e13d2046c08d0121024e1c9814a810f0e141444085872a1a1a041c01303b50206006813e80a70cbc029407f828a03ba03ec09f001101ee1aa8311049e0de203cc4a7046208dc347863b08e101ce0ba817103a501c6026839b079e0b4c1c081d1006601c418681bc80e30b4c128832103e90156026839300ce19d40c18055029501b603881c100e501ae118837880cf093c30040658852034a030c08506ea02fa02fc1f70c02087a02bc2d305460a7c0fb864706aa015619686b0808f011c0ef405386aa09bc1bc404386fa0c5c151403186aa095a017c19b0372042a016c2b1005e07c4016402f83d2079c002837d054100b614d829d06fa07ba015c1a503a500860cc81d2803f06b40d481af039a13e4015825906ee008428b8329005a00bc270827f04ea09ec28885150a26075c04680b70172010c00f84ad090607fa017c021005606a40d681af034a06740e684f9005a145c194837704b2023405b802f0a3a09cc13c85150a26010c029803106d500be04681cd06ee02e400f80b70132067401685170652096401780530a2609dc13785110a2a010c20f84ad08a2125424180650a0a028c28c81fb05520afa021c34b069e14640518504805f04f428b832904b201fc21d85e5017500b628b82e505ce0b74288851f0a3209c413e83e30a2a00bc28e4021805606b40d480210a3a09f4288802d05d60bb4040851e805b06bc0d681a909f200ac010851d04f2144c195828109c2014c13e851106ee09640e6819d005a00c4021848503aa07ea021c19d035206b40d784f900560964010851d0502138413c851300a60cac1bb827d0a2200c4139851506ea0ad41b586ad068a1464147851a8063113c05d402180560ddc12c81af035a06a427c81cd0062146c191802104f609dc13784e10a2214541a280430a320b7c2558481005a07f2021c1ad035200c428d802b004209bc28a834504ee14440d784f906460ddc1b8825906ea071c021851f05d6107c24f83b70a4610741fc840b00a9010e0d681a900560084137851507c600be1db8522804306b40d481af09f200c428d8323005609640ce81c70a2600bc1a183450692146428a850504ea09c4270851100a604f405d807b089a018c21785e700fe0084274402f835a06a428981af09f200c428d8323005609640ce802f0a3e01e4282804309c2014c02b80bb08921462021c1c7035206b401583710062146c021852304fe09d4288851505d6063c1fc841c80af) (ReplayFast.packedGroup 6 0x400c801b015216141548056800b057c003801d00120374078838d0046000403f8647014a00140b6837b01be04340c98011002e05c42dc80210052155a00ec007000600740828027026204ac022815f071a005c00080430b7201fc0028371004a0334010402781f2061c07040258aae093401240218066102435080190a9605dc02540058026057c003800501b6177c013401d800216e41bd8007099618dc07980ef01b20424009838b0042057c06d8005032605b4022838d0c820e1c00b8001005200b401984090d720072016c55d0ab6156411a80350aa900a6036846702a9005e003803b0002132c014802d06f6057c027804d007200dc08d8011002e00ba016c03b005a0044004402d807600b40568001006e04cc02480478976035c0838077036e05dc023402d800203e434184bb006d00a601d8001073200a40e480f9009a192c016803700e204cc076816f00de1aac1b8827500d501360e684cb007600040af804f006e046c00884cf00c2016a011c0230101012e01180908093008c304400980460022000c0070736012c000858a807b0e54033400f822a003a01cc69500bd00d615583fc8053132c1cc805c803f132c04d400f8232026a000c065002601341cd801f01f21a540c98035001e0594016805900aa018c35f864f049e09440118407020603ac066803900a60dcc34b860d057600740248001044e194c18185bf084600f42ed8574803b006400e40018092000424c80288093193c095839b009a1afc125804900d216fc153855280a70924029401f899601cc08c801e80e7003c026839b005e067c07140658736003c2f64059894e01e405840558736003c0b2804d005a1afc327824b0256153c012c0690ad9007e03980f0801f003c1c685b4801f004c026804f02be007c1cd800f0b42158435f864f011a092c09580690af5003e026815f07160e6c2e2815d08d20092002c0050152003c013c0550b4200141c585a5004e0a9c0698469004a00ec026806500ae006c2a240578b0e1af42c14025800a007c1bd800901ba037c0788025021901562588004801f132c007811909b1009e02b807b0b4a004c1e48059004e001426a8055080e01d203fc48f05e6095c1b786690d2d01662d080830b4e0014008856b00ae001400a808300f6169400880a90132002c02c85b8804f01fc0028395006a009c042408380f60f242d2405780ae001203dc005070e020c00184cb005704741ca810d0216019c03d802a8107020c00283d300fe021a013c0270c520d6c1b78696810f0e1c08e83950129020e1c88005070e17b2005c01300161662013c08903e5002e2ce85470b2e1604183800b004d02062ff800480f703e40c380e280eb132c35486710d2501c609986568073029c0558635031200e2016c0fb009e02b400680e7005a05fc09980ec806b132c08e838702521944033802b01f2038c0b0803480cf0e1c08e866f0291017e0b3800480bb1a54010c1970041015e1c3808080ab005426a8125060a128c0b1805e80a70d441114051897604d40c0804680930aa41094041860e16e201fc6850af900e60c680e2806f01442dc403587560f0c3368375052e0522019c22b0ae5002e1058041001500c60018030805b00dc002402380260172003c0070009003e03980f100ae03ca005c03f0ad100162d7858b000a00cc0a885b4800b008c005802d001e00d403f8039000a193c346812b049601a42bf403987260e1411c8093010e0f64047403580aa158a016c02d001f003c029801f0c1500b601680050ae500b601e8035005a0e6c189402d822615940ad80710ba5005e0d184ce8017028c011802d0046005c346864f00161a4401c8049071e196a01cc64f025a04c402680970242074c01c82070106022a024c68d049e193c04b8399096a0db403d828706f100a601e8570802f193c096860b009a00a400b4047809204cc0378333055a011c03a400780ce04cc32780430092001c080406b819601d2033c1330c9e010c033404786e2032a014c047023e0b1c0518073005100b6016806a80ff01fc0a7862e80d3006401e806881330e4c1e340718152152400ec01d0a9901b600c80f480cf059c25d813300920e640b9809d0201010e2dc8043015e008a021c0430102008a02cc03f060e08ac033862b0519010e01980430b6a01641148023013e013c01d81d9054e171202cc62d0045010e06880228067004c2df4031870e0474074401380620b4c0fa804309a60b5c1e7865d00660bf402c806d05a607d426983cf0086197401982fd0026020434b4059813201641fb4007825e001c07740678456121c0f6403180e200c202cc1c9083900c602c803100ce01b2018c0b305a600c2059c23f00d902c60fa81f704a21322036c071004501661e78058806307dc323825700620ae416c406785a6191c0fa8043010201b40098067041101b6169864703ea134c1e782d3037e095c018818b00d902be1c6805280db0f3c03640078282001a056c04f02a5014601f80508083010401e85768147007c32d406b812e01ac045409784a20c54238406d859e0ae414d402380da02bc01180a9014616e42d7809700a60e2405640af804601b41e780a300b3004c02c82d309a6191c04c81270bed025e2e385510b16025c2df40a38976057c099804900a604040e5809d839e)) (q (ReplayFast.packedGroup 3 0x44002867d00020104006800b0bae1592008c01f000d0036005800d0002010400b824d0141003600085b88017006c00380030026001400085a5001e03a40ab85a10b3e169c2c682ab034d00260018005000e132c08e803d007e00c2001c0130006001c00284cb0056006c0118021003a0024003800d002a004400b80010152002c00c85bf046a033a011c007001a004402840218012001c00a80010b9500760048007001a00542ab40098012001c00680170002157c2b082a90d7a158a00dc0050cb500260018007001a00440048133008d002600b80090852125c003800d002a000403f8647057608b42df4009802e) (ReplayFast.packedGroup 1 0x100060014003801f001e083a000c003000e002c000800900f9002e00180488003004c2df801b0b8e000400685d1000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12137 : (runProg 5 (evenMask 217) (s12137,get4 s12137 0) p12137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  intro h2 h9 h10 h13 h50 h51 h52 h57 h67 h74 h77 h85 h89 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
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
  have u16 := (R (R (R (R Z6325 u13 13) u52 52) u77 77) u116 116)
  have u80 := (R (R (R (R Z6326 u13 13) u52 52) u77 77) u116 116)
  have u64 := (R (R (R (R Z6327 u13 13) u52 52) u77 77) u116 116)
  have u128 := (R (R (R (R Z6328 u13 13) u52 52) u77 77) u116 116)
  have u25 := (R (R (R (R (R Z7438 u13 13) u52 52) u77 77) u89 89) u116 116)
  have u55 := (R (R (R (R (R Z7475 u13 13) u52 52) u77 77) u116 116) u119 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
  have u83 := (R (R (R (R (R Z7417 u13 13) u19 19) u52 52) u77 77) u116 116)
  have u99 := (R (R (R (R (R Z7455 u13 13) u35 35) u52 52) u77 77) u116 116)
  have u123 := (R (R (R (R (R Z7477 u13 13) u52 52) u59 59) u77 77) u116 116)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s12137 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u99 Z1845 99),Z3139,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z380,(R u112 Z2076 112),Z3654,Z380⟩,⟨(R Z1041 u116 116),(R u112 Z2287 112),Z5123,(R Z1041 u116 116)⟩,⟨(R u96 Z1444 96),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7058,(R u96 Z1444 96)⟩⟩,⟨⟨Z159,(R Z1920 u97 97),Z3321,Z159⟩,⟨Z531,(R Z2134 u97 97),Z3735,Z531⟩,⟨(R u85 Z1130 85),(R u48 Z2350 48),Z5441,(R u85 Z1130 85)⟩,⟨(R u96 Z1547 96),Z2749,(R (R Z7152 u52 52) u116 116),(R u96 Z1547 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1960,Z3418,(R u1 Z207 1)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z2214 u35 35) u59 59),Z3842,(R (R Z747 u13 13) u16 16)⟩,⟨(R u96 Z1232 96),Z2401,Z5799,(R u96 Z1232 96)⟩,⟨(R u96 Z1606 96),(R (R (R Z2887 u116 116) u119 119) u128 128),(R (R Z7471 u13 13) u77 77),(R u96 Z1606 96)⟩⟩,⟨⟨Z298,(R u48 Z2039 48),Z3496,Z298⟩,⟨(R Z930 u81 81),(R u48 Z2248 48),Z4800,(R Z930 u81 81)⟩,⟨Z1348,(R u112 Z2435 112),(R (R Z6863 u52 52) u116 116),Z1348⟩,⟨Z1749,Z2997,Z1749,Z1749⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R Z1870 u116 116),Z3190,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u65 Z447 65),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3665,(R u65 Z447 65)⟩,⟨(R u85 (R Z1090 u81 81) 85),(R Z2318 u13 13),Z5314,(R u85 (R Z1090 u81 81) 85)⟩,⟨(R u96 Z1451 96),(R u113 Z2556 113),(R (R Z7074 u13 13) u77 77),(R u96 Z1451 96)⟩⟩,⟨⟨Z183,Z1930,Z3327,Z183⟩,⟨(R Z563 u67 67),(R u10 Z2145 10),Z3758,(R Z563 u67 67)⟩,⟨Z1147,(R u48 Z2361 48),Z5620,Z1147⟩,⟨(R u96 Z1558 96),Z2781,(R (R (R (R Z7301 u13 13) u52 52) u77 77) u116 116),(R u96 Z1558 96)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z1976,Z3452,(R u85 (R u65 Z232 65) 85)⟩,⟨(R (R Z772 u77 77) u80 80),(R u99 Z2224 99),Z3860,(R (R Z772 u77 77) u80 80)⟩,⟨(R u96 Z1241 96),(R u48 Z2405 48),(R (R Z6742 u52 52) u116 116),(R u96 Z1241 96)⟩,⟨(R u96 Z1644 96),(R u113 Z2924 113),(R (R Z7487 u13 13) u77 77),(R u96 Z1644 96)⟩⟩,⟨⟨Z323,(R u48 Z2047 48),Z3561,Z323⟩,⟨(R Z934 u81 81),(R u48 Z2255 48),Z4953,(R Z934 u81 81)⟩,⟨(R (R Z1357 u74 74) u89 89),(R u48 Z2461 48),Z6891,(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z1760 u97 97),(R u123 (R Z3050 u115 115) 123),(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1892 u33 33) u53 53),Z3202,(R u65 Z67 65)⟩,⟨(R u10 Z475 10),Z2113,Z3701,(R u10 Z475 10)⟩,⟨Z1095,Z2329,Z5433,Z1095⟩,⟨(R u96 Z1458 96),(R u113 Z2712 113),(R (R Z7081 u13 13) u77 77),(R u96 Z1458 96)⟩⟩,⟨⟨Z187,Z1951,Z3337,Z187⟩,⟨(R Z590 u16 16),Z2167,Z3762,(R Z590 u16 16)⟩,⟨(R u85 (R u83 Z1185 83) 85),(R u112 Z2377 112),Z5628,(R u85 (R u83 Z1185 83) 85)⟩,⟨(R u32 Z1575 32),Z2785,(R (R Z7445 u13 13) u77 77),(R u32 Z1575 32)⟩⟩,⟨⟨Z249,(R u99 Z2014 99),Z3460,Z249⟩,⟨Z883,Z2228,Z3868,Z883⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R u48 Z2411 48),(R (R (R (R Z6787 u13 13) u52 52) u77 77) u116 116),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1652 96),(R u113 Z2936 113),(R (R Z7805 u52 52) u116 116),(R u96 Z1652 96)⟩⟩,⟨⟨(R Z348 u67 67),(R u112 Z2061 112),Z3619,(R Z348 u67 67)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R u112 Z2269 112),Z4984,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u123 (R u83 Z1395 83) 123),(R u112 Z2474 112),(R (R Z6939 u13 13) u77 77),(R u123 (R u83 Z1395 83) 123)⟩,⟨(R u99 Z1796 99),(R (R (R Z3077 u52 52) u59 59) u64 64),(R u99 Z1796 99),(R u99 Z1796 99)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1899,(R Z3210 u128 128),(R u1 Z89 1)⟩,⟨Z512,Z2128,Z3716,Z512⟩,⟨(R u85 Z1126 85),Z2342,Z5437,(R u85 Z1126 85)⟩,⟨(R u85 Z1507 85),(R u113 (R u85 Z2725 85) 113),Z7130,(R u85 Z1507 85)⟩⟩,⟨⟨(R Z192 u67 67),Z1956,Z3385,(R Z192 u67 67)⟩,⟨(R (R Z617 u74 74) u80 80),(R Z2188 u74 74),Z3826,(R (R Z617 u74 74) u80 80)⟩,⟨(R u32 Z1210 32),(R u112 Z2387 112),Z5636,(R u32 Z1210 32)⟩,⟨(R u96 Z1600 96),Z2840,(R (R (R (R Z7462 u13 13) u52 52) u77 77) u116 116),(R u96 Z1600 96)⟩⟩,⟨⟨Z287,Z2030,Z3467,Z287⟩,⟨Z922,(R u123 (R u99 Z2235 99) 123),Z3881,Z922⟩,⟨(R u25 (R u10 Z1315 10) 25),(R u112 Z2431 112),Z6843,(R u25 (R u10 Z1315 10) 25)⟩,⟨(R (R Z1733 u33 33) u50 50),Z2978,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩⟩,⟨⟨Z356,(R u112 Z2070 112),Z3635,Z356⟩,⟨(R u83 Z1017 83),(R u112 Z2280 112),Z5089,(R u83 Z1017 83)⟩,⟨(R u32 Z1430 32),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z7010 u52 52) u116 116),(R u32 Z1430 32)⟩,⟨Z1818,Z3105,Z1818,Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u99 Z1846 99),Z3156,(R u65 Z20 65)⟩,⟨(R Z403 u80 80),Z2083,Z3656,(R Z403 u80 80)⟩,⟨(R u85 Z1070 85),Z2295,Z5125,(R u85 Z1070 85)⟩,⟨(R u96 Z1445 96),(R u113 Z2553 113),Z7060,(R u96 Z1445 96)⟩⟩,⟨⟨(R Z162 u2 2),(R Z1922 u97 97),Z3323,(R Z162 u2 2)⟩,⟨Z545,(R Z2135 u97 97),Z3739,Z545⟩,⟨(R u85 Z1131 85),(R u48 Z2352 48),Z5442,(R u85 Z1131 85)⟩,⟨(R u96 Z1548 96),Z2750,(R (R Z7158 u52 52) u116 116),(R u96 Z1548 96)⟩⟩,⟨⟨(R u65 Z221 65),Z1971,Z3420,(R u65 Z221 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R u99 Z2217 99),Z3847,(R (R Z748 u13 13) u16 16)⟩,⟨(R u96 Z1235 96),(R u48 Z2402 48),(R (R Z6725 u52 52) u116 116),(R u96 Z1235 96)⟩,⟨(R u96 Z1607 96),(R (R (R Z2891 u116 116) u119 119) u128 128),(R (R (R (R Z7474 u13 13) u52 52) u77 77) u116 116),(R u96 Z1607 96)⟩⟩,⟨⟨Z300,(R u48 Z2041 48),Z3553,Z300⟩,⟨(R Z931 u81 81),(R u48 Z2249 48),Z4829,(R Z931 u81 81)⟩,⟨Z1351,(R u112 Z2436 112),(R (R Z6869 u52 52) u116 116),Z1351⟩,⟨Z1750,(R u123 Z3031 123),Z1750,Z1750⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1871,Z3191,(R u65 Z62 65)⟩,⟨(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3670,(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u85 (R Z1091 u81 81) 85),(R Z2319 u13 13),Z5418,(R u85 (R Z1091 u81 81) 85)⟩,⟨(R u96 Z1452 96),(R u113 Z2557 113),(R (R (R (R Z7076 u13 13) u52 52) u77 77) u116 116),(R u96 Z1452 96)⟩⟩,⟨⟨Z184,Z1931,Z3328,Z184⟩,⟨(R Z564 u67 67),(R u10 Z2146 10),Z3759,(R Z564 u67 67)⟩,⟨Z1148,(R u48 Z2363 48),Z5621,Z1148⟩,⟨(R u96 Z1559 96),Z2782,(R (R Z7304 u13 13) u77 77),(R u96 Z1559 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1977,Z3454,(R u65 Z233 65)⟩,⟨(R (R Z773 u77 77) u80 80),(R u123 Z2225 123),Z3861,(R (R Z773 u77 77) u80 80)⟩,⟨(R u96 Z1242 96),(R u48 Z2406 48),(R (R Z6764 u13 13) u77 77),(R u96 Z1242 96)⟩,⟨(R u96 Z1645 96),(R u113 Z2927 113),(R (R Z7742 u52 52) u116 116),(R u96 Z1645 96)⟩⟩,⟨⟨Z335,(R u48 Z2048 48),Z3596,Z335⟩,⟨(R u83 Z967 83),(R u48 Z2259 48),Z4959,(R u83 Z967 83)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z6895 u52 52) u116 116),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z1761 u97 97),(R u123 (R Z3051 u115 115) 123),(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1894 u33 33) u53 53),(R Z3205 u128 128),(R u65 Z68 65)⟩,⟨(R u10 Z478 10),Z2116,Z3703,(R u10 Z478 10)⟩,⟨Z1114,Z2333,Z5434,Z1114⟩,⟨Z1466,(R u113 Z2713 113),(R (R Z7089 u52 52) u116 116),Z1466⟩⟩,⟨⟨(R Z188 u67 67),Z1953,Z3339,(R Z188 u67 67)⟩,⟨(R (R Z612 u74 74) u80 80),Z2170,Z3763,(R (R Z612 u74 74) u80 80)⟩,⟨(R u85 (R u83 Z1186 83) 85),(R u112 Z2378 112),Z5630,(R u85 (R u83 Z1186 83) 85)⟩,⟨(R u32 Z1576 32),Z2786,(R (R Z7446 u13 13) u77 77),(R u32 Z1576 32)⟩⟩,⟨⟨Z262,(R u99 Z2016 99),Z3462,Z262⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u123 (R u99 Z2229 99) 123),Z3869,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R u112 Z2428 112),(R (R Z6790 u13 13) u77 77),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2946,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨(R Z349 u67 67),(R u112 Z2064 112),Z3620,(R Z349 u67 67)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u112 Z2273 112),Z4987,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u83 Z1403 83),(R u112 Z2477 112),(R (R (R (R Z6940 u13 13) u52 52) u77 77) u116 116),(R u83 Z1403 83)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R Z3078 u52 52) u64 64),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1905,(R (R Z3234 u59 59) u64 64),(R u1 Z90 1)⟩,⟨Z519,(R Z2130 u97 97),Z3719,Z519⟩,⟨(R u85 Z1127 85),(R Z2344 u77 77),Z5438,(R u85 Z1127 85)⟩,⟨(R (R Z1515 u77 77) u89 89),(R u113 (R u85 Z2726 85) 113),(R (R Z7131 u52 52) u116 116),(R (R Z1515 u77 77) u89 89)⟩⟩,⟨⟨Z194,Z1957,Z3393,Z194⟩,⟨(R (R Z695 u13 13) u16 16),Z2189,Z3829,(R (R Z695 u13 13) u16 16)⟩,⟨(R u32 Z1218 32),(R u112 Z2388 112),Z5643,(R u32 Z1218 32)⟩,⟨(R u96 Z1603 96),(R u55 Z2843 55),(R (R Z7463 u13 13) u77 77),(R u96 Z1603 96)⟩⟩,⟨⟨Z294,(R u48 Z2032 48),Z3488,Z294⟩,⟨Z924,Z2242,Z3882,Z924⟩,⟨(R u25 Z1316 25),(R u112 Z2432 112),Z6845,(R u25 Z1316 25)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z2984,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R Z377 u16 16),(R u112 Z2071 112),Z3637,(R Z377 u16 16)⟩,⟨(R u83 Z1018 83),(R u112 Z2281 112),Z5095,(R u83 Z1018 83)⟩,⟨(R u32 Z1431 32),(R u113 Z2507 113),(R (R Z7016 u52 52) u116 116),(R u32 Z1431 32)⟩,⟨(R Z1840 u35 35),Z3121,(R Z1840 u35 35),(R Z1840 u35 35)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u99 Z1848 99),Z3158,(R u65 Z21 65)⟩,⟨(R Z404 u80 80),Z2084,Z3660,(R Z404 u80 80)⟩,⟨(R u85 Z1071 85),Z2306,Z5209,(R u85 Z1071 85)⟩,⟨(R u96 Z1446 96),(R u113 Z2554 113),Z7061,(R u96 Z1446 96)⟩⟩,⟨⟨(R Z165 u2 2),(R Z1923 u97 97),Z3325,(R Z165 u2 2)⟩,⟨Z557,Z2136,Z3741,Z557⟩,⟨Z1134,(R u48 Z2359 48),Z5617,Z1134⟩,⟨(R u96 Z1549 96),Z2754,(R (R Z7160 u52 52) u116 116),(R u96 Z1549 96)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z1972,Z3434,(R u85 (R u65 Z226 65) 85)⟩,⟨(R Z749 u16 16),(R u123 Z2218 123),Z3848,(R Z749 u16 16)⟩,⟨(R u96 Z1236 96),(R u48 Z2403 48),(R (R Z6733 u13 13) u77 77),(R u96 Z1236 96)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z2892 u116 116) u128 128),(R (R (R (R Z7476 u13 13) u52 52) u77 77) u116 116),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩⟩,⟨⟨Z308,(R u48 Z2044 48),Z3559,Z308⟩,⟨(R Z932 u81 81),(R u48 Z2253 48),Z4834,(R Z932 u81 81)⟩,⟨(R (R Z1354 u74 74) u89 89),(R u112 Z2437 112),(R (R Z6871 u52 52) u116 116),(R (R Z1354 u74 74) u89 89)⟩,⟨Z1752,(R u123 (R Z3046 u115 115) 123),Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1873,Z3193,(R u65 Z64 65)⟩,⟨(R u10 Z471 10),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3675,(R u10 Z471 10)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z2326,Z5431,(R u85 (R Z1093 u81 81) 85)⟩,⟨(R u96 Z1456 96),(R u113 Z2558 113),(R (R Z7077 u13 13) u77 77),(R u96 Z1456 96)⟩⟩,⟨⟨Z185,Z1943,Z3333,Z185⟩,⟨(R u10 Z567 10),(R u10 Z2156 10),Z3760,(R u10 Z567 10)⟩,⟨(R u85 (R u83 Z1175 83) 85),(R u112 Z2375 112),Z5623,(R u85 (R u83 Z1175 83) 85)⟩,⟨(R u96 Z1560 96),Z2783,(R (R Z7371 u52 52) u116 116),(R u96 Z1560 96)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R u55 Z1993 55),Z3455,(R u85 (R u65 Z239 65) 85)⟩,⟨(R (R Z774 u77 77) u80 80),(R u99 Z2226 99),Z3863,(R (R Z774 u77 77) u80 80)⟩,⟨(R u96 Z1244 96),(R u48 Z2407 48),(R (R Z6773 u52 52) u116 116),(R u96 Z1244 96)⟩,⟨(R u96 Z1648 96),(R u123 (R u113 Z2930 113) 123),(R (R Z7797 u52 52) u116 116),(R u96 Z1648 96)⟩⟩,⟨⟨Z336,(R u48 Z2050 48),Z3613,Z336⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R u48 Z2260 48),Z4982,(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1360,(R u112 Z2472 112),(R (R Z6936 u13 13) u77 77),Z1360⟩,⟨(R Z1762 u97 97),Z3052,(R Z1762 u97 97),(R Z1762 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1896 u33 33) u53 53),(R Z3206 u128 128),(R u65 Z71 65)⟩,⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z2122,Z3704,(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u85 Z1122 85),Z2335,Z5435,(R u85 Z1122 85)⟩,⟨(R (R Z1490 u13 13) u21 21),(R u113 (R u85 Z2714 85) 113),Z7092,(R (R Z1490 u13 13) u21 21)⟩⟩,⟨⟨(R Z190 u67 67),Z1954,Z3352,(R Z190 u67 67)⟩,⟨(R (R Z613 u74 74) u80 80),(R Z2184 u74 74),Z3764,(R (R Z613 u74 74) u80 80)⟩,⟨(R u83 Z1191 83),(R u112 Z2385 112),Z5633,(R u83 Z1191 83)⟩,⟨(R u32 Z1582 32),(R u55 (R u51 Z2793 51) 55),(R (R (R (R Z7447 u13 13) u52 52) u77 77) u116 116),(R u32 Z1582 32)⟩⟩,⟨⟨Z277,(R u99 Z2021 99),Z3463,Z277⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u123 Z2231 123),Z3875,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R u112 Z2429 112),Z6841,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z1712,(R (R Z2970 u50 50) u57 57),Z1712,Z1712⟩⟩,⟨⟨(R Z352 u67 67),(R u112 Z2065 112),Z3632,(R Z352 u67 67)⟩,⟨Z989,(R u112 Z2275 112),Z4989,Z989⟩,⟨(R u123 (R u83 Z1404 83) 123),(R u112 Z2478 112),(R (R Z6943 u13 13) u77 77),(R u123 (R u83 Z1404 83) 123)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R u123 Z3081 123),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1911,(R (R Z3261 u119 119) u128 128),(R u1 Z99 1)⟩,⟨Z520,(R Z2131 u97 97),Z3722,Z520⟩,⟨(R u85 Z1128 85),(R Z2345 u77 77),Z5439,(R u85 Z1128 85)⟩,⟨Z1519,Z2734,Z7136,Z1519⟩⟩,⟨⟨(R u1 Z195 1),Z1958,Z3395,(R u1 Z195 1)⟩,⟨(R (R (R Z718 u74 74) u77 77) u80 80),(R (R Z2210 u35 35) u59 59),Z3830,(R (R (R Z718 u74 74) u77 77) u80 80)⟩,⟨(R u32 Z1221 32),(R u112 Z2389 112),Z5645,(R u32 Z1221 32)⟩,⟨(R u96 Z1604 96),(R u55 Z2844 55),(R (R Z7465 u13 13) u77 77),(R u96 Z1604 96)⟩⟩,⟨⟨Z295,(R u48 Z2035 48),Z3493,Z295⟩,⟨Z925,(R u48 Z2243 48),Z3885,Z925⟩,⟨(R u25 (R u10 Z1317 10) 25),(R u112 Z2433 112),Z6847,(R u25 (R u10 Z1317 10) 25)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z2989,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R Z378 u16 16),(R u112 Z2073 112),Z3639,(R Z378 u16 16)⟩,⟨(R u83 Z1021 83),(R u112 Z2285 112),Z5118,(R u83 Z1021 83)⟩,⟨(R u32 Z1432 32),(R u113 Z2508 113),Z7019,(R u32 Z1432 32)⟩,⟨(R (R Z1843 u35 35) u52 52),(R (R Z3130 u53 53) u57 57),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u99 Z1853 99),Z3163,(R u65 Z28 65)⟩,⟨(R Z405 u80 80),(R (R Z2105 u9 9) u33 33),Z3661,(R Z405 u80 80)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z2312,Z5238,(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u96 Z1450 96),(R u113 Z2555 113),Z7063,(R u96 Z1450 96)⟩⟩,⟨⟨Z179,Z1924,Z3326,Z179⟩,⟨(R Z559 u67 67),Z2144,Z3756,(R Z559 u67 67)⟩,⟨Z1139,(R u48 Z2360 48),Z5618,Z1139⟩,⟨(R u96 Z1556 96),Z2774,(R (R Z7162 u52 52) u116 116),(R u96 Z1556 96)⟩⟩,⟨⟨(R u65 Z227 65),Z1974,Z3451,(R u65 Z227 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R u123 (R u99 Z2223 99) 123),Z3854,(R (R Z771 u77 77) u80 80)⟩,⟨(R u96 Z1238 96),(R u48 Z2404 48),Z6738,(R u96 Z1238 96)⟩,⟨(R u96 Z1643 96),(R u123 (R u113 Z2921 113) 123),(R (R (R (R Z7478 u13 13) u52 52) u77 77) u116 116),(R u96 Z1643 96)⟩⟩,⟨⟨Z309,(R u48 Z2045 48),Z3560,Z309⟩,⟨(R Z933 u81 81),(R u48 Z2254 48),Z4906,(R Z933 u81 81)⟩,⟨(R (R Z1356 u74 74) u89 89),(R u48 Z2456 48),(R (R Z6886 u13 13) u77 77),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z1759 u97 97),(R u123 (R Z3049 u115 115) 123),(R Z1759 u97 97),(R Z1759 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1880,Z3194,(R u65 Z65 65)⟩,⟨(R u10 Z472 10),Z2110,Z3697,(R u10 Z472 10)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z2327,Z5432,(R u85 (R Z1094 u81 81) 85)⟩,⟨(R u96 Z1457 96),(R Z2574 u116 116),(R (R Z7079 u13 13) u77 77),(R u96 Z1457 96)⟩⟩,⟨⟨Z186,Z1946,Z3335,Z186⟩,⟨(R u10 Z568 10),Z2165,Z3761,(R u10 Z568 10)⟩,⟨(R u83 Z1180 83),(R u112 Z2376 112),Z5625,(R u83 Z1180 83)⟩,⟨(R u96 Z1561 96),Z2784,(R (R (R (R Z7405 u13 13) u52 52) u77 77) u116 116),(R u96 Z1561 96)⟩⟩,⟨⟨Z247,(R u99 Z2004 99),Z3458,Z247⟩,⟨(R Z775 u80 80),(R u123 Z2227 123),Z3866,(R Z775 u80 80)⟩,⟨(R u96 Z1245 96),(R u48 Z2410 48),(R (R Z6783 u13 13) u77 77),(R u96 Z1245 96)⟩,⟨(R u96 Z1649 96),(R u123 (R u113 Z2933 113) 123),(R (R Z7803 u52 52) u116 116),(R u96 Z1649 96)⟩⟩,⟨⟨(R Z347 u67 67),(R u112 Z2058 112),Z3614,(R Z347 u67 67)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u48 Z2261 48),Z4983,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u83 Z1394 83),(R u112 Z2473 112),(R (R Z6938 u13 13) u77 77),(R u83 Z1394 83)⟩,⟨(R Z1763 u97 97),(R (R (R Z3073 u52 52) u59 59) u64 64),(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z1897 u33 33) u53 53),(R Z3207 u128 128),(R Z87 u74 74)⟩,⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z2125,Z3706,(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u85 Z1125 85),Z2338,Z5436,(R u85 Z1125 85)⟩,⟨(R u85 Z1501 85),(R u113 Z2724 113),Z7129,(R u85 Z1501 85)⟩⟩,⟨⟨(R Z191 u67 67),Z1955,Z3359,(R Z191 u67 67)⟩,⟨(R (R Z614 u74 74) u80 80),(R Z2185 u74 74),Z3823,(R (R Z614 u74 74) u80 80)⟩,⟨(R u32 Z1206 32),(R u112 Z2386 112),Z5634,(R u32 Z1206 32)⟩,⟨(R u96 Z1599 96),(R u55 Z2795 55),(R (R Z7452 u13 13) u77 77),(R u96 Z1599 96)⟩⟩,⟨⟨Z286,(R Z2027 u119 119),Z3464,Z286⟩,⟨Z921,(R u123 (R u99 Z2232 99) 123),Z3880,Z921⟩,⟨Z1307,(R u112 Z2430 112),(R (R Z6842 u52 52) u116 116),Z1307⟩,⟨Z1723,(R (R Z2971 u50 50) u57 57),Z1723,Z1723⟩⟩,⟨⟨Z354,(R u112 Z2067 112),Z3633,Z354⟩,⟨(R u83 Z1016 83),(R u112 Z2279 112),Z5022,(R u83 Z1016 83)⟩,⟨(R u123 (R u83 Z1406 83) 123),(R u112 Z2481 112),Z6993,(R u123 (R u83 Z1406 83) 123)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R Z3104 u116 116) u128 128),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩⟩⟩,⟨⟨⟨Z141,(R Z1919 u97 97),Z3317,Z141⟩,⟨Z522,(R Z2133 u97 97),Z3733,Z522⟩,⟨(R u85 Z1129 85),Z2348,Z5440,(R u85 Z1129 85)⟩,⟨(R u96 Z1546 96),Z2748,(R (R Z7146 u52 52) u116 116),(R u96 Z1546 96)⟩⟩,⟨⟨(R u1 Z201 1),Z1959,Z3399,(R u1 Z201 1)⟩,⟨(R (R (R Z720 u74 74) u77 77) u80 80),(R Z2211 u35 35),Z3831,(R (R (R Z720 u74 74) u77 77) u80 80)⟩,⟨(R u96 Z1229 96),(R u112 Z2390 112),Z5648,(R u96 Z1229 96)⟩,⟨(R u96 Z1605 96),(R (R Z2866 u52 52) u64 64),(R (R (R (R Z7468 u13 13) u52 52) u77 77) u116 116),(R u96 Z1605 96)⟩⟩,⟨⟨Z296,(R u48 Z2038 48),Z3495,Z296⟩,⟨Z928,(R u48 Z2247 48),Z3886,Z928⟩,⟨(R u10 Z1327 10),(R u112 Z2434 112),(R (R Z6857 u52 52) u116 116),(R u10 Z1327 10)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z2993,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R Z379 u16 16),(R u112 Z2074 112),Z3641,(R Z379 u16 16)⟩,⟨(R u83 Z1023 83),(R u112 Z2286 112),Z5119,(R u83 Z1023 83)⟩,⟨(R u96 Z1440 96),(R u113 Z2515 113),(R (R Z7022 u52 52) u116 116),(R u96 Z1440 96)⟩,⟨(R Z1844 u52 52),Z3134,(R Z1844 u52 52),(R Z1844 u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12137 ok12137)
