import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s43018 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3391773) (lf 9002893904764476096550) (lf 1106053)) (node (lf 1026919682362613892) (lf 7896044216647034552344) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1515681) (lf 9150666037728258162766) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 6125012661583527231496) (lf 761945) (lf 761945))) (node (node (lf 24740957921293) (lf 3342667) (lf 24740957921293) (lf 24740957921293)) (node (lf 102815948431499) (lf 8043564129339985739806) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147913) (lf 765700456734605324) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063144) (lf 6272640659568023879692) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 82209907429036952849072140) (lf 3416479) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686383) (lf 9298140890235679752232) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300559) (lf 141303753916436) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135043461982617780) (lf 9002776797980024717326) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120407194820747) (lf 9298059812248247402512) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685107371) (lf 9372026952319524274228) (lf 12685107371) (lf 12685107371)) (node (lf 8120901717) (lf 1157532867782803498) (lf 8120901717) (lf 8120901717)) (node (lf 139104664395965) (lf 7453223280784909303834) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 7453376411968333201450) (lf 11208351879)) (node (lf 127005875298439) (lf 7379409283991684235292) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377215173) (lf 9372081016405773746266) (lf 125908377215173) (lf 125908377215173)) (node (lf 1777873) (lf 9076545756577952743432) (lf 1777873) (lf 1777873))) (node (node (lf 95118293082253) (lf 3228003) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 7600977379558972555294) (lf 95119232770189) (lf 95119232770189)) (node (lf 181424653697099) (lf 88520215658510) (lf 181424653697099) (lf 181424653697099)) (node (lf 16174915757) (lf 9002893890470824935436) (lf 16174915757) (lf 16174915757))) (node (node (lf 18388041748) (lf 9150269686876188377104) (lf 18388041748) (lf 18388041748)) (node (lf 64324987297813) (lf 9371873825534146887724) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 909811792090505242) (lf 5436448785) (lf 5436448785)) (node (lf 136905775308983) (lf 9076897040647423164430) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 85837127663781805736230924) (lf 5829873772398985314328) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107373) (lf 9371864826031473524794) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1157536168062566468) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 9076563780872066908186) (lf 1056881) (lf 1056881)))) (node (node (node (lf 84122371432583) (lf 3457325) (lf 9076707919149887209540) (lf 84122371432583)) (node (lf 89462576903014139050622984) (lf 7600842270470639566876) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 179226167279687) (lf 88519813005320) (lf 179226167279687) (lf 179226167279687)) (node (lf 1876165) (lf 639588114242846732) (lf 1876165) (lf 1876165))) (node (node (lf 43433863553039) (lf 3408241) (lf 43433863553039) (lf 43433863553039)) (node (lf 25841409253391) (lf 8043555127638289121320) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 909815644944941070) (lf 42336231399437) (lf 42336231399437)) (node (lf 201219084238894) (lf 891790796242714638) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 100066162573446) (lf 7600770206279531741200) (lf 100066162573446) (lf 100066162573446)) (node (lf 16577405111) (lf 7600959373956556062766) (lf 16577405111) (lf 16577405111)) (node (lf 14631485652) (lf 765702107411333156) (lf 14631485652) (lf 14631485652)) (node (lf 113643749955258445145505848) (lf 765703198936973332) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10671579279) (lf 6346391613663047041048) (lf 10671579279) (lf 10671579279)) (node (lf 8523341879) (lf 8855355999663247949896) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 1157559258209747018) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 6272640672762163413028) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7379454313395251101828) (lf 3293509) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160329) (lf 9298140883638609985564) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964805) (lf 1044923633363648520) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 1098955282677137420) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124955787) (lf 3342711) (lf 113810124955787) (lf 113810124955787)) (node (lf 792729753094504590) (lf 9371783751342576058408) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 114912724033677) (lf 141298653020180) (lf 114912724033677) (lf 114912724033677)) (node (lf 64329148440629) (lf 7231862345302922264590) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 32437673631771) (lf 7822203192758487072784) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639513) (lf 9371900848231422787630) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907527) (lf 765703206922960934) (lf 65427317907527) (lf 65427317907527)) (node (lf 8389353531) (lf 1098986069003108372) (lf 8389353531) (lf 8389353531))) (node (node (lf 29140078370853) (lf 7379454317788934766616) (lf 29140078370853) (lf 29140078370853)) (node (lf 499769) (lf 9372026963314640552008) (lf 499769) (lf 499769)) (node (lf 8523604055) (lf 7305550239107557474312) (lf 8523604055) (lf 8523604055)) (node (lf 3408145) (lf 7453376408669798318116) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 9463472261) (lf 3359007) (lf 9076689888258703278118) (lf 9463472261)) (node (lf 1324087980348211239) (lf 8043681219631762702360) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105505) (lf 9372062995410194464846) (lf 2105505) (lf 2105505)) (node (lf 729121) (lf 7453178234893030866952) (lf 729121) (lf 729121))) (node (node (lf 1206988891270283277) (lf 3539285) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1053937981860438154) (lf 8043591150937750011934) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595131529) (lf 1157532865769537548) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052578913616040) (lf 8560036924712169029644) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 97316511015053) (lf 3383707) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879653521) (lf 9298275998224501112872) (lf 11879653521) (lf 11879653521)) (node (lf 122609439694991) (lf 1157515274522755098) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528440377431) (lf 8560172033800502018062) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 981871590655615114) (lf 7822347307946563190800) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325083) (lf 9371873831031705026614) (lf 12819325083) (lf 12819325083)) (node (lf 8120901657) (lf 909820588183601185) (lf 8120901657) (lf 8120901657)) (node (lf 8523800671) (lf 6272640667264605274138) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 13356032135) (lf 3326247) (lf 8560199070791429079082) (lf 13356032135)) (node (lf 1035927981128999046) (lf 8855148809891132719132) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 117111747289221) (lf 9372081032898448162936) (lf 117111747289221) (lf 117111747289221)) (node (lf 1712289) (lf 8560054936911655288840) (lf 1712289) (lf 1712289))) (node (node (lf 112710479093893) (lf 3178857) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 8855364983772758523934) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813212455051) (lf 738668406630522894) (lf 113813212455051) (lf 113813212455051)) (node (lf 1135039063198040236) (lf 9076689873965052117004) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 29139004497941) (lf 6198808649475800924176) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058213) (lf 9372080991117006307372) (lf 12685058213) (lf 12685058213)) (node (lf 14027448525) (lf 1044919782924886042) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371723958) (lf 891797393312530452) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 846764701413228684) (lf 6641530511643681980440) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058205) (lf 9371873833230728282170) (lf 12685058205) (lf 12685058205)) (node (lf 14832853147) (lf 909835981346619425) (lf 14832853147) (lf 14832853147)) (node (lf 2105585) (lf 9002893898167406329882) (lf 2105585) (lf 2105585)))) (node (node (node (lf 84122371432581) (lf 3522871) (lf 8560199086184591867974) (lf 84122371432581)) (node (lf 101716168335525) (lf 9371765730346996776988) (lf 101716168335525) (lf 101716168335525)) (node (lf 113812943986823) (lf 1157515273314795528) (lf 113812943986823) (lf 113812943986823)) (node (lf 15369543845) (lf 7305550241306580729868) (lf 15369543845) (lf 15369543845))) (node (node (lf 1216014783430656015) (lf 3506545) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 34637770711055) (lf 7822203205952626606120) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249052440094493458444) (lf 1098966829294845966) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13577380161131920359472) (lf 1107963581577723918) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 117659959279750) (lf 6420223621556246741008) (lf 117659959279750) (lf 117659959279750)) (node (lf 1564855) (lf 7600977388355065577518) (lf 1564855) (lf 1564855)) (node (lf 1744981) (lf 1157532867380150308) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 1044926379994693652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14966579343) (lf 7379409281792660979736) (lf 14966579343) (lf 14966579343)) (node (lf 12819325103) (lf 9298086864632337252424) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 1157560360539963508) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 8560036937906308562980) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597722763) (lf 3227975) (lf 9597722763) (lf 9597722763)) (node (lf 8560118005452542083208) (lf 9372080982320913285148) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964745) (lf 639588115115261964) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404873) (lf 6272586616372495335436) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600770206283894702214) (lf 3449251) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288719405) (lf 8855337967672552390696) (lf 3288719405) (lf 3288719405)) (node (lf 14832738445) (lf 108862456250388) (lf 14832738445) (lf 14832738445)) (node (lf 68727329169461) (lf 9002749776382260445198) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738724379) (lf 9371729694952907980816) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 8855419035764380090414) (lf 16711622839) (lf 16711622839)) (node (lf 1777879) (lf 891803996489564198) (lf 1777879) (lf 1777879)) (node (lf 7718264891) (lf 1098987168514752532) (lf 7718264891) (lf 7718264891))) (node (node (lf 160532187643941) (lf 7895981166252251250712) (lf 160532187643941) (lf 160532187643941)) (node (lf 401441) (lf 8043708269816829296716) (lf 401441) (lf 401441)) (node (lf 14967070935) (lf 9076437670186895654920) (lf 14967070935) (lf 14967070935)) (node (lf 3522833) (lf 9002920925262728740900) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 13221601413) (lf 3490079) (lf 9003056034351061729318) (lf 13221601413)) (node (lf 161631833538599) (lf 9371873814539030609944) (lf 161631833538599) (lf 161631833538599)) (node (lf 1459212463857270853) (lf 9372081013107238862932) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827033) (lf 6125057697579801018376) (lf 1827033) (lf 1827033))) (node (node (lf 95117487743115) (lf 3408225) (lf 95117487743115) (lf 95117487743115)) (node (lf 24741897609229) (lf 7822257243650597011486) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 1157533965281181708) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980517099) (lf 7305676342096147333132) (lf 16980517099) (lf 16980517099))) (node (node (lf 97316510998665) (lf 6346364587667236257808) (lf 97316510998665) (lf 97316510998665)) (node (lf 12550856885) (lf 7600842279266732589100) (lf 12550856885) (lf 12550856885)) (node (lf 936862535504150670) (lf 765700457674129434) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 69826975260759) (lf 8560181040999756775438) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1286173) (lf 9298086833846011674640) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 9372026953419035902006) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 1157552658992398378) (lf 14564384921) (lf 14564384921)) (node (lf 140754603131102) (lf 8560036932408750424090) (lf 140754603131102) (lf 140754603131102)))) (node (node (node (lf 40134926016521) (lf 3522857) (lf 9076843012845057409066) (lf 40134926016521)) (node (lf 31338833174565) (lf 7379454319987958022172) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878649892996) (lf 93469293944874) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1925349) (lf 7453367386077380771848) (lf 1925349) (lf 1925349))) (node (node (lf 7526974222789667537028) (lf 3162479) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12684992677) (lf 8043744273325080887326) (lf 12684992677) (lf 12684992677)) (node (lf 120410416439435) (lf 1157516373229092878) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039062795190444) (lf 9003056020057410568204) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 10182981059645553180693) (lf 8043483056850111528976) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1098981675520925860) (lf 7896026214343152943150) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027432137) (lf 1098966830100152346) (lf 14027432137) (lf 14027432137)) (node (lf 2039929) (lf 747687700647411732) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224588) (lf 7600761203478323494936) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091037) (lf 9298140900131284402234) (lf 16980091037) (lf 16980091037)) (node (lf 999920078253801626) (lf 1044943976006484038) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3285391) (lf 9002902905366661087258) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187370117) (lf 3473729) (lf 9076843028238220197958) (lf 110511187370117)) (node (lf 101716168335497) (lf 7527172387765978988572) (lf 101716168335497) (lf 101716168335497)) (node (lf 127007486173319) (lf 765700456466169864) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781959) (lf 693631310173995020) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387275) (lf 3277173) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510351) (lf 9371729708147047514152) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082829) (lf 88521021014036) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789224625) (lf 7231817309306648477710) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028833030774804) (lf 6420241635954756255760) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 2023607) (lf 9371864819434403758126) (lf 2023607) (lf 2023607)) (node (lf 14564368581) (lf 909817295487451172) (lf 14564368581) (lf 14564368581)) (node (lf 9445854497302812229816) (lf 891806189405683732) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270365) (lf 7895918115857467949080) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 9371900862525073948744) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 7305541231908302716936) (lf 16980353237) (lf 16980353237)) (node (lf 3195149) (lf 7305676355290286866468) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10403045515) (lf 3457353) (lf 10403045515) (lf 10403045515)) (node (lf 32438747504683) (lf 6862963501421172195358) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485861384) (lf 141296639574028) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 9002704739286475030540) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7600842271574514024582) (lf 3187075) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3288702993) (lf 9371864816135868874792) (lf 3288702993) (lf 3288702993)) (node (lf 5302214727) (lf 111059332055060) (lf 5302214727) (lf 5302214727)) (node (lf 13724936101522781667380) (lf 7305658328797149446158) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 6107389979) (lf 8043618164838932889616) (lf 6107389979) (lf 6107389979)) (node (lf 12416524441) (lf 9298239972726016966702) (lf 12416524441) (lf 12416524441)) (node (lf 1827031) (lf 1044926383820439590) (lf 1827031) (lf 1827031)) (node (lf 1702428836518117434) (lf 1107996566926999572) (lf 1702428836518117434) (lf 1702428836518117434))) (node (node (lf 99517145063557) (lf 7527055291976643887128) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564849) (lf 9371900864724097204300) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 765686706262409224) (lf 14967038159) (lf 14967038159)) (node (lf 3277077) (lf 9076897052742051069988) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1122439) (lf 3260709) (lf 7453367404769078444074) (lf 1122439)) (node (lf 127005875314855) (lf 6198817663272125448220) (lf 127005875314855) (lf 127005875314855)) (node (lf 178126521466949) (lf 9298239996915272777818) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810649) (lf 6272640657369000624136) (lf 1810649) (lf 1810649))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068316686594672508940) (lf 7822320294045380313118) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1663051) (lf 1157552656979132428) (lf 1663051) (lf 1663051)) (node (lf 16980467885) (lf 9076563773175485513740) (lf 16980467885) (lf 16980467885))) (node (node (lf 7674638256168252850316) (lf 7379382255796850196496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1523894) (lf 8043618180232095678508) (lf 1523894) (lf 1523894)) (node (lf 5436465229) (lf 1157532866709061658) (lf 5436465229) (lf 5436465229)) (node (lf 13798705064518622036022) (lf 9002920913168100835342) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 85835946946058649289785356) (lf 9371927853336512643088) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094009373) (lf 9150485882748046737466) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 1157560355573907498) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 7305676349792728727578) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188989886728896521) (lf 3309867) (lf 9002902928456405270596) (lf 1188989886728896521)) (node (lf 57727649128487) (lf 7527046286976412385308) (lf 57727649128487) (lf 57727649128487)) (node (lf 47834058006599) (lf 725156514947497992) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 9076707886164538376200) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582788) (lf 3285391) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1433647) (lf 9371927861033094037534) (lf 1433647) (lf 1433647)) (node (lf 1053962173263995018) (lf 882794047180668942) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 8523472943) (lf 738668406630416398) (lf 8523472943) (lf 8523472943))) (node (node (lf 14429659271) (lf 6420178585559972954128) (lf 14429659271) (lf 14429659271)) (node (lf 1396149973103861798) (lf 8043618181331607306286) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 14027399313) (lf 747687700647411745) (lf 14027399313) (lf 14027399313)) (node (lf 66528306077785) (lf 909817289648668692) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10551960966121102983182) (lf 9150287705672744402968) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 4228341791) (lf 9372026955618059157562) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 1157560357452955718) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 9076707896060143026202) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261177481) (lf 3178821) (lf 9076897073632771997770) (lf 110512261177481)) (node (lf 128104984289445) (lf 9371873816738053865500) (lf 128104984289445) (lf 128104984289445)) (node (lf 1035945575462789254) (lf 891801246032773128) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1908841) (lf 882782497342128140) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 3211639) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105904783) (lf 8043618178033072422952) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832738507) (lf 141298384551956) (lf 14832738507) (lf 14832738507)) (node (lf 974963) (lf 9002704740385986658318) (lf 974963) (lf 974963))) (node (node (lf 14563877001) (lf 9371720687753653223440) (lf 14563877001) (lf 14563877001)) (node (lf 8120639543) (lf 8855364992568851546158) (lf 8120639543) (lf 8120639543)) (node (lf 16443416773) (lf 1157559255659610148) (lf 16443416773) (lf 16443416773)) (node (lf 8523849819) (lf 1107978974740693012) (lf 8523849819) (lf 8523849819))) (node (node (lf 1319069) (lf 9297870665461944008728) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 9150566955237920948296) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 5682236760618164142088) (lf 16980353181) (lf 16980353181)) (node (lf 3162383) (lf 9076563786369625047076) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13624369291) (lf 3195211) (lf 13624369291) (lf 13624369291)) (node (lf 163831125213227) (lf 7379481342685233922078) (lf 163831125213227) (lf 163831125213227)) (node (lf 110514274869385) (lf 1157515273583230988) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803241) (lf 7305649320498383061004) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44531361898509) (lf 3277179) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583703057) (lf 8855392010868080934952) (lf 7583703057) (lf 7583703057)) (node (lf 6375989319) (lf 141303619682324) (lf 6375989319) (lf 6375989319)) (node (lf 136905641074869) (lf 7231889366900686536718) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102814874558603) (lf 7600959357463881646096) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094124075) (lf 9371765743541136310324) (lf 4094124075) (lf 4094124075)) (node (lf 16577650887) (lf 1107976778603741222) (lf 16577650887) (lf 16577650887)) (node (lf 8389566525) (lf 6125057707475405668378) (lf 8389566525) (lf 8389566525))) (node (node (lf 125906229502117) (lf 7379508360984463310872) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548465) (lf 9372081008709192351820) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 1044909887320129544) (lf 14966972575) (lf 14966972575)) (node (lf 3473689) (lf 9002776811174164250662) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 1138821) (lf 3440925) (lf 9076680881059448520742) (lf 1138821)) (node (lf 1026919682631049348) (lf 8043618169236979400728) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 2105529) (lf 9298239990318203011150) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 6272586614173472079880) (lf 761937) (lf 761937))) (node (node (lf 42333143965709) (lf 3391821) (lf 42333143965709) (lf 42333143965709)) (node (lf 129205167038635) (lf 8855220868584682405918) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035269) (lf 1157518572118163468) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 7231871351402665394188) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 82209907429036952849072136) (lf 3441021) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879686313) (lf 9150666016837537234984) (lf 11879686313) (lf 11879686313)) (node (lf 114912858267791) (lf 738675003700289562) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117027413064843444) (lf 9076563774274997141518) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 120409073901723) (lf 9371846788543219826704) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107355) (lf 9372080995515052818484) (lf 12685107355) (lf 12685107355)) (node (lf 5973385241) (lf 891806189405683745) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609204125884) (lf 8560027925209495666714) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 8560181056392919564330) (lf 13355835527)) (node (lf 819750800968704134) (lf 7600770212876601507868) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 117111478853765) (lf 9298276037806919712880) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105561) (lf 7231889363602151653384) (lf 2105561) (lf 2105561))) (node (node (lf 112710479126669) (lf 3260771) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611234469) (lf 8043699237328807100446) (lf 11611234469) (lf 11611234469)) (node (lf 181425459003467) (lf 141296773791758) (lf 181425459003467) (lf 181425459003467)) (node (lf 15369609389) (lf 7453376395475658784780) (lf 15369609389) (lf 15369609389))) (node (node (lf 1946361877) (lf 9297843639466133225488) (lf 1946361877) (lf 1946361877)) (node (lf 11363716799950966136868) (lf 8855419034664868462636) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965257) (lf 909815645750247450) (lf 7583965257) (lf 7583965257)) (node (lf 140204310192311) (lf 738675003700232212) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 103914386186381) (lf 6198808653873847435288) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107357) (lf 8043708259921224646714) (lf 12685107357) (lf 12685107357)) (node (lf 6376087627) (lf 1157552660737228868) (lf 6376087627) (lf 6376087627)) (node (lf 2105599) (lf 7305793443383040573466) (lf 2105599) (lf 2105599)))) (node (node (node (lf 92918464454791) (lf 3506477) (lf 9003056050843736145988) (lf 92918464454791)) (node (lf 89464347826477860678582280) (lf 8043564128240474112028) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 179226167328839) (lf 141296371138568) (lf 179226167328839) (lf 179226167328839)) (node (lf 1876133) (lf 5682236762817187397644) (lf 1876133) (lf 1876133))) (node (node (lf 43433863667727) (lf 3441009) (lf 43433863667727) (lf 43433863667727)) (node (lf 3154468903) (lf 7379481348182792060968) (lf 3154468903) (lf 3154468903)) (node (lf 51132458639373) (lf 1157536164438687758) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 909805195020632078) (lf 1974385) (lf 1974385))) (node (node (lf 117658348617862) (lf 8043492064049366286352) (lf 117658348617862) (lf 117658348617862)) (node (lf 12416639143) (lf 8855337970971087274030) (lf 12416639143) (lf 12416639143)) (node (lf 1753300) (lf 1157518573728776228) (lf 1753300) (lf 1753300)) (node (lf 113643749955257345633878072) (lf 882796790993436692) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 122606218076303) (lf 6420178589958019465240) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 9371864833728054919240) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 1157560357721391178) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 7231871364596804927524) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7379454317793297612932) (lf 3342661) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6789194545579406164104) (lf 9371927859933582409756) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259987013) (lf 1157552656710696968) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361844068098088) (lf 1107962482066096140) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 113811198697611) (lf 3375481) (lf 113811198697611) (lf 113811198697611)) (node (lf 855780697969082510) (lf 7600959370658021179432) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14027432077) (lf 107762944606228) (lf 14027432077) (lf 14027432077)) (node (lf 68727597867093) (lf 7305649321597894688782) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859676187) (lf 7895990169053459496976) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639157) (lf 8855401021365870575662) (lf 12416639157) (lf 12416639157)) (node (lf 1540295950055702615) (lf 1157518573862993958) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 8523767899) (lf 1107993268392067092) (lf 8523767899) (lf 8523767899))) (node (node (lf 1315079681447624741) (lf 7379472332187444281368) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 499761) (lf 9298276015816687157320) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 7453124191697502322696) (lf 6376054815) (lf 6376054815)) (node (lf 3440913) (lf 8560181053094384680996) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 11074084997) (lf 3408159) (lf 8560199068592405823526) (lf 11074084997)) (node (lf 1324087980348211239) (lf 9298059816646293913624) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 9445588753034933305504) (lf 9372081009808703979598) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 663585) (lf 8559982879317617229832) (lf 663585) (lf 663585))) (node (node (lf 1207006483456327693) (lf 3424599) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1053944578930204810) (lf 8043600158137004769310) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 128107132035209) (lf 891789696731193356) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925323) (lf 9002758782482003574796) (lf 1925323) (lf 1925323))) (node (node (lf 114908697059469) (lf 5756068777307456864272) (lf 114908697059469) (lf 114908697059469)) (node (lf 16174686377) (lf 9372062974519473537064) (lf 16174686377) (lf 16174686377)) (node (lf 122609439662223) (lf 747686059164614682) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511255) (lf 9002893891570336563214) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 981886983952629915) (lf 7896134284241535614992) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12550758555) (lf 9371900852629469298742) (lf 12550758555) (lf 12550758555)) (node (lf 14564384981) (lf 909820594022334506) (lf 14564384981) (lf 14564384981)) (node (lf 8523800639) (lf 7231871359099246788634) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1122313) (lf 3424553) (lf 9002920928561263624234) (lf 1122313)) (node (lf 1035927981531652230) (lf 9297870667660967264284) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377182341) (lf 88520082333708) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445732885817342951584) (lf 9002776794681489833992) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112711552835717) (lf 3211625) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686309) (lf 9150512888952648220702) (lf 11879686309) (lf 11879686309)) (node (lf 129207314784459) (lf 738678859104550926) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080992568731861164) (lf 8560199054298754662412) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 46731190542357) (lf 6420169578360718196752) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443220149) (lf 7379508373079091216430) (lf 16443220149) (lf 16443220149)) (node (lf 14027448521) (lf 1044923634571608090) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371592886) (lf 909811792090447892) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 990879889489084556) (lf 6862891440528599253016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16980091061) (lf 9371909862027747311674) (lf 16980091061) (lf 16980091061)) (node (lf 14967070923) (lf 909835987185123398) (lf 14967070923) (lf 14967070923)) (node (lf 3187075) (lf 9076680874462378754074) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92918464454789) (lf 3350935) (lf 9002920943954426413126) (lf 92918464454789)) (node (lf 92919941079177) (lf 7527109337371195686940) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 747686057956655112) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 8559928838321111941132) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593105864873607183) (lf 3539313) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 4228243495) (lf 7895990182247599030312) (lf 4228243495) (lf 4228243495)) (node (lf 12249052440094493409292) (lf 1157559254183215118) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175145169) (lf 6051225688587089690638) (lf 16175145169) (lf 16175145169))) (node (node (lf 1253401) (lf 7379454313390888255504) (lf 1253401) (lf 1253401)) (node (lf 16577454263) (lf 8855355985369596788782) (lf 16577454263) (lf 16577454263)) (node (lf 64327403610181) (lf 891802890870751265) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641238745) (lf 1098969576328445972) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8191210140627843104910) (lf 7526983234382605828120) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 9371873840927309676616) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 630578715964833800) (lf 16980353243) (lf 16980353243)) (node (lf 3293449) (lf 9002758795676143108132) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10403029131) (lf 3260743) (lf 10403029131) (lf 10403029131)) (node (lf 8560118009301034123400) (lf 6346436652957855711262) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 725157614727577612) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404841) (lf 7305604284502109274124) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7600842263877932630150) (lf 3473785) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288719377) (lf 9150485872852442087464) (lf 3288719377) (lf 3288719377)) (node (lf 8117504253868195217548) (lf 141300532297748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13724936103172250681428) (lf 9076536752677232869390) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3959676955) (lf 7379508356586416799760) (lf 3959676955) (lf 3959676955)) (node (lf 12416622761) (lf 9298140893534214635566) (lf 12416622761) (lf 12416622761)) (node (lf 14564384967) (lf 1157533967026012198) (lf 14564384967) (lf 14564384967)) (node (lf 1702429936701030490) (lf 1107994367903711252) (lf 1702429936701030490) (lf 1702429936701030490))) (node (node (lf 160532187676709) (lf 8043555118842196099096) (lf 160532187676709) (lf 160532187676709)) (node (lf 96718788214909369626001440) (lf 8855365009061525962828) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 693629111150739464) (lf 14967070927) (lf 14967070927)) (node (lf 3424531) (lf 9076707901557701165092) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 13221798021) (lf 3178789) (lf 9076843010646034153510) (lf 13221798021)) (node (lf 100617059377319) (lf 9371927857734559154200) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459212463857270853) (lf 9150666042126304673878) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827025) (lf 6272631650169745866760) (lf 1827025) (lf 1827025))) (node (node (lf 112709673787531) (lf 3440993) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538124849165) (lf 8043618172535514284062) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262138234951729288) (lf 909815644810723340) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175161549) (lf 7453250294686092181516) (lf 16175161549) (lf 16175161549))) (node (node (lf 114908697043081) (lf 6420151563962208682000) (lf 114908697043081) (lf 114908697043081)) (node (lf 12483739828) (lf 8855220876281263800364) (lf 12483739828) (lf 12483739828)) (node (lf 999913480378728590) (lf 765696607705710618) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69826975031351) (lf 9002902898769591320590) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15944730714125) (lf 9371873810140984098832) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107771) (lf 9372062982216054931510) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 1098971775351734305) (lf 14564368585) (lf 14564368585)) (node (lf 140754603131070) (lf 9002758790178584969242) (lf 140754603131070) (lf 140754603131070)))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 9076897056040585953322) (lf 40134926082057)) (node (lf 22542605918217) (lf 9371702679952213475356) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276696404100) (lf 141302814277665) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1925351) (lf 9076680864566774104072) (lf 1925351) (lf 1925351))) (node (node (lf 7527046280383705464964) (lf 3211631) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611185293) (lf 8855419026968287068190) (lf 11611185293) (lf 11611185293)) (node (lf 1053962173398221003) (lf 765690004797399054) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8523751503) (lf 9076842996352382992396) (lf 8523751503) (lf 8523751503))) (node (node (lf 12282224793) (lf 9371648630159615164432) (lf 12282224793) (lf 12282224793)) (node (lf 1499191) (lf 9150404811357684154414) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 1157559254988521498) (lf 16174948557) (lf 16174948557)) (node (lf 66528440393833) (lf 765702099425329172) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 7895909108658213191704) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 9371927876426256826426) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1157552660871446598) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 9076689881661633511450) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261111941) (lf 3506497) (lf 9076897071433748742214) (lf 110512261111941)) (node (lf 128105521160359) (lf 9371846795140289593372) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575865450695) (lf 1157518571849728008) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16577781927) (lf 738667307118788620) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431691) (lf 3309941) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318524477583) (lf 7379508369780556333096) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793849541) (lf 90170758299668) (lf 121509793849541) (lf 121509793849541)) (node (lf 1153054011328954544) (lf 7305604285601620901902) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10330573028833030774792) (lf 7379472327789397770256) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292327) (lf 7822347324439237607470) (lf 12819292327) (lf 12819292327)) (node (lf 16443449557) (lf 1157536165915082788) (lf 16443449557) (lf 16443449557)) (node (lf 9445854497302006923448) (lf 909820588183601172) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270361) (lf 8043492068447412797464) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 8855401035659521736776) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 7453115184498247565320) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 7453250307880231714852) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11476787339) (lf 3490121) (lf 11476787339) (lf 11476787339)) (node (lf 1342104577880981547) (lf 7527046288075924013086) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912455614661) (lf 725164211797442572) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899561) (lf 9076491715581447454732) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187857) (lf 3195259) (lf 1187857) (lf 1187857)) (node (lf 7583703085) (lf 8855364989270316662824) (lf 7583703085) (lf 7583703085)) (node (lf 43435743043599) (lf 127550328414228) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028053) (lf 7453232281387094294542) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87421711769739) (lf 9297996761853464100880) (lf 87421711769739) (lf 87421711769739)) (node (lf 16711622825) (lf 9372026949020989390894) (lf 16711622825) (lf 16711622825)) (node (lf 16577650887) (lf 1157552658723962918) (lf 16577650887) (lf 16577650887)) (node (lf 1702429936029745210) (lf 1099005860212703252) (lf 1702429936029745210) (lf 1702429936029745210))) (node (node (lf 125906229469349) (lf 7600842268271616311320) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564833) (lf 9371927886321861476428) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 882780298318872584) (lf 17114587351) (lf 17114587351)) (node (lf 3293461) (lf 7231889380094826070054) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 11208302727) (lf 3309861) (lf 8560172049193664806954) (lf 11208302727)) (node (lf 127004935774343) (lf 6346391615862070296604) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747322053) (lf 9372026973210245202010) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 7453232278088559411208) (lf 1810641) (lf 1810641))) (node (node (lf 86321394720901) (lf 3539297) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068316686594672459788) (lf 8043681222930297585694) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 50033081294923) (lf 1098966829160628236) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772262573) (lf 7305793435686459179020) (lf 15772262573) (lf 15772262573))) (node (node (lf 7674638256168252850312) (lf 7600743184681767469072) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1482805) (lf 7527172396562072010796) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 891797393312587802) (lf 7583965263) (lf 7583965263)) (node (lf 13798732086116386258998) (lf 9076707889463073259534) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 85837127537679366701088780) (lf 9372026932528314974224) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107757) (lf 9298059835337991585850) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 891820489163980868) (lf 14564270233) (lf 14564270233)) (node (lf 1056895) (lf 7453250302382673575962) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1188989886728962057) (lf 3326251) (lf 9076689904751377694788) (lf 1188989886728962057)) (node (lf 31338833174537) (lf 9371720694350722990108) (lf 31338833174537) (lf 31338833174537)) (node (lf 1468220762757857351) (lf 1157502079175065608) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241477) (lf 9003056017858387312648) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3309935) (lf 1171471) (lf 1171471)) (node (lf 3288719403) (lf 9372026940224896368670) (lf 3288719403) (lf 3288719403)) (node (lf 1053962173398212746) (lf 1157532865903755278) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 201219084517454) (lf 747675606019375118) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 14429905049) (lf 6862900443329807499280) (lf 14429905049) (lf 14429905049)) (node (lf 1396180759832100919) (lf 8855274920576303972398) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 16174948497) (lf 747687708901818404) (lf 16174948497) (lf 16174948497)) (node (lf 66528306077753) (lf 1044925280483049492) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613844549658) (lf 9297861658262689251352) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8523341883) (lf 9298276008120105762874) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 1044946175029739594) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 9003056027753991962650) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261243017) (lf 3195205) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168319113) (lf 9371909845535072895004) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575865442438) (lf 1157533965012746248) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528037642313) (lf 891789696731086860) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124972175) (lf 3252619) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105872015) (lf 8855274917277769089064) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849485) (lf 93461307203604) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007157) (lf 9076491716680959082510) (lf 2007157) (lf 2007157))) (node (node (lf 972878685320454280) (lf 7379481334988652527632) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 3825639449) (lf 9150512897748741242926) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854716100) (lf 1107975679092113444) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 8523849787) (lf 891820483057057812) (lf 8523849787) (lf 8523849787))) (node (node (lf 1319065) (lf 9371657641756916432920) (lf 1319065) (lf 1319065)) (node (lf 516157) (lf 9298140907827865796680) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 6051171642093026263048) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 7305793448880598712356) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13624500363) (lf 3244363) (lf 13624500363) (lf 13624500363)) (node (lf 163831125229611) (lf 7527055295275178770462) (lf 163831125229611) (lf 163831125229611)) (node (lf 114912455614601) (lf 747686058225090572) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789159081) (lf 8560027917512914272268) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175854089) (lf 3309947) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879702701) (lf 8855401018067335692328) (lf 11879702701) (lf 11879702701)) (node (lf 5302181903) (lf 135247849332756) (lf 5302181903) (lf 5302181903)) (node (lf 139104664330421) (lf 7305676343195658960910) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407060603019) (lf 7822320286348798918672) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341803) (lf 9371864822732938641460) (lf 4228341803) (lf 4228341803)) (node (lf 1777753) (lf 1157560355305472038) (lf 1777753) (lf 1777753)) (node (lf 14020102025498824769596) (lf 6272631660065350516762) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 810742502202318980) (lf 9371765728147973521432) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1548449) (lf 8855419053356566134862) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 1098953083653881864) (lf 17114587295) (lf 17114587295)) (node (lf 3490073) (lf 9076563787469136674854) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 1138823) (lf 3473693) (lf 7453376409769309945894) (lf 1138823)) (node (lf 1368103) (lf 7600959361861928157208) (lf 1368103) (lf 1368103)) (node (lf 1450145) (lf 9372026966613175435342) (lf 1450145) (lf 1450145)) (node (lf 761889) (lf 7231817306008113594376) (lf 761889) (lf 761889))) (node (node (lf 42334217707533) (lf 3490125) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816082649227) (lf 9371729702649489375262) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912455598217) (lf 882782497342234636) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150634525732254580904) (lf 7305658327697637818380) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 82209907429036952849055752) (lf 3473789) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879686289) (lf 9298239969427482083368) (lf 11879686289) (lf 11879686289)) (node (lf 122609439695047) (lf 738678859909857306) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135041811574325428) (lf 7305793436785970806798) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 120409073868939) (lf 7600977371862391160848) (lf 120409073868939) (lf 120409073868939)) (node (lf 103916399583387) (lf 8043618185729653817398) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901705) (lf 891806195512819754) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 9002749782979330211866) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3260711) (lf 9002902914162754109482) (lf 1368199)) (node (lf 1035927981531660455) (lf 7895918118056491204636) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125907571875973) (lf 9372063014101892137072) (lf 125907571875973) (lf 125907571875973)) (node (lf 1777825) (lf 7305676339897124077576) (lf 1777825) (lf 1777825))) (node (node (lf 112711552868493) (lf 3309923) (lf 112711552868493) (lf 112711552868493)) (node (lf 12684992683) (lf 7896134291938117009438) (lf 12684992683) (lf 12684992683)) (node (lf 181425459019851) (lf 725164211931660302) (lf 181425459019851) (lf 181425459019851)) (node (lf 16980222125) (lf 8560181039900245147660) (lf 16980222125) (lf 16980222125))) (node (node (lf 3557007381) (lf 9371630615761105649680) (lf 3557007381) (lf 3557007381)) (node (lf 12416622757) (lf 9371927868729675431980) (lf 12416622757) (lf 12416622757)) (node (lf 5436416017) (lf 909811795781828634) (lf 5436416017) (lf 5436416017)) (node (lf 135805189939383) (lf 747682203089190932) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 121506572230797) (lf 6346382606463792283672) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091067) (lf 8855364999165921312826) (lf 16980091067) (lf 16980091067)) (node (lf 6107521051) (lf 1157559257807093828) (lf 6107521051) (lf 6107521051)) (node (lf 2105597) (lf 7453367395972985421850) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110510650499207) (lf 3391797) (lf 9076843027138708570180) (lf 110510650499207)) (node (lf 89464347826477860678565896) (lf 9371729701549977747484) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 118211393167559) (lf 725164211529007112) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 6124958620587021942796) (lf 16443547845) (lf 16443547845))) (node (node (lf 1215997190170869775) (lf 3457393) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 4228243499) (lf 7527055300772736909352) (lf 4228243499) (lf 4228243499)) (node (lf 12249052440094493458500) (lf 1044923633766301710) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7584161873) (lf 1044913185855012878) (lf 7584161873) (lf 7584161873))) (node (node (lf 117659959279768) (lf 8855148803294062952464) (lf 117659959279768) (lf 117659959279768)) (node (lf 16577405111) (lf 9150485876150976970798) (lf 16577405111) (lf 16577405111)) (node (lf 1786068) (lf 882795691481792545) (lf 1786068) (lf 1786068)) (node (lf 136905775554793) (lf 891803990382395412) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 122608365592731) (lf 6641539518842936737816) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341855) (lf 8855365006862502707272) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 1157559260223012968) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 7305658340891777351716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7379454317793767399558) (lf 3162439) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8560118009301034123428) (lf 9372026939125384740892) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 40136939708425) (lf 1157559253780561928) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551554600) (lf 6051225687487578062860) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113811198828687) (lf 3408249) (lf 113811198828687) (lf 113811198828687)) (node (lf 855780697969049742) (lf 7896107275837910876200) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793800333) (lf 141300398063636) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867061) (lf 7453223274187839537166) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3959660571) (lf 8855220860888101011472) (lf 3959660571) (lf 3959660571)) (node (lf 12416639145) (lf 9150548926545760272430) (lf 12416639145) (lf 12416639145)) (node (lf 14564384967) (lf 882796797234806822) (lf 14564384967) (lf 14564384967)) (node (lf 8523767867) (lf 909835981346619412) (lf 8523767867) (lf 8523767867))) (node (node (lf 1315079681447624741) (lf 7527046284777389129752) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 499745) (lf 9372062992111659581512) (lf 499745) (lf 499745)) (node (lf 6375989279) (lf 8559928836122088685576) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 9076689887159191650340) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 13221568645) (lf 3440927) (lf 9002920926362240368678) (lf 13221568645)) (node (lf 161631296618535) (lf 9371846792941266337816) (lf 161631296618535) (lf 161631296618535)) (node (lf 1613893) (lf 9150666041026793046100) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 9002704737087451774984) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1207006484530069517) (lf 3318163) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1053944579064422538) (lf 7379535385880762466334) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8560262142083443769540) (lf 891801246301208588) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925291) (lf 9076545758776975998988) (lf 1925291) (lf 1925291))) (node (node (lf 97316511015049) (lf 5829855753602429288464) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174686353) (lf 9372080988917983051816) (lf 16174686353) (lf 16174686353)) (node (lf 999913480378728646) (lf 1157516374034399258) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 69827109511223) (lf 9076680867865308987406) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981886983818403978) (lf 8855364976076177129488) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 855787295844155546) (lf 9371909859828724056118) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564384969) (lf 1157536166317735978) (lf 14564384969) (lf 14564384969)) (node (lf 1040479) (lf 7305658335394219212826) (lf 1040479) (lf 1040479)))) (node (node (node (lf 22541666230281) (lf 3457321) (lf 9076707904856236048426) (lf 22541666230281)) (node (lf 1384489) (lf 9371657643955939688476) (lf 1384489) (lf 1384489)) (node (lf 1026937276964864197) (lf 10805583892) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2900082) (lf 9076563770976462258184) (lf 2900082) (lf 2900082))) (node (node (lf 112711552966797) (lf 3309929) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686285) (lf 9371873817837565493278) (lf 11879686285) (lf 11879686285)) (node (lf 120410282221707) (lf 1157515273717448718) (lf 120410282221707) (lf 120410282221707)) (node (lf 1135039063197843628) (lf 9002920912068589207564) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 46732801155093) (lf 7379400270195359711248) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154597) (lf 7600869301964008489006) (lf 16443154597) (lf 16443154597)) (node (lf 16174948559) (lf 1044919784603189274) (lf 16174948559) (lf 16174948559)) (node (lf 1117028512710705334) (lf 1044919782924828692) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 990895282853224602) (lf 7379400274593406222360) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12684992669) (lf 8855419042361449857082) (lf 12684992669) (lf 12684992669)) (node (lf 14967070875) (lf 1157536168196784198) (lf 14967070875) (lf 14967070875)) (node (lf 3219847) (lf 7453376403172240179226) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110510650499205) (lf 3408193) (lf 9076707920249398837318) (lf 110510650499205)) (node (lf 128104447402149) (lf 8043618171436002656284) (lf 128104447402149) (lf 128104447402149)) (node (lf 127007083520135) (lf 1157516372826439688) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257863) (lf 9002650696090946486284) (lf 15638257863) (lf 15638257863))) (node (node (lf 1216014783430770703) (lf 3178869) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3154436111) (lf 8855220874082240544808) (lf 3154436111) (lf 3154436111)) (node (lf 114912724082885) (lf 1107974028549603342) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145137) (lf 6125012664882062114830) (lf 16175145137) (lf 16175145137))) (node (node (lf 31337759285257) (lf 7527028265980833103888) (lf 31337759285257) (lf 31337759285257)) (node (lf 1499303) (lf 9150503890549486485550) (lf 1499303) (lf 1499303)) (node (lf 64327135043605) (lf 891802896977936420) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238713) (lf 1107976775717404692) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1318945) (lf 7600770210677578252312) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 8855392028460266979400) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 5682227753418909384712) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 9076545771971115532324) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11476770955) (lf 3293511) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009301034107016) (lf 7379454321087469649950) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259970569) (lf 1157503178955145228) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 7453178237092054122508) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7600842271574581174410) (lf 3506553) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7583703087) (lf 9298059825442386935848) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 111055640731668) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681396) (lf 6272640660667535507470) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 6107160603) (lf 7600869285471334072336) (lf 6107160603) (lf 6107160603)) (node (lf 12416622745) (lf 9371927869829187059758) (lf 12416622745) (lf 12416622745)) (node (lf 14967038151) (lf 909818394999078950) (lf 14967038151) (lf 14967038151)) (node (lf 1702429936701030458) (lf 1044946171204288532) (lf 1702429936701030458) (lf 1702429936701030458))) (node (node (lf 99517413531813) (lf 6862972505321892069400) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564861) (lf 9298086866831360507980) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 738665108095533064) (lf 17114587355) (lf 17114587355)) (node (lf 3195157) (lf 9003056033251550101540) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 882795696314450053) (lf 3195173) (lf 9076897053841562697766) (lf 882795696314450053)) (node (lf 96218610196615) (lf 9372026936926361485336) (lf 96218610196615) (lf 96218610196615)) (node (lf 178125984563269) (lf 9372026971011221946454) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105567) (lf 7453223270889304653832) (lf 2105567) (lf 2105567))) (node (node (lf 95118293049483) (lf 3473761) (lf 95118293049483) (lf 95118293049483)) (node (lf 90671650296583557193433100) (lf 9371783745845017919518) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560262142083443769480) (lf 1157536164304470028) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175161517) (lf 8560054939110678544396) (lf 16175161517) (lf 16175161517))) (node (node (lf 114910844559497) (lf 6641512492847125954576) (lf 114910844559497) (lf 114910844559497)) (node (lf 1491124) (lf 9371729710346070769708) (lf 1491124) (lf 1491124)) (node (lf 999913480378695822) (lf 1157518573057687578) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 13798732086666477846614) (lf 9076689875064563744782) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 33537051025429) (lf 8043735258429244735504) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074909) (lf 9372080996614564446262) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 1157559256062263338) (lf 16711885013) (lf 16711885013)) (node (lf 1153061708849987774) (lf 9076545766473557393434) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1188972293469110281) (lf 3195179) (lf 7453376426261984362564) (lf 1188972293469110281)) (node (lf 57727112241189) (lf 6420241642551826022428) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276964839556) (lf 141303619682337) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15705358564) (lf 9076689871766028861448) (lf 15705358564) (lf 15705358564))) (node (node (lf 7527046286980976582794) (lf 3244399) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12684992653) (lf 9150566932148176764958) (lf 12684992653) (lf 12684992653)) (node (lf 981897982156300426) (lf 765700456868823054) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8523751471) (lf 9076897039547911536652) (lf 8523751471) (lf 8523751471))) (node (node (lf 14429708441) (lf 6198817656675055681552) (lf 14429708441) (lf 14429708441)) (node (lf 65424767508519) (lf 9371765740242601426990) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432081) (lf 1107974029354909722) (lf 14027432081) (lf 14027432081)) (node (lf 66528440393817) (lf 882795691481792532) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 34636696870927) (lf 8043483061248158040088) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341815) (lf 9150666026733141884986) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 1098987171535028294) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 8560199061995336056858) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001391241) (lf 3522881) (lf 9003056054142271029322) (lf 92919001391241)) (node (lf 128104447402121) (lf 8043699236229295472668) (lf 128104447402121) (lf 128104447402121)) (node (lf 963883583378350214) (lf 882794046778015752) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15503777959) (lf 747674506507747340) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387271) (lf 3342709) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105904807) (lf 9371765736944066543656) (lf 105015105904807) (lf 105015105904807)) (node (lf 13758980293) (lf 141298250317844) (lf 13758980293) (lf 13758980293)) (node (lf 7986913395) (lf 7453178238191565750286) (lf 7986913395) (lf 7986913395))) (node (node (lf 84628054252200188107194376) (lf 7527046280379342618640) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16577388711) (lf 7896134300734210031662) (lf 16577388711) (lf 16577388711)) (node (lf 14832804037) (lf 1044925284308811812) (lf 14832804037) (lf 14832804037)) (node (lf 9445854496202495295672) (lf 1044928579017981972) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270353) (lf 8855148807692109463576) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 9150548940839411433544) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 8559919828922833928200) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 8560054952304818077732) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13624270987) (lf 3539273) (lf 13624270987) (lf 13624270987)) (node (lf 1342104577880981547) (lf 8043555122140730982430) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 119310502125765) (lf 1157509776025010188) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474212521) (lf 6272631652368769122316) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9346855575561) (lf 3219847) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288670225) (lf 9150512894450206359592) (lf 3288670225) (lf 3288670225)) (node (lf 6375989323) (lf 127554154201108) (lf 6375989323) (lf 6375989323)) (node (lf 139104933028021) (lf 9002758783581515202574) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 102815008792731) (lf 9371783738148436525072) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622809) (lf 9372062977818008420398) (lf 16711622809) (lf 16711622809)) (node (lf 1761479) (lf 1098969579348983846) (lf 1761479) (lf 1761479)) (node (lf 2072701) (lf 1108013059601661972) (lf 2072701) (lf 2072701))) (node (node (lf 125905424130181) (lf 7822203197156533583896) (lf 125905424130181) (lf 125905424130181)) (node (lf 2105535) (lf 9372026965513663807564) (lf 2105535) (lf 2105535)) (node (lf 14967038111) (lf 891787497707831304) (lf 14967038111) (lf 14967038111)) (node (lf 3408153) (lf 7305676356389798494246) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 13355786375) (lf 3326245) (lf 9002893906963499352106) (lf 13355786375)) (node (lf 100617059360903) (lf 6420178592157042720796) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 9298276025712291807322) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105565) (lf 8560036922513145774088) (lf 2105565) (lf 2105565))) (node (node (lf 95117487743109) (lf 3162467) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292645) (lf 9150485867354883948574) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486237360290627659) (lf 1157559254048997388) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16980517069) (lf 7453367388276404027404) (lf 16980517069) (lf 16980517069))) (node (node (lf 7674638256168252833928) (lf 8043465042451602014224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64325255864341) (lf 8043681230626878980140) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436465169) (lf 891801247240732698) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672215) (lf 9003056021156922195982) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 85837127663781805736280084) (lf 9372062961325334003728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 9371846811632964010042) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 1157533969039278148) (lf 16711884953) (lf 16711884953)) (node (lf 1056893) (lf 8560054946807259938842) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9740205152083657228297) (lf 3391789) (lf 8560199085085080240196) (lf 9740205152083657228297)) (node (lf 57727112241161) (lf 7379481341585722294300) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468220762757857351) (lf 725157614459142152) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241445) (lf 9076842994153359736840) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603766799) (lf 3342703) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719399) (lf 6420241649148895789096) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 891801246435426318) (lf 1679437) (lf 1679437)) (node (lf 201219084517422) (lf 765690004797292558) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 14429905055) (lf 7379409277394614468624) (lf 14429905055) (lf 14429905055)) (node (lf 12416639143) (lf 9297996778346138517550) (lf 12416639143) (lf 12416639143)) (node (lf 8855378520966094717072) (lf 1157516374705487908) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 113643749955258445950943288) (lf 1098968476816801812) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86441664369572614550798350) (lf 9371648634557661675544) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 9372062984415078187066) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 1157552661139882058) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 9076843004048964386842) (lf 3514795) (lf 3514795)))) (node (node (node (lf 6198790635083801870468) (lf 3227973) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 8855419025868775440412) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 909815644542287880) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 909804095509004300) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198713999) (lf 3277175) (lf 113811198713999) (lf 113811198713999)) (node (lf 7010555477762724118670) (lf 9150422822457658785832) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980237) (lf 93469293232148) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867123) (lf 6125057700878335901710) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269787) (lf 7527055287578597376016) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 9298086850338686091310) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 1157560355171254308) (lf 1761367) (lf 1761367)) (node (lf 8389550171) (lf 909834881834975252) (lf 8389550171) (lf 8389550171))) (node (node (lf 1319057) (lf 6346436649659320827928) (lf 1319057) (lf 1319057)) (node (lf 516153) (lf 9371927884122838220872) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 6272532570977943535624) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 7453367401470543560740) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7453250302387237781643) (lf 3260747) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816082665643) (lf 7600842271570151194654) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107668906183) (lf 1157516373094875148) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835670185) (lf 9002749775282748817420) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82208726765350394861289480) (lf 3342715) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879702697) (lf 9150548923247225389096) (lf 11879702697) (lf 11879702697)) (node (lf 6375989263) (lf 135250735710228) (lf 6375989263) (lf 6375989263)) (node (lf 1135043461982748884) (lf 7453250295785603809294) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 120409073885339) (lf 8043681215233716191248) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341787) (lf 9371873829932193398836) (lf 4228341787) (lf 4228341787)) (node (lf 8120901719) (lf 882798990016725025) (lf 8120901719) (lf 8120901719)) (node (lf 16980549853) (lf 7231862351899992031258) (lf 16980549853) (lf 16980549853))) (node (node (lf 1026919682631073957) (lf 7379535382582227583000) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105533) (lf 9298140911126400680014) (lf 2105533) (lf 2105533)) (node (lf 778333) (lf 1107960283042840584) (lf 778333) (lf 778333)) (node (lf 3522841) (lf 7305793449980110340134) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 9262121092) (lf 3490077) (lf 9002902911963730853926) (lf 9262121092)) (node (lf 30239724216359) (lf 7822320290746845429784) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105521) (lf 9298276019115222040654) (lf 2105521) (lf 2105521)) (node (lf 729169) (lf 7305604282303086018568) (lf 729169) (lf 729169))) (node (node (lf 42334217805837) (lf 3424597) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199746654346) (lf 7379508364282998194206) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128107668906181) (lf 882794047046451212) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579047833768) (lf 7453232280287582666764) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 79724190736521) (lf 3506557) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174686381) (lf 9372026945722454507560) (lf 16174686381) (lf 16174686381)) (node (lf 113813078204559) (lf 738675009941438490) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 7453367389375915655182) (lf 2023543) (lf 2023543))) (node (node (lf 837756402579759242) (lf 9371864802941729341456) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325099) (lf 9371846809433940754486) (lf 12819325099) (lf 12819325099)) (node (lf 5973286937) (lf 1157533967294447658) (lf 5973286937) (lf 5973286937)) (node (lf 1040503) (lf 9076536759274302636058) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1630343) (lf 3309863) (lf 9076689890457726533674) (lf 1630343)) (node (lf 1035923583082487942) (lf 8043492070646436053020) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125908377247941) (lf 9372081028500401651824) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105553) (lf 7453250292487068925960) (lf 2105553) (lf 2105553))) (node (node (lf 95118293049477) (lf 3342691) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234445) (lf 8043708244528061857822) (lf 11611234445) (lf 11611234445)) (node (lf 120410416455883) (lf 1157509776159227918) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135039063198040268) (lf 9002902897670079692812) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 5704491029) (lf 5829873768000938803216) (lf 5704491029) (lf 5704491029)) (node (lf 16443187381) (lf 9372026947921477763116) (lf 16443187381) (lf 16443187381)) (node (lf 7583965201) (lf 1157536165243994138) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371723990) (lf 765696601867108372) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 121508719730843) (lf 6420169582758764707864) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685058221) (lf 9298086856935755857978) (lf 12685058221) (lf 12685058221)) (node (lf 14832853195) (lf 1157560357318737988) (lf 14832853195) (lf 14832853195)) (node (lf 2105593) (lf 8560172040397571784730) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110512261111943) (lf 3359031) (lf 9076897070334237114436) (lf 110512261111943)) (node (lf 97318121824421) (lf 7379508363183486566428) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007486189767) (lf 738678858701897736) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547813) (lf 6272532573176966791180) (lf 16443547813) (lf 16443547813))) (node (node (lf 1216014782356914191) (lf 3482023) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 3154468879) (lf 7600842277067709333544) (lf 3154468879) (lf 3154468879)) (node (lf 100344237589254090412032012) (lf 1157552657113350158) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584161841) (lf 1098956382188765198) (lf 7584161841) (lf 7584161841))) (node (node (lf 117659959230598) (lf 6346436645261274316816) (lf 117659959230598) (lf 117659959230598)) (node (lf 12819292327) (lf 9371846805035894243374) (lf 12819292327) (lf 12819292327)) (node (lf 1786070) (lf 882795697723179044) (lf 1786070) (lf 1786070)) (node (lf 136905775456473) (lf 909818389160312852) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12819095695) (lf 6862900447727854010392) (lf 12819095695) (lf 12819095695)) (node (lf 12819325111) (lf 9150512912042392404040) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 1157560359734657128) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 7453232293481722200100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7379454317793767399556) (lf 3211591) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8560081976655523119240) (lf 9372062967922403770396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453641) (lf 1157560353292206088) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361843598065704) (lf 6125012663782550487052) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 6420178585566483398790) (lf 3424633) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855780147877691534) (lf 8043681228427855724584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13758931085) (lf 108856349040660) (lf 13758931085) (lf 13758931085)) (node (lf 66528305913909) (lf 8560027918612425900046) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107144219) (lf 9297942718657935556624) (lf 6107144219) (lf 6107144219)) (node (lf 12416639129) (lf 9371909855430677545006) (lf 12416639129) (lf 12416639129)) (node (lf 16577667287) (lf 1157532867514368038) (lf 16577667287) (lf 16577667287)) (node (lf 8523571259) (lf 1044943972181000212) (lf 8523571259) (lf 8523571259))) (node (node (lf 160531650773029) (lf 7600833261072361553944) (lf 160531650773029) (lf 160531650773029)) (node (lf 466977) (lf 9372081006510169096264) (lf 466977) (lf 466977)) (node (lf 8523603999) (lf 9002650693891923230728) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 8560199067492894195748) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 11074117765) (lf 3473695) (lf 9076707902657212792870) (lf 11074117765)) (node (lf 161631833489447) (lf 9371864807339775852568) (lf 161631833489447) (lf 161631833489447)) (node (lf 46734412161093) (lf 9372026969911710318676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 9076491713382424199176) (lf 1827037) (lf 1827037))) (node (node (lf 86321394720907) (lf 3375457) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 7527109338470707314718) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 891789700690919436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 7231889365801174908940) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059465) (lf 6198790635077291409424) (lf 114908697059465) (lf 114908697059465)) (node (lf 8855234388183685070992) (lf 7527055302971760164908) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8191291231262545068174) (lf 765696601867165722) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440148023) (lf 7453376396575170412558) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981886983952621706) (lf 9150512881256066826256) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094124077) (lf 9371927874227233570870) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 1044928579017981985) (lf 16711885015) (lf 16711885015)) (node (lf 1040447) (lf 7453232287984164061210) (lf 1040447) (lf 1040447)))) (node (node (node (lf 40133852274697) (lf 3506473) (lf 9003056036550084984874) (lf 40133852274697)) (node (lf 26940786663461) (lf 6346436651858344083484) (lf 26940786663461) (lf 26940786663461)) (node (lf 954875284611965060) (lf 88521021857818) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892581) (lf 7305793433487435923464) (lf 1892581) (lf 1892581))) (node (node (lf 6346382602072256233604) (lf 3342697) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 8043735266125826129950) (lf 103915460010125) (lf 103915460010125)) (node (lf 129206375243915) (lf 747686058359308302) (lf 129206375243915) (lf 129206375243915)) (node (lf 1135035764260307116) (lf 9076707888363561631756) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 46732801187861) (lf 7600761199080276983824) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 7600878309163263246382) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448465) (lf 1157552657918656538) (lf 14027448465) (lf 14027448465)) (node (lf 1144050110474928310) (lf 1107970178647539732) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8117414157133615939724) (lf 7526974227183351070744) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091053) (lf 9150566947541339553850) (lf 16980091053) (lf 16980091053)) (node (lf 14698504347) (lf 1044943972181000225) (lf 14698504347) (lf 14698504347)) (node (lf 3252619) (lf 8560181047596826542106) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001325701) (lf 3440961) (lf 9003056051943247773766) (lf 92919001325701)) (node (lf 97318121824393) (lf 9371783744745506291740) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023109831) (lf 765686706262515720) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 9076437672385918910476) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 3195253) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524510375) (lf 9150368779262130241576) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432139) (lf 1157560353694859278) (lf 14027432139) (lf 14027432139)) (node (lf 16174948529) (lf 6272586617472006963214) (lf 16174948529) (lf 16174948529))) (node (node (lf 48932092846089) (lf 8043537100045640073232) (lf 48932092846089) (lf 48932092846089)) (node (lf 16577388711) (lf 9298077843139431333934) (lf 16577388711) (lf 16577388711)) (node (lf 12544308438262711230484) (lf 1157533966891794468) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905641107641) (lf 882798990016725012) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 270367) (lf 7822131139562495524888) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 9150539933640156676168) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 6272523563778688778248) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 7231889378995314442276) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624254603) (lf 3342663) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 6420241643651337650206) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 88520081440780) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915945) (lf 8559982881516640485388) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7600842271574581174406) (lf 3539321) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288703017) (lf 9371846801737359360040) (lf 3288703017) (lf 3288703017)) (node (lf 44535523139655) (lf 111061479538708) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724918087124272185396) (lf 7231871352502177021966) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 50031738740763) (lf 9371765723749927010320) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 9150666020136072118318) (lf 16711622837) (lf 16711622837)) (node (lf 16577716439) (lf 1157536166049300518) (lf 16577716439) (lf 16577716439)) (node (lf 1702429936700833850) (lf 1098989367538040852) (lf 1702429936700833850) (lf 1702429936700833850))) (node (node (lf 95119098552453) (lf 7379481339386699038744) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564857) (lf 9371873843126332932172) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 747672307484491784) (lf 14967070879) (lf 14967070879)) (node (lf 3227925) (lf 9076843009546522525732) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 9597689991) (lf 3227941) (lf 7305793452179133595690) (lf 9597689991)) (node (lf 127005338443943) (lf 9372080980121890029592) (lf 127005338443943) (lf 127005338443943)) (node (lf 178126521434181) (lf 9372081014206750490710) (lf 178126521434181) (lf 178126521434181)) (node (lf 1826977) (lf 9076536749378697986056) (lf 1826977) (lf 1826977))) (node (node (lf 112710479093899) (lf 3490145) (lf 112710479093899) (lf 112710479093899)) (node (lf 11068316686594672508964) (lf 7600959365160463040542) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8560262142083443753096) (lf 1044923633632083980) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980467917) (lf 9002776796880513089548) (lf 16980467917) (lf 16980467917))) (node (node (lf 7674566190327676371080) (lf 6862873421732043227152) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1523892) (lf 9371765739143089799212) (lf 1523892) (lf 1523892)) (node (lf 999912930287337614) (lf 882794047985975322) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13798732086666477846582) (lf 8560199055398266290190) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 51129237069845) (lf 9298140877041540218896) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107765) (lf 8855337977568157040698) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 1107978974740693025) (lf 14564368537) (lf 14564368537)) (node (lf 140754602934462) (lf 7231889373497756303386) (lf 140754602934462) (lf 140754602934462)))) (node (node (node (lf 1188989885655154697) (lf 3244331) (lf 8560181070686570725444) (lf 1188989885655154697)) (node (lf 26940786663433) (lf 7379472334386467536924) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 141303753916449) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 8560199052099731406856) (lf 1908965) (lf 1908965))) (node (node (lf 7527046286980775231620) (lf 3260783) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 9298140884738121613342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053955576194228362) (lf 1157518572252381198) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7583948847) (lf 693632409685622798) (lf 7583948847) (lf 7583948847))) (node (node (lf 12282175623) (lf 6346391609265000529936) (lf 12282175623) (lf 12282175623)) (node (lf 65425170161703) (lf 7600896323561772761134) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948553) (lf 1157560354500165658) (lf 16174948553) (lf 16174948553)) (node (lf 66528440393785) (lf 891802890870751252) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10551816850933027127310) (lf 8855139800492854706200) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4228341807) (lf 9298239979323086733370) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 1157559257941311558) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 9002920919765170602010) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110511187435657) (lf 3547567) (lf 9076843030437243453514) (lf 110511187435657)) (node (lf 97318121808009) (lf 9371864809538799108124) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035941177416278150) (lf 1157532865501102088) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108013067185733798) (lf 765688905285664780) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 113809185431687) (lf 3162487) (lf 113809185431687) (lf 113809185431687)) (node (lf 96218744414351) (lf 7379535391378320605224) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 91270269943828) (lf 112713566560397) (lf 112713566560397)) (node (lf 958579) (lf 8559982882616152113166) (lf 958579) (lf 958579))) (node (node (lf 12416393353) (lf 7600833256674315042832) (lf 12416393353) (lf 12416393353)) (node (lf 3825655833) (lf 8043708253324154880046) (lf 3825655833) (lf 3825655833)) (node (lf 16443482325) (lf 1157552658589745188) (lf 16443482325) (lf 16443482325)) (node (lf 8523849843) (lf 1098971775351734292) (lf 8523849843) (lf 8523849843))) (node (node (lf 1319071) (lf 9150296712871999160344) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 8855419050058031251528) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 639585915219591176) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 9002776810074652622884) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11476885643) (lf 3162443) (lf 11476885643) (lf 11476885643)) (node (lf 163830319906859) (lf 9297933719155262193694) (lf 163830319906859) (lf 163830319906859)) (node (lf 128106595147973) (lf 738678858970333196) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 7231862344203410636812) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 26939175854093) (lf 3244411) (lf 26939175854093) (lf 26939175854093)) (node (lf 7583703081) (lf 9371873823335123632168) (lf 7583703081) (lf 7583703081)) (node (lf 5302214671) (lf 141302814277652) (lf 5302214671) (lf 5302214671)) (node (lf 136905641205973) (lf 9076545759876487626766) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 120407194837147) (lf 7527172381168909221904) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 9372080992216517935150) (lf 1531963) (lf 1531963)) (node (lf 2023639) (lf 1157559255793827878) (lf 2023639) (lf 2023639)) (node (lf 8389566557) (lf 1108019656671526932) (lf 8389566557) (lf 8389566557))) (node (node (lf 99517413499013) (lf 6862999526919656341528) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548473) (lf 9372062994310682837068) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 909801896485748744) (lf 17114587343) (lf 17114587343)) (node (lf 3424537) (lf 7453250308979743342630) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1171591) (lf 3162407) (lf 9076680883258471776298) (lf 1171591)) (node (lf 127005875364007) (lf 6862900449926877265948) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 9372063002007264231514) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810593) (lf 9002758780282980319240) (lf 1810593) (lf 1810593))) (node (node (lf 112709673787525) (lf 3195235) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686315) (lf 9298059819944828796958) (lf 11879686315) (lf 11879686315)) (node (lf 1486237360290627659) (lf 1157560353560641548) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16980517037) (lf 8560172032700990390284) (lf 16980517037) (lf 16980517037))) (node (node (lf 221205) (lf 8855121781696298680336) (lf 221205) (lf 221205)) (node (lf 64325524299797) (lf 8855364991469339918380) (lf 64325524299797) (lf 64325524299797)) (node (lf 7583965261) (lf 1157533966220705818) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672183) (lf 9076842997451894620174) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 85837127663781805736280076) (lf 9372080975723843518480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107381) (lf 8043699252721969889338) (lf 12685107381) (lf 12685107381)) (node (lf 9150562459341049888920) (lf 909834887673495620) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056889) (lf 9002776804577094483994) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9740205152083657228297) (lf 3440941) (lf 9002920942854914785348) (lf 9740205152083657228297)) (node (lf 57727112224777) (lf 7527055294175667142684) (lf 57727112224777) (lf 57727112224777)) (node (lf 179225630408775) (lf 1157503178686709768) (lf 179225630408775) (lf 179225630408775)) (node (lf 2007269) (lf 9076897037348888281096) (lf 2007269) (lf 2007269))) (node (node (lf 43432789811215) (lf 3375473) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637770743847) (lf 7527046293573482151976) (lf 34637770743847) (lf 34637770743847)) (node (lf 51132458688581) (lf 1157533965415399438) (lf 51132458688581) (lf 51132458688581)) (node (lf 201218144714798) (lf 882783596853755918) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 14429905031) (lf 7526983229984559317008) (lf 14429905031) (lf 14429905031)) (node (lf 1515703) (lf 9371783754641110941742) (lf 1515703) (lf 1515703)) (node (lf 14698602709) (lf 765702099425329185) (lf 14698602709) (lf 14698602709)) (node (lf 113643749955258445950812216) (lf 1107975676205760532) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10551960982613844549646) (lf 6198817661073102192664) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228309023) (lf 9372080998813587701818) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 1098989367538040865) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 9076897047244492931098) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379382255801213173892) (lf 3260741) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289417) (lf 9150566931048665137180) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120453701) (lf 1157536164036034568) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 1044912086343385100) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 96217938911371) (lf 3309943) (lf 96217938911371) (lf 96217938911371)) (node (lf 855780697969082534) (lf 9297996775047603634216) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14027432133) (lf 93467145748500) (lf 14027432133) (lf 14027432133)) (node (lf 66528306159669) (lf 6272631653468280750094) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 2080612379) (lf 7600842263873569800208) (lf 2080612379) (lf 2080612379)) (node (lf 8120639529) (lf 9371873826633658515502) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254343) (lf 765703198936973345) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389550139) (lf 1044942872669356052) (lf 8389550139) (lf 8389550139))) (node (node (lf 1351717) (lf 6862945483724127797272) (lf 1351717) (lf 1351717)) (node (lf 516145) (lf 9298239987019668127816) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 7231763262812585050120) (lf 6376087583) (lf 6376087583)) (node (lf 3293455) (lf 9076680879959936892964) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (node (lf 96218878664843) (lf 7822203200455068467230) (lf 96218878664843) (lf 96218878664843)) (node (lf 119310502125705) (lf 765688905285771276) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052579048063176) (lf 9076536751577721241612) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 82209907356971112272592904) (lf 3391869) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11879702673) (lf 9150566937645734903848) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300615) (lf 135248588226580) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135043461982748852) (lf 8560054940210190172174) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 102815008776331) (lf 9150485859658302554128) (lf 102815008776331) (lf 102815008776331)) (node (lf 3959775259) (lf 9371927873127721943092) (lf 3959775259) (lf 3959775259)) (node (lf 5973401625) (lf 882798996258062378) (lf 5973401625) (lf 5973401625)) (node (lf 16980549821) (lf 7305649328194964455450) (lf 16980549821) (lf 16980549821))) (node (node (lf 1026915284316102788) (lf 7600896311467144855576) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1515697) (lf 9371927887421373104206) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 6051225685288554807304) (lf 778329) (lf 778329)) (node (lf 3375389) (lf 7453367402570055188518) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p43018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x477c0ef82b3162e1ac4179839b0536139c420855b0f762e2c48286e30b7a1dea8efc40307fa47761988314a3b70e3418c51d9882a475e316885923ab23c444e51c98f461e9c5c987a5172a1ea4313861d080e0ff415b86a90d6218cc345867f09d6106c37e8b8b0dc647228e9c7a90f4a189c30e864300261aa4358868b09d5472e3d187a91722189c30a840707ea0b8c2898b350d6e2e228e3c7a307fa187420481b11492189c30a8c9d19f2064c69991d32392472c8ea91c7000e36dc03880791996143c6e084f31711475667c87a307fa187420481b11492473c09189faa3a71e8c1fe861d081206c45248c9d19f2064c69991d187160c628e7c6230812100c00c815aa39b1e8c30e840908060ff48e78077000e33e40d88a4923960cc48e651cf9a6632743d1861d07fa10240d78a49032633e28e3c7a30c3a102420183fd19f206c452491c7000e472c19891c9239b0e2c18951cb8f46188c204840321c6002c5c5815b025627ea8e4cd95193a1e8c20383fd239635628e3cc9d0f46189c204840707fa472403b80710caa04648e3822912de092c04082b7162d472e15b8291162d47266bb87a3080e0fd403b80711b2a332c16e82c11669471e66587a30c4e10242038c65023603d44b751c58db218b28e1c64721994706038818ea37f07040c451bd80d6001a863c4c1218d46ee31386230022002424b51b9807246de40f87c391e21f0a8dac0030c3a10241fe81892367026c0d8511b9052446c22051b1880e0fd4014802305b946be2ba845aa35b01c400351ab864207aa8d4c7a90f4a1a3435351a7879605fc0e551a5860607b48c651a3860607b413145dd8f3e15f42ee860ca32714c48c951a18c2a14528cfc3f50c2a072a8cec179000d466e03580b2a33307641d183c70815464e20d848ea31314ac2f59193231218ac25385930869465e6438c890815465620d85cf09d5464e2e385c90869335666a8cd30815464642683eaa0df18b48378276a31314ac8c4862aa31f463c06080bf14f1463e54b80bd16814636131826d0c9e08aa8c5c1ed04d9462623a850ea30f1124003518580d602ba8c1c7bf113546063dc88e6a2cb45940cc517f920220f28bec1d90bae02b40d748978f7a225c30648438b820a6c2658843110b2264442517b9082231c482517984d600a424a51778b321d4a8bacd491a8e102a8b9c63b086545c61a38318a2df276437289d6a2db0c0c1d381ed18ef31e463b840aa2d70c0c1d381ed056d45a63278634a2cf18dc31a5165900e0fac3de8852a2c7335c66c840aa2c335846b1840aa2bf00a40034ce199ba3384205515d8942456e8628278a2b30f241c647db8fb623d443c5157911a23ea87ac62d21ea08328aac0cd22a71f744345151a0ca21e28a7c0cd229b208c3eec8db0fb9452e34784baa2932404400514787d623144638850a28b236c47b514380da0a8405751418c8e18d289fc7a90f4a1e8c60586b5180544f616182cd196d44ee36b862c95bb189c2048407014a046256dc7a90f4e2b7456b865b15b54446888843ea10f223443647af8f5e421a89cc2b904f544de160827aa26b423c6995133802e03a2898c20d225f07a4896d0df103d2f3e3d386230c3a1b6c2ad854d179d44ae03490e8a2531ea43d2849f097a1a9a609c7a90f4e304a3dac7b51075449e3da8862a24b001c00582b6a2471294862827aa24342bc21f511f8f6a20a288ec8290886446e3da886ea23323d43ed51178aea009c0a45115801607fa889c7a90f4e19fc340845d045a10fc106911190da2234413510f801a001a609c65f0cc2304a886c00d2125432e865862ca217236c43d51098f6a2072879c7a90f4a43ca883c01109ae10d2882c2b70d51440e0f59101a1be20ca87ec7a90f4a43f287fc019000d43f615186a8a1f711dc33f50f9858609da87bc62d21eb208447a889ea1e7135435350f1846a07a2877c2cd042143b62788db8a1d7118c21f50e98022001a873c12d19f1439631787a90f4e189c311864d091e1a22871c6230c3a004c2ad50e18ab21bf286fc8f110251f3e47887cea1bb42fc25150dba0da21ea86cc107002e435e03480eaa1ab09e4869c28f0d511c4e3898b74a1a30d4439550cf8e261c3c60450cd8f4e1e9419686fea1972294864d0c30949431e25190ab0829431641c90c3911a21fa860cd53046a36f285fc87f0c5a1ecc45250998586426483150bd9ab208d46e24b038f521e9c3d18b0b16061ad456750bb8f5a208485cd09d063142de0348023000d42d627890b3894a42c622190afa11221e2856c4a3083242ae43b90a991e22162853c7a70f4615cc39350a586660c62851c22d0419428631386230c2a102420180270aea116422d81470292144c0708007213f01440ad509d8666084284dc5770e4d426641a87ad1042083284bc01f000d425600480692127005c003509180d2001a847c6d50c59423631684432117227c844c8f510cd421e41b8278a10b18b4837827aa107236c41b508184221ebc411507f8f5e41f6450862ca0f71e9c3d28b2d16b61b945ae50798f5a2084108507797fe1ad45fd50758aea151a839d06320e318b4837c83720db236c450506ba0c641a61089067906a419647a8820a0c70b0c13d50618586084282fc2c31b2141763d387a50f461cac39383110c5e1bfa82dc6530e51) (q (ReplayFast.packedGroup 6 0x1e945fc840307fa1b6c372833116f547ce40089010fe947be3d387a317ee1e945fc91f30dca47bc5bd51f38f4a1ea435682b30f46101c20187bd04da47cc57847bd8f4a1ea435682a700fe1e8c5fa87990c4e185420383f50cb218dc353868b23ee295c050898703aa0be429386c911921ef43f3810101760b8c2898b5101822fba8fbc7a30f4a2fe43cc861d0c2a0ff41fa81d10b8a0e743bd89070f7a201c0cf815d071a16c45d0816917e547ce3d287a90d5a1e9c3d18bf717f22fd43cc835f05ee19748f980a114ae17141ce882d0ef6181c48286c923eb1eec46251f38f4e1e8c5fb87a917ea197417b835f0f32188c2048403130e149c36488c30f72239c3a18589141f056c50751f181ae001a8f7c7a508061ea435682b307fa47b636d8330a3cf1e8c3d28bf90c3a18541fe83f5071a16c45d0876117e51ac63d287a90d5a1e9c3d18bf717f21e64311840908060ff48f380a714ae1ac4004815b23da283c5bd858906c220b436d800f06611ac63d387a317ee1ea45fa86590cb646ec5e146ad8d6218c435651ed8f4e1e8c5fb835d0f4a2fe437287990c46102420191e7014e295c0ad882d0b12283a8f3c7a70f462fdc3d28bf90f522fd43cc86230c3a102420183fd23ce002c0fb81ef16f62bc40ad81b10dca0d7432e8a0f14ae162441651e78f4e1e8c5fb87a517f21ea45fa86270c46101c1fe82b7235218dc31f864123ca2dec3728dc50cb619745e18af100a6125a8f2c40307fa0cc2344c7a90f4e37146ac825d0d0f1a24317868698af316c62b846318c521c63a1847111d6231c43851e3880e100c132826b23c3002c84951df8f521e9c0fc81ed0d111efe3df8830a39b09740ff51c9a39e001a893c575028d2e5620d855a972701e40034b91820a1f8c3dc8b8d8fee054a5c5c441170f105c5bcd0a910c92b5631184090806056a056c7a30f4e2e4c3d28b950c4618748f380ad0c8218dc31f8dc50dc6156c5c549fb85f2149c364496f872e1dea416c39d0b8a1d0c3bd858191ca0bce48088fe815b1ea43d282f30d4e1aa48f387a30f4e2e4c5c88b950f32187420483fd015a2b541af82f716f216043a188e511ce1edc3dc88ff11861b2430185270ef625bc1ce80a523c1160641681df0f521e9417986a70d521e8c3d38b930c4e188c20484030afa16042c28589171a2e2c5c389fb0836056c8e780510aea001c246809906320a048e4482d96f21e8c3d48b91015a2b5417b87a717260d7c8f387990c461024201882d0e86181c2c486c913f6230c0ad87b9005620ac1224b79815a0bcc3d487a50d520a3c35391e70f461e9c5c98b950c46187420183fd0db61b8c36e86e517162de42ad833108360c6487e868906ee364459ad07104f129263138409080e2922416c7a30f522e4417b87a717260d7c3d282f30d4e1aa48f387990c4e102420388e711d61ee43dd88c3105a1b241228527005625bc524c0a5023907960f284188f5b33943d5c41103cb218c88481ea815b1ea43d282f30d4e12f4354828f23ce1e9c11680ad0dfa1bfc31a85490ab20c6c0f6831906ee0794327864b0f561eb23d9d12d041d1eb669e87ad1ab91eae0f1881310361eac3d9881f10c210641078d66903b206c3d8c88d10c102b63d191df0f521e9417986a908060ff405691e316f107966ab8da303ca207489384188f5b083c36c8821104a1eb43d888f311ba1dcc38d82bd8b4215742a340ad8f461e9c5c98b870b0a1ea45c885230f4a0bcc35386a923ce2e543cc840707ea1b941cb835d1b8a1d0c33f864f11ca239c6bb87b70f7223fc461877b0d92171415e82f914922cd44b780ad05be0b9406a91cca3bf0bcc8ef86710c69477e3d182f30f521e9435486a723be479c3d38b93172a37143728b7923ca0c628efc7a70f4a189c31186fd0c6a106c33891dea3cf0bcc3d187a717261ea45c887a50c4e188c32c865d0cb62b545c391e70c7e1aa435386fd21c647ae20d848ca3d3195431a51e78f461ea45c887a71726196c5c3865d15aa1964179840307fa0c6418a91e50c860cc28f2c7a90f4a101c20186a90d4e07b4136804700a6001c140809922d5478e0f683308ffb1efc3fe51e1836229228efc48d21c71e9c3d28407080618d437f865503da09921f1c41b0df90bce3d187a717261ea45c8840708060fd4319868d05e6438c1f186590cba196c56a8b8704da0994023822b0b7b425417143e3a1c60bcc31887a70f4a1a348ef86fd0c661a2c3d485bd0d0219fc03f86db07fa0fd42ac8319071a01ac1f191cb808e2e26029800687c705743d187a717261e945ca87990c4e188c204840302b6123c4fd81d306c216243a188e511ce1edc3dc880111fe230c1f1817d149217141ce819e87c71e8c3d48b910f4a2e543cc8b8f0a8e16dc222877b17120f8c28d86c88b7b100c31887a70f4a477c37e87a30c4e188c20484072396156484a815b04da125c63185bd13f5438e31887a70f4a1a3417991df0dfa1a2c3d486270c3a101c1fe82b70d62156427542f38f461e9c345868d17261e945ca83fd07ea0bcc36d86e31716438c18c838d2396471e03890969a0334043998cf6962f1a2c31986310f521e9c3d286270d0219fc0f691950d610bce58b91c305e52c5e8e191c68b7b2e1c0198ad485e718c403f87a30f4e2e4c3d48b910f4a2e543cc86230c3a) (ReplayFast.packedGroup 6 0x81492b80ad077e0ce2873c7a50f461ea461387a7184a188c30e840307fa439a929d21b01fa1e8c3d480070022003c4048a150f4a309c3d38c250c46187420183fd21ce494c8e186db01fa1e8c3d387a9184a202450a83610b121e6420384030012004492a826d0cb218e43a1920311ce1ee4427912724af49343d187a70f5230944048a1506c2074c3d28c270f320c441098bb916e60e4c1db83eb05d60ba44cd809d164d4956008800910121ea43d386270c4648148dd848f0c9a18e43405253a386486c07e88090f4e1e9420384030dfe18e40038009237609b49025239a47236da90dc40900d2486a926c0fd24a6493400352538f461ea44048a150f4a309c3d38c250c4e188c30e840708060ff400780090022098c90291bb091e1934340863921cf156c1988c0f21ce2e02926c7a50f461ea4613861d0c2a0ff41fa806d00d601bc8d0c38d0b622ee43b08c1a912b18ec33f47bb8f521e8c20383f501760b0416e8b7281fb03f400f86270812101c00c811a81fb00643d187a91336202450a802701fa2f84017801f187e316c3d487a30c4e185428a84fb180903f600f80270c46189c247924d234203f43d187a913361e9c6128809142a16240e9807f0f4a309c3cc8c05230e2dcc06082eb197e040427c84f10fca330c3dd84d7112a0e5c2e0860ca30f101c1fa8b8d842a0b9207ec7a30f52266c0028001101228540e9807f160e00b417a8019240a2e343dc87e3020a03f428e80bb180a461c9264b8d805a1e8c3d387a9184a0d842c481d3171949462d28c1aa49f18f433f524d8f461ea431384070812046c4cd86230c2a14742928521180a2f841cb850f09ae123a404d1cf249201fc3d487a30c3a1854204800700da01a4035806f1742467c5328abb249602b409d8c150bc649343d287a30f52309c1ce85c503a20ff41fa819f0ffe1f0440481bb07720e345dc524b8f4a1e8c3d48c27073a17140e8861d0c2a0efc927819f0ffe1f0440481bb0bbe492a927c7a30f52187430a924d82c6492e2d88c1aa493188c20484030012056a5d0c61d08120ff45d052478f521e8c313861d0812101c1fe84eb095a01d403c84a9183604640d7919f180a266c5328abb017e058c653524591da490e44c87faa4830bb4364523fa47648f4231905fa0be35ca91ecd6b0586361a91dcd810586359a91ccc6508ca3692908c65f242148de6d984f11b7948d6372835d12de18043a1523386aa1ca228cc7a90f46147c28c8c0492df1b944b7520786ba1d0a62bd20718ae36742358da2a42f1e9c3d2863f0df9484e3d487a32426196c90b52138f521e8c9098be0a317101c201918aa2f319748bc52318f521e9c3d286370cfe48be31986a8a45b18cc33f488f8c1a06f4484888ea4571eec3f248bf917e24264848808a453034c003522780f6001a912c15523e60682911c8f511b148861259214a43f1e9c3d186510e51487632386fea43701ac8cf520798ae11b4903521980de001a40ec1e3103a105a90bc661160d48563238200a427197457752118062318a907c027091d48363d287a30f4e30a43d48c270c4e188c24b8be70cb600bc631520b96ee1adc60552098f521e9420383fd0d5a18fc8d482b6a40f11946d952058f521e9c34387a3184a28545838be10cc200cc63152038f521e9c3138623080e100c131848f0c9e19fa900c2e50519439e37290e6a3ff009400351fd891210c28fdc41923ef20740f451ef8f521e9c32782550d01479e0399092a3cb012c0268686a2f300b463150db880609b41328c3580362fde004800697eb422c3164bf18f4e1e9437f4bc3803e046a5d0c06b03592dee3138623080e100c023917896a3189c204840700b2047258bc63d0f521e9c327824d0d012bc62be87428d6318b486d84a0872f1ea43d2840707fa1ab41cb86b10c7e46a44c3d1c3056d1ac6358831b072e1e943d486ad051e1e8c3d38bf717f22fd43138623080e0ff45bd86e3130e0adc8d4862f0c6e190450787330cb62f0c24690a71b4e1eac6ae4a0f9aae07946d149878f461e9c5fb87a517f21b8c5f886b1072e1ea43568bf50f32101c1fa81df03da0a8c0fc8af10d4e0d7c17b865d162e36446198779141e00ac122882b0f72213c46183eb0d920b1428d852716a22fbc4c380dd05c5283e1cb86b10f521e9435681f90d4e2c5c3d387a317ee2fd40f68af10cba189c3118409080e100c08e8c63130e00b45074b7b8d620e5c3d287a90d5a1e8c3d38bf717ea2e840f681f915e21a9c32e86330d023712358c3970d621e943d486ad0f461e9c5fb8bf917ea189c204840716f647e43728c9d17420a8c32186a704021a2c8f38c3504960474632898701ea332c0388021000d30d66ca87a3080e0fd416f8d7705862d425d0c7a50f521ab4147840707fa0adc6ac91a90c6e19046e28da50cb6197452bc4150f7b20740f343978d621e943d486ad0f461e9c5fb8bf917ea1e6430e840907fa01fc15982a723de00ac8fb87bd23ca2dec1cb835d23f236546e28c350cb619745e18af100b2011c4c382f90a4e04143f087e50f6e1eec47f88510ef60fac2e2837b14ae06b48ce8ba0a3f31e9c3d2863f0dfd47963d287a90d5a47bc15387a317ea189c30a840707ea479431f86a70d164254171851316a21adc5f751e58f4a1ea435682b323c947de3d387a317ee))) (q (ReplayFast.packedGroup 6 0x2f944ce9211161503f607b87a70f46299c519893322f226f207bc7a90f46187420483fd01fa03dc0d88a648673462c8b5867523510c8e0058006852b216420c41b986b20ef41f5413587fa101c15b80f98f521e9435640f78f4a1e8c3d48c27073a17143d38c250f32100c1fe80f70f6e23fc07c896f0ef647b45c040f981ee1edc47f88830f4a1e8c3d48c27073a171407e87a7184a1e6431386230c3a1854204840701f2002c09a86430ef61b6c3718c0f03720e5c353868b0ab6103423c850d180a146426284cb0936020c60d899b0b62046402291ac83731ea43d187a5184e1e9c612839d01ee1edc47f85c50f321dec3718c0f026a03e400580fd0836491c87f41398c9210ca09ac1df01ee1edc42287a50f461ea4613839d0f4e309409a81b902722e04372835d064506e607c800b01fa1ea43d187a7184a189c204840724261a1c64c80190326018469791ad023104e607c81df01ee1edc41e87a30f5207b4125825d164e06e409c91e283731e943d187a9184e0e7407e86270812101c08c899b01020bc463e829518da09bc3dd41398f4a1e8c3d48c270c3a18541fe83f500e601c403a91a0826b03e43d187a90f4e30940dc86db026a09743d387a311c615dc86841358f521e9c909868719ed03fe03a800681f303dc3db87a30f5206e436d80ff02721e8c3d480f70f6e04d407c8c0e81ff1ea43d18135181e189c203840901fa04744cd88830f4a309c2e286230c3a03fc2ad840d08360e5c0418521099506e63d487a301ee1edc47f87a5184e0e742e287990ef503fe3d187a90812100c311815b142a04a45c08627080e03f408e899b17c2481407f81ed01022c9a09ccbe10f461ea43138407081203f408e899b0c46100c0ad8c43005e285209ac7a30f5223fc3d28c27073a17143d38c250f321b8c3bd40ff8f461ea43138407081203f408e899b0c46100c61d802f02b6285207cc7a30f52189c203840901fa04744cd80f70f6e220c40087a5184e0e742e281d10c3a185407c840d08360e5c0418521033e131c0ae84990b62494207cc6230c3a470c2ad40f78f4a1e8c3d48c27073a074407e87a7184a1e6431386230c3a102420387f511ca03dc5c080f9142a16241b0815302a200ac095811d181e266c016802f160e2f8409a81df03da2c9c0408139092e03fc2ad413985e2103420d83970a42210a09ac799080e100c1fe833104da03fe36d86590e8503e647280fd0f461e9c3d48c250f32189c204840701fe30542be813513360474912805500ae2c1c343835f193233dc3a0819301f104d63d187a70f52309407f8c1501ee2e0409a81b906be04e458341b98f461ea407b8b8101fe305442681d10f4a1e8c3d48c27073a1e6447287a7184a15f409a83eb1122188c204840307fa056c09c81b90016438419886db0e8506e68e784090806188c0ad80f300c2001c3d187a70f5230942be87a5184e17140e880fd0f32189c30a81b91576178c1e1860d16e6148428e8397180a491c07184a908f2143a0dcc7a90f4618542048133015a0ed41de8bb916e6037c8d341398812100c311815b0056473c3d187a70f5230942be88910fc21e9461385c503a21e6402d804f17c2149430685dd0206178c60d80bb1576467c0c08006826b03f43d487a30c46102420182f505e20bac5838b2716e645ac13f815b009e472207fc7a30f5221343d28c27073a07443d38c250f3204d409d8139157602b41ac83bf07d61e8c3d480f71702202c0e880fd0f4e309431386230812101c201815b01fe06e44cd80550232489434380bb19ee32640c981b6837303f43d487a305ea0bc41758b07164e2dcc027916b04fe001a07fc7a90f46015c02d899b05ea2c1a07bc84d10161fd43d287a30f52309c1ce81d101fa1e9c61287990c4e1024203835d0672285407f85ff0afa305409a813b157602b41df83eb037e02ec08c899b03721ea43d183df01ee06fc09a8aba83731e8c3d487a7184a03fc2c28be10afa30542ff87f5067228541ae884d10161e94613839d03a203f43cc813502762aec05683bf07d606fc17a80fb160e016c61d40ff8f461ea43d38c250fea0ce450a835d0f4a309c372831b11ca1f840e880fd0f32188c20484030e86439c097815b239e303c01590e1000e06e4912899b2442327407f8104a44303f43d487a30a4214941cb8be10836491a07fc02b01fa1ea43d1840707fa0fd417a82f105d62c1c5938b7300b609fc5f082b70a4a488407f80bb05b9489602a8057242506e620487a30f521e9c61287f506722854873835d0f4a309c372879911ca1cfc426880b073a074407e8627080e064c07c8c15026a04ec55d80ad077e06dc1f580bb01ee489207cc89110161e943d187a9184e17140e880fd0f4e30943cc86270812101c38780ad02662aec2f1860d037202ec07c92258232266a873c7a30f4e1ea461287a5184e1b9418d91f919f14386028804f24250ce61ae81d10b1204a40a840fd8f461ea41fe861d08120ce407e924d000e01ac0d68a6500de494c55d807f24960d340564d019a5e1ccc69b48e39a0233e2423c7a70f46194c919480983a648923e0c7a70f4a43823dcc8e90fed0ce63d187a70f5230944048a15001e004487386db06c216243cc84070012100c92a826d0cb21d0c47387b9109e238c3e088470c722fc49298abb249a) (q (ReplayFast.packedGroup 6 0x1a1c12e863f0f4a19fc3268bab0f4603dc3138615080e04d450b91c924620adc03d827f0a1a482a09aca1515c21ea43d3868704ba1e943d18be7175600ac36d8c2901ee1e6420486270c3a101c0a5836100be21c408c840d000e01cc03a84eb02692eae5708a150cb21b6c3d287a30f4e30a407b87a90f322ee45f386870b0a013c0258a17133e0d845d54bb98f4a1e8c50a86590db61e9c61480f70f3201440268a17133e0d842c48bab8e86239c4748b81918627ea570ca150c7e10243138623080e100c0ad8ae10726123c0dc87ad164e003c131834d224d2c9e2ba80072436050a570c7a70806285431f87a9080e1a1c33f864f219a098a533c093000d28563d287a30f4e30a407b84090c46187420183fd142a06b40d8806b14ce2b840ad8a17164e2f9c32d8c63005e267c04d8006964f102453383fd0c3a28540d881ad00d62c1e8dd800695c3299c1fe861d081228540d881ad157701ac5fb4a6780321e8c3d291cf142e1e9c61480f70812189c311840714ce2f9c5bd8495161a008c8bc811b133d28563d287a30f4e30a407b84090c4e101c50a91cf142e2b845338abb17ce04745bd899f15e345e45864ae18032285255dc7a30f4a28548e78a170002001420486270c46101c5198a6717ce12545328023023602c2533c7a30f4a473c50b8a33081a1e9c61483610db603dc3cc84090c4e101c438802f1786267a519c7a50f4610243138623080e125c9068be7133e315c011811a942b1e8c3d28a1517061e9c61480f70812189c311840708060e4c519815b092e285c5f3920d0cb6315c4cf8c630372046c0198069161a09b40f8800694670e4c3d187a514d207443d38c2901ee189c311802b14ce0d842c48a330cb619745f38b0d091a01640dc899f00fe0be42938b9094671e943d187a71852299c2c48361005628cc5344a6780560e4c3d287a314d2074436d87a7185203dc3cc86270c46285c533848d00ae016c0dc899f161a01fc17c85270cba0d7c08287e70aea226460b88ed15e1299e3d187a5142a29a436d87a7185203dc3cc8be70a46196c2c28a67161a0bdc1af874311ce23a446186c894cf33dc3d187a5142e2e0c0278055000e267c533811f1a5d299e3d287a300d601dc64c916b01022ca2532c63f0f4e1e941f14a3b86be0d84586805b142d28ce0e886db0ff71e640a9c74311da22643fd815290e3148c32d858510e1285631f87a70f4a267618d86fe930f46f40d649598c7224ce3258634895f03dc3d287a30c4e188c203840304da1254586837da4222f9a0dcc37d095e1ea43d281b90d590ed62ba814283730ed432287a70f4a06e437e47c1801a11e421843b58c4e1874275868b07690e4e32287c086fb12bc20383fd0c7e0df41c982b691ff152437e489183a60d842c48151248a1d0a426c5c5073a1dec0ce8843920e201e44c88069003189c31187bb88b6115432684968f5b1ea43d387ac86fb18fc07e84af06fa0e4e1c980068f5b1934340439383ee2fc21bec3fd0c3a10240d8863f24121a6c8f4840707ea0e2c0c3828d03820b920dcc429000d03f625786db0f4e1e943d1861d0812101c20183fd07ea06bc07e8393071a470c1be862f0caa193437f86fd04ca0c6c1888549015a001c41e828f241209f425e842903721eb46b988e5040e29120dcc0f70f4e1e943d18799161628cc5868ad103a217141ce82ed03721dec179884c8f5b03dc3d387a30cba197c5338b7511fe064c1038cd88e831ea43d2862f245d15f631f86348727470c90483f507fa03f48e18d09071a12bc3d387a5097a0df431786550c9a1bfc37e8d0d1a5e0c6c2a48235000e10a48fd8d1886fb20f41acc63f050618d20b7c35914c6293c0b78a2c86b31d0454a8163176503f6421868d10860df425787a70f4a101c1fa828b051a18fc37e86350caa193417290e30f76470c30e83fd081206bc3138407241213ac8ca84292392018c08e80fd06b2484c472437d8c7e210c30e86150b621a3c257828b051a224425384bd051e0ff420481af0db603dc3d387a50f461e643138623080e100c37f86fd0f8218d418d85490a7e19543268455000e0a8c132845d092e01442be87ad14ce29a452c8a33137a0e4c28d82f70cba074c697837d10011eb647f88e50f5a34246868d19046a207247fc40708060ff41fa8c890f5631da3d6c40708060ff41fa81930f5a3352472cc991a5e064c67b457d8f4e1e943d18799177e2ef45278bab0f6e2b842be835f1059224620383f5241212dc32385070c6a19541724843908641d2422c04d0239210e1fe840723860adc30e87a90f4a18542d886ad095712ac1da47bb8a0e1a2c25d44af880e0ff403e8073130e12ba262c61d0c2a16c2257c07d00ea18743d487a50c4e0ed431887bb0d590ed63d487a5108501f626287a90f4a0ed403e80f9095e210e31f86a880fb01f441ec7a90f4a18fc34686a8900319741af87f5a28e1b221dac6270c3a0ed403d91c3241218fc3ddc7c109d51ede07b87a70f462ef432e8ae08e8305a40b08ab88ceb34346b185e386fe09e22eec7a50f462ddc5b68761167d14661bf8b3e898b13148e19208898f131c499808712b1131e04180851475131603c80770c4e01c43d487a50c7e485c8ca84c5076a1aa2262c6270c2a18cc1dec51308ad0ed620383fd130d0d6607b87a70f46) (ReplayFast.packedGroup 6 0x29a44c384790902156c4628c111b8a33e464e812f0cba02045c18b0d03da2ca24c3c7a50f460df401580f70a4e112421b87a718521e645f3865b0b0a11bc5dc88728fd300ac07b852705f2075422484370f4a1e8c3d38c2900fe04143f4885710ea261c5f3865b0b0a11ba4c3c449026a03543d287a30f4e30a407b8479090223146e2865d161a016c59348c58f4a1e8c3d38c2901aa23145c68da30e66238e4388da6918b238c438c651214d0df6224813501aa1e943d184090c46187430a840302b6285c1be807f001e180c5f38871188600b458688c508ee156c003854500d601bc2d848c581aa1e943d187a71852101c20188e3108e09aa438c7a50f4601fc3018be70812100c311815b142e03cc224813501aa1e9c61480f70c3a2314534812b1822156c23b8a3b15e1180e3d187a50812100c311815b142e03543d38c2901ee00bc5d08c65171a310a1bec7a30f4a1024201862302b6285c0ef844901aa03dc30e83fd0362261c534812b025230445c1855b0c92180c040808316522fe40f6841b161a1eb41be4603881a1e943d187a7185203dc20183f518762e840168be7161a106c8b680f888931e943d184090c4e188c20384030c06046c4cf887102b6285c4c3880915c2112424a4ae190e21e8c3d28627080e1024301811b133e1e9c61480f717ce196c2248cc718c603d464c4449962e1122257c6230c4e123c3d487a7095e1a1c31b9202930f31c462180f5194521c63d287a3130e29a403f8627080e1024301811b133e1e9c61480f70c46100c0ad8a1715c22e442068ba117ce2eac0168b0d1476328c4388cea9757180c61f887118b52e862c4852705f2075432d802f020a11c43f4885710e92e463d187a50812100c311815b142e0354313861d091e156c5f38c11005e04ac6214ae181aa1e943d186270c460044007848f142a48e45f34987826a1e943d18ba1000e02a405387e316512316204861d07fa261a301c7a50f461e9c61480f70056180c32d865d17ce2c345df805b00b2285c4cf81d306c2162429388c5172128ee06a87a50f46100c1fe8a69025604a46088b8308360cc40f680b8918b1e8c3d280f70f4e30a4301865d161a23141258448918b01fc07b87a30f4a1e9c61486030cb62f9c32e8b0d00b6285c32c840708060994404883181aa1e943d187a71852211c471480981aa1e943d184090c3a100c1fe81b1066229a40948b828c071e943d187a718522b8451d8ae1177e2eac24486030f461e940158bf11196215c41888c5118e23ac3d38c290f322024586805b04ba285c2c48a150e852fc607b87990d912026121820508911f8e3d287a9051e1ab2301c02b01aa1e943d187a7185203dc20486270c46187420386070c06149c28f899f17f2046402c8057014a028c03f8b0d142e2ca4534835f0732202409587e2978733dc198832117052efe07b87a50f460bdc17c8b0d00b2267a570cae11757331c6d988718f4a1e8c313861509f621c25c6c0d50f4a1e8c311861d081a15343f14ae18f4e1ea434382550893189c30a840707ea112250ac0d50f4a1e8c3d38c290c46187420183fd0662156c473cb830dce3042438c515181504d600c81348fc7156c60844498a2a0b943f14135804e03dc3d287a30f4e30a409a8be70cb6189c30a8871198e36cc2248dbd0a1e13cc60548718c4e101c09a87a90f4e18541fa86870a2a2e343f1c7a50f46302c43880f688931e8c3d28627080e102408d899f01ee1e9c614813517ce196c0008cc718c612bc62b80f50c9210c426b8c98826b11243d187a5026a302a0a9c8990fcd04d63d287a301ee101c1fa86b716ee009417240d58f4a1e8c3d38c2901ee1e6436d8a150cb204d48e78a1703a60d842c4874311ce23a43f1815300fe0354570899f05f2149c082802f005a2f9c58684491816461c43844498c4e1854224851495c31ea43d384090c4e101c08d804500861a1a06ac15300fe1e943d187a718521b6c09a91cf142e0d8450a86590f3216243a188e711d21f8c0e980f701761fec4cf80d501ae482a3fdc2f90a4e04020a9c7a50f461e9c61486db026a473c50b8361142a19643cc85890e86239c47487e303a603dc20486230c3a100c1fe81b114d2054c4cf82f90a4e1fec57080bb0046008408081030102020c017802d16522fe45f38b0d2346464c3804ae181ee1e8c3d281350c4e185420383f5004e00945df47fb803204d20a9c4090c4e101c08e8017023104d650a86590db61e943d187a718521e64204861d07fa2b8401587fb036229a40e88135142e0d842c48152826b1e943d183fd0c3a10243fd81b114d2074450a8ae1026a2eac01586590c7e1e9c313840700ae267c37e8007178602040418b2917f2465403d90cd056d2f0e07b852705f21e6408287e71773226446489fa8ff728545708135175618fc8f7802b0cb21e943d187a7185203dc20383f500fe1fec50b805700b6267c58681d505f2149c1af81050fce001c44c806d00d220bc16e8243227a2dda3fdc7a50f461e9c614858906c22b8401581d30db6285432c87fa826b2eac31f8a1515c247bc3d287a30f4e03dc3d486270c2a101c1fa867f0c9a04d45dc805f020e2efe28a82e524152ee63d287a301ee189c30a840707ea4724037806d00d2143416e920a90e31adc5bb413587fa285457087a90f4e)))) (q (q (ReplayFast.packedGroup 6 0x190421a44af8b1a17c4295862a85db007c0734139827225a4176899a82730be41758b72826b07441cc8081034103e603784b481ab0ff4201861d0c4610243d187a501aa04d409c80f900e612bc3f18a170ab6180c3f28c11036229a40978b830662002c8e447e38fc61f9609a84af002e03e4039813901aa33e4003800b14291f8e09c80d50f4a1e8c20486230c3a0ff42ad86030fc512be09c80d50f4a1e8c3d38c290812189c311861d080e0ff4301811d133e075456a8a1706c2162425788e90fee05442ad87e38362299a257c7a30f4a189c20384090c0604744cf8139241a196407b8799170103e609a801f01f212bc84881348c0712bc09a806921261e943d180d50c4604e430e855b182212bc09a80690812189c201815b142e180c534812b000e33946218023091e33ac2328be68c07035420187a30f4a188c09c861d0ab630443d38c290fca1b9c5c1840902b6285c4c384af026a01a403f8627000e008c519848f17ce477c3018b29133e028c3f147e58f461e9420484030c46056c50b80d5027218742ad8c11095e04d41fe8cf9025629a40d6801f237912be09c8009001e261a07cc13901aa1e943d1840707fa03e4257800b056e28545948d59193a0a446ca44af8c3a189c09c84af09d604d403a909301f112be07b87a30f4a2fe428f80f90f4e30a43d4840707fa0fd435682b70c861a9c319868b095e267c3f2805904ba092c5f382df0cb6417c5bb47e7858635ca3f2c1390f4a1e8c3d38c2901ee1ea458686810cba2392257c0f9005604d405d87a50f461e9c61480f70f32102430e83fd03aa0be408187e70fca226446388c90ff227ec32d865d17ce2c3402d916b142e2e0c1b0858902aa04a40d88a6881f304e43d287a30f4e30a407b87a90c4e188c20383fd095e2fe407c82b71012190c24b86a717ce1a2c32d88e59b7a368c2608c98901319643d187a5095e2fe43138407081204744cf81d5027204d405d80f70f521e641fe83f50d5a18dc4fd82b70d4e232458b868b11320b7c3f38b770ff648ec2608d8d058635ba257c627080e102408e8139026a1e943d486230c3a0ff41fa84eb00ea1a2c25780230a0e03ac16f865508ae125c31b8b17220912be07b87a30f4a189c2038409023a267c29382f903aa04e409a80bb0f4e30a43cc862307ea123c2578be70cb6315c4fd8b1711920b7c44c8b770fce48ec91e8465020504e609a80bb0f4a1e8c07b87a90f4e1e6420486270c461874203840307fa04e432c8ae111ca2024034807100e606bc53481d1147604744cf82f90a4e27ec46488990fce040c3fd808317f2239c0ad8a17005e04ac5f39193182128ee31d84890d0e19fc12e86332209239e09a88e5101201a463880d519f21e943d1861d00e20ff420481af14d201cc09c8ae10f4e30a43138623080e100c08e815b1886267c50b802d005e020c0408b0d17ce2fe4594919322d6239a472c0d50f4a1e8c3d38c290812189c311861d080e100c1fe800d0022004c0d8811d0662056c534899f1706285c0948cf918861b9c0178c1108462f9a404d0970269112688d820e82731e943d187a7185203dc31386230892202409c865b0cba2f9c58691cb092904e64728809089204d431386231476004c09c8007002e1252472c809026a239451d8013212d239640484490f4a1e8c3d38c2901ee189c311865b0cba2f9c58684950846011c0034809889204d405d87a50f461e9c61480f70812189c311861d07fa01a403881af14d20744472865b0cba2f9c586849500b200ac5df805b133e285c29383610b12040c3f288c70ff205540958129101230445c1841b03da03e2472c7a50f46187409a806907fa102447248318c8210ca224c1350f4a1e8c3d38c2901ee102430e83fd004620c45f3865b089244ac00388e580e206bc4728a6888930034009844895e30b5c1464a67982204ac5344831826a008c23c844900261e943d18407080620c4586826b0caa04d420486230806056c1a680070282037c1154831826a1e943d187a7185203dc2048627080e2b5450b9179133e44ac08e44498f4a1e8c3d38c2901ee101c201826d161a197451d41358f4a1e8c3d38c2901ee101c2018449026a20c45338ae1198e196c32e8be7161a11e41364ae18f521e9c326889588ee2252533c1351062035450a8cca8f7b1ef420b48c5856e13ac3564831826a11244628831090211dc4c3c0d50f4a1e8c20486230c3a100c1fe833102b628542ad8b83142e261c67c4831918a04d422480d50f4a1e8c3d38c2901ee188c30e840708060ff41988a3b17061974586826d04ca11e402d88310ab6285c4c3c12d1821231609a87a50f461e9c61480f717ce196c4628987147703546e28d570f4a1e8c20183fd1785261e07b87a50f462f9c29187a71852161422484370cb611bc439889911da04d406a87a90f32100c1fe864d0cfe18ec1988a15240e2e0a462c7a50f462f9c2048627080e00ac08d899f01ea180a3f4cccb198e1ccc66746898d1a0df632190fc826b077c224813501aa1e943d187a7185203dc3d484090c4e101c1be899f0236046400587e917ce196c3448987118a193492749878c92299c21847e981aa1e943d187a7185203dc23c848100b22314586865d1b890df622480d50f4a1e8c3d38c2901ee1024311861d07fa0df400587e90362) (q (ReplayFast.packedGroup 6 0x1ea43d284070d4e1aa425e828f04ee20e4446887f0942128c5f685a505be13c432a8d1e97431e1c2ee4b49906a09da593c00921fd2c4e25e84a28443187430a85b107fa0fd41c686330c5e08846c68d150b4a2fac894887b11b62284589867517452c4e31386150a1a19448e28d988ceb2fac3d1913f0eb62ffa110c2b907fa0fd41c6807d0c6618bc3d487a5080e2c4c35386a9097a0a3c5f6887b10fe236c44688a1107209e416186750ca6301486682b70156001c11083189627187430a85b11a4e0dfc1618beb1ade2fc4541c7a50f462e8c5d48759174d01f6319862f0f521e943548b2700fa303c5a4807917420b1c313806b0c6618bc3d487a50c3a0a3c13b86a7106e13ac46d88a100f20e4c89d8dc092cb1acc4b280bf15052c4658986b316212d265d080bb0c6618bc3d487a5182e2d245d54c17982e0ff459383f5071a2e8405d840705c61e9461385dd187e310e5ae875b166d30fe2ee87a917ce30ee3598b68984f2c9c5d082c700f9309636c907c982f18cc31787a90f4a187430a85b1095a1a9a607c6330c5e1ea43d286a9164e2e8403e86330c5e1ea43d2828f0d4e12f46078c15894221fc446883918230b1c13b4c0f89ee2e825f8c6270c2a2efe32a850c97432fc403a80690c4e187459383fd00e22e845df8d27081206bc07087a30c2a0fd41c685b102de14343c386511b852efe27686330c5e1ea43d286270c2a12645d580710a1a19543548b2700fa18cc31787a90f4a0a3c35384bd094221fc4468839177e09da602c37f226a34da5d5c6270c2a144a5d0cbab17e201d40388d270c3a0ff42048069035e2c9c03e87a30c2a101c1fa838d0b62301416f80df17413016693837f0c3a18542d887a5180a1e1c6e186531ade0b0c605cb390eb22cf2602c7a301ee177435b8ba897f30dfc13d90bb10692fc65d586330c5e1ea43d28cc30d5201e46538409233e18741fe806f035e2c9c03e86330c5e1ea43d287a307ea0a3c35384d5097a12b465d838d06fe05bc13c87871072333c446864b0ca221846638cbf1787118c20a4bab8c6618bc3d487a517561aa25dcc24b03fd2eae319862f0f521e945d580990d4d2eae1478b27093218cc31787a90f4a189c30e840707fa0adc35384bd09d62ee403884990c4e18743d4862f0f4a18cc2038b270d4e13ac25e828f00fa0fd45e182b905be09dc3298839106e223446d887f1142128c2d28baa978701c41fe8b2707ea0e343d4862f0f4a18cc35384bd051e2fb443f888d10722f0a5f6c4990c3a18542d884a309422f9e5f38beb8d721adc07b4be78f521774359876716752f0e1fe8b2707ea0e3403e827706320d345dfc2c30ce92ee6593807d0f4e1e8c20383f505c62ee425084f1197e0e4c32686550ca232c466787e905861e1c5ba4bb9964e01f4317887b10fe236c44688a1107209dc89e8cb10ca64334667908f19952eae69b908f072634ca4c2c95d130a030c49f4b8384fe1aa2593c07b0c3a01dc30a85b1081201cc8cf83fd00da06bc203862702321e8c1fa8513164e349c6618b83050a0b945d0c16f0ca62e363c38dc297071ea43d18b83171a35bc166896512be1acc4b44b8d8f4619543298dad1b8613ec3c3899297071ea43d18b83017e030454186b315092c9e03d861d00ee18542d88073164e13dc5c64b91817e03045404b8d8f46101c1fa8ca709e2169465f86550ca20b94667878701ee1adc5b64b2780f6185403986270a2601ec30e80770c2a16c45934b8394fa02f4520816316ad29f63d487a3155a2aa435a8a7c964f01b403d80770c661e9c3d1840307fa2c9c2d28b83072634cc5c680d518121b945be837d06612e363d287670eb244fc5d3828516b92e0e2d28c750f4a189c30e84eb1a3213041cb875917d92c9e3d487a50f462fec5fe8bff0d6a1d6c5ab8285174501f6319862f0f521e9403e86a709aa12f46c68b27196e13dc250887b11b6228489d8b7387263652593c40707fa100c1fa80711a2a047c6704ad58c5a422c21f407d80fa01a465b806f1b1a2c9c6c88d810f521e8c31386230c2a101c1fa851305c613dc56a8d87091a118c594cb4117961ad45e24ad5880e01a41fa82e308060ff432a865122c22b546cc407d8c6618bc3d487a50c4e187403e84eb0d4d01f65938d91000a1e9c3d184090c4e1874203840307fa0fd403a8079023232dc0d78b7316520b8c27d8d870caa19448b08d99227a1e1c5ba807d17031ccc6ca4b738c6618bc3d487a5169312a43534b299a2a32dc204919f1b2236043138623080e0fd41718b291ac619546c3848d08c62cce8c78978965310248cf83fd07ea44f453e8a41071a058459b4b279b021e8c3138615080e100c1fe83f50c9a193c32582df1b0e45846cc8ad519062c9c6c68075196e145489e84fb00cd2c9e3d486270c3a185424c84f1098214342758beb072e1ad45a44ad58f46189c30a806f00d236342898cb7227a13dc033c78716bd0196033800100c929a61d687f885ef1e8417b865f0d91299e182811894771afc519c4a1142b430c45d471396661c4c5b2420b904222cc46c820b0d7a197438b499b86920c641e58140892714ec186811a892312443108492930f00240d548e78a62172431548e58a720462404c6fb0ba21e0a3fcc1d903611fde2058325056d1f96006863b23f91f8e32084308c07) (ReplayFast.packedGroup 6 0x2e5c5dac04f02b52e5e3d487a70812188c201909f0d0d2e0646d88b50d812d966048b5b0d6a300257dc5770e5521163d48afa8a330d340a44221804201f40038407080603ac1a68315044607c4025918c8417101c1fa8221041632dc28c865505be211228cc7a70f46101c1fa8b650ca60b7c28c90d0960b2c2c3d487a70e4a1d6c56d8bb50cc22e5a392c7a90f4e1e94582451987fa0fd4392851896cb361c319862f0f521e9c3d287a30c4e188c20383fd1b321e1c5b2864f1b221a9c35484d509ba360424682b708c62c2c0f68be50dfe2e025b2cd990f0e1b646c3840707ea0b7c32b8b65184a151c2538cf896cb01f42ae801f16ca0ccc09e871b01e2237c2768bd296cb0ff41fa851986322d941c6420b84160d3428c4bd3a10e110a57dcafb18262f4a28cc20b0a32088403e8c0f0042308c0034b0b8f4e1e8c07b92131616197c5f24c23881218741fe85af038205040c492490361303e10586550a32303c110420b8a32088420383f505be3364326865118ea331c6588ccf1a6e0b0c36c87870666308c1054c7580fa18cc283802318ea12ea69bc6510c9a1e9c3d18cc71962333c16187870e2603dc5ba844b0cb62d1a565c7a90f4e2b2a5a2c65d0cbe2d1268acb6f159a19845a14cd9880e0fd416f8519044201f460781c1003e0bb400385af2369303e03e86330c4e185428a8bf98b5e12ea5f8c5af0a8d2d9603e81c1003e20dc1764b638382052228cc3fd07ea0e34598851895972d94565865d16c5146628c83fd07ea0e345efc35106310c8e132826b008e0c8a5d4cbeb0f521e8c5d286b51751146620383f505be146432c83fd071a08843d18657108a2fc4653484580fa18cc2048627080e141c01184b701d615d40038455013e211228cc3fd07ea0e3428c8b31869a0c6241dc83b0ee6212c47e451987fa0fd41c687a90f4e1e8c20382df0a32192c3288d2f0fce35cc6d9837f04f62cc459f8b3b106a0ccc35988f50e56219c5ef4519880e0fd416f8c0f07fa0e3411087a31a2a33e466c8bf91a1a14646bd4bf989da2fe418c83330f0e1b0484088b497f32fe469b4cd987fa0fd41c687a30812187466c82c31a1a1e1c61284a70a8e0c6409e81ad02dd34563d18d2f0fce371c28cc7870a3133e603e86330f521e9c2048627080e12dc00f80eb000e027c8f2811c984b18cc31787a90f4a1a9a607c3fd07ea0e343d1840705c6331c653864f0c962fc61bf8cb1199e44f43c38b3e9147228c3164b6780920472598cd2f06fe41aa43dcd5d0016319a3dbc00d21fd0f8e87b820e844318cc31787a90f4e1e943d186270c4608843db8cb71b1a21ec32786550ca62fc46c88d871b3213c43c380f71812196c3998bcb1b2a1a9c1f1848c90f701f4319862f0f521e94313861d080e0ff443d80230d4e1aa400380ab09d6004c15b487b880e0fd416f8b30906f01f400384090c46100c0a0804902b51ede110807d0c6618bc3d487a50f6e330c43d865317e2370c36c86a9051e2d9c5d1821f0c5a228446d883704ea2e9e1bb831890f701f43d487a7080e0fd416f8d6f058621ec32586511b7a478c6028c0f15862b3432d8ace90f735bc161840707ea0b7c03e87a70f46370c3c380f716ea2cc4326887b1b792cc6313861516611ede110807d0c4e185420383f50f6e194c32882df0a1a2e8c5d34bfd96761d6c5b84bab8f4a1e8c5af8b5d15eb1d6c3ac912295e72bcc57a865b15c52c2e3d387a324262c2a5d3c40707ea0b7c3d287a3196232fc89e84f116be2d743ad8bfc8f6f08845d587b717e22e9c67c8d15043e0c641bb827b106e236c612505f8f0e1b0268acbf100fa2e8a389c7a70f461c4a67ccba70caa193c6e390ed180a2d0410f831906ee2ff25a0c7a90f4e2d6c5ac865b16812e9e03e8b6785722e8a3dbc221175601f43138615080e0fd416f87b70c9a2cc62868ba28e271c4c5b3870d0e162cc25b3c7a30f4e1c4c056870f16cd2e8e00f81c101e121ee32e91e315a11ede20383f505be2e8c32b802320ea33e443d887f11b6223445088390f6e09ea459c8f511652e8e32b802319b2101c1fa82df0c6618bc3d487a5184a236c41b887b19f22e8c5d34cf98b4231d427684a499b30b0c6bd4ca3a23a0842641d0d304ed31d603e80f10306302a5d5c6330c5e1ea43d387a50f46189c311840707ea2eac66782e30f0e03dc63a913d17d632c4604864f0caa331c3f4865b0dfa2f2c8f586a698eb03dc319862f0f521e9c3d287a316ea2d7c2788cbf0c9a331c3f4865d15a2438c3544afd8cb62bf2638cdc90726369a605c07d081218741fe801f0382001c60580e8987f43dc1084c27914e18b2611c8f5182f227c3164c0f9b7a01f4860823d23c2317a605d1b3030d2f7e2ae8442960b308c582866117bd301603e86270c461234886849497fb18cc31787a90f4a1a9c35484bd051e45725f6c7670ec203525d3c07d0382063a5d1c37721a92e8600781fe8f6f18b43afc7650ebe0352110c61d0c2a101c1fe83f5071a16c411087b71b1a34542d28ba30caa194416f8ba11b312e8e6c687a50f46189c30a8d870a1a13c45c6ca8317fe1d6c5fe47b78c3a18542d883fd07ea0e343d28ba31a4e0dfc5d38dbd0f6e302c2ee47b7880e0fd416f82170ca62e343db4ba7880e0fd4327864b05be2e846e14ba387fa0fd41c686330c5e))) (q (ReplayFast.packedGroup 6 0x1f431787a70f4a1e8c389870d108a13ec25d853f0f0e1bf406a8b7516c21b8c6db470d965e1e9c3d18b5f0e1a2d6a63ccc790c9a185431380fd0176145403e8633051a0a243d18409080e0e2c8cf909f15fe29f43c380bd1326046c6b190fea14f1bfc2ad4c79a1261c1c07e909f1ae631e43c384471615427e16680fc9003050c00384550a8601442118800a1271c1c32b48dd9172237247cc8b911f141de11e84489ac710243138407013a046268cc497001644125acc7a90f4e2b1c5ad865d16b133e63d387a316be1c2c5ad4c8381ee2dd432e8ad0905320a442588bd20bd31e63d387a317d60b346b98d7b0f0e2bde07b8c090cba2bda453c8a72275304e3c38b0a981f0994135800b180b00740034bd58036001a552c4fb1b65262e55280bd13152f06027826c96cf189c311841f09192b3e3d38ace968b02ec1fa840705ca185431385150f521e9c6b98aff1a2a2c2c57986b519f12bce3d487a715e52bfe27d8d6a95fb185431380fd0176145403e86330f4a1e8c25d884516be2d743ac8b56959f303c5a28acf0cb62b0a573caff0cb62b9a572c82111ea20d46414a0f859a0b1c6b147e98f4e1fa45074a5388862366844883490c318cc31787a90f4a101c1fe82b709ba1a9a422c4f709f636b23f4c7a7108a304c57e42218f520e5c35a8bc0841718cc31790f28363050c5b380e681fb03f4329864f041618cc31787a90f4e1e940d88ccf0db21e1c354837d051e32b4684862d0636227c37f831511ea1fa419988d90e2d06c607e8655041618bc313861505ae088428688610361283e4228bd50cba2b920d8c62701fa185432a820b05ae01f4319828d071608842868021000e0a24147864f180a194c20183fd0a8a12e42a48429097a45f4055834d062a088c1be831b234a08b40158a0f036221ec8fd8da683631b643c381b0941f082c07e864f141d06c60d88d090f46101c20183fd07ea353c8ba8c7919aa118c0c98a529a1307ac3a0c62d23aa204a0d8cd1923f6342207ec0fd2126187430a820b0e8206c42d886510c9a01f4319862f0f521e9c3d286270c46333c6e38d7b0046141c00384b70aea150c22a85490852117424b8da700561aa443d855b051e08d44ce881c81fb424c30e861504161d040d885b10b42193403e8633080e0fd436c878701fa32c41728cc705120a3414783770ee60df447b8cad11b608d440b81e681fb06c4326807d0c66188c30e80230a0e001c25b85750a86115421491bb01fa156a0d8c07d0c66101c1fa838b03624802605d077063106c603e8023000e18cc1c5828d1816113c07281430362061a849d0750e81423e3d487a501ee30643ad8bac9a6f110c35f8bff972e21a23a0c20b17fe1d04697c5771a5d283e319862f0f521e9435384bd051e18cc317837d21e6283a697c7a70f46434268ac7a90f462ca2686d111042133965c08868972f236c45a4861894e46a23a0cd1510c209f43a04a5b8db21e1c6114a498812188c2018b9690c3345415c8a490a8e195c2a1854900fa18cc31787a90f4a189c30e840307fa0a2c18c8317051e0ccc18d801f000e34bc0fb8a6906621a9c36d8393097a13ac5f884a710c2347c08f8cea90c31e8c203840307fa0fd443082111af631f468691631a7a359c3c381930f56296421c8a5a90c3209c414888d1096218445e88e11a6e1b643c386c10e3610e42098ce5023e3462845d06510b5345652485470cae01f4319828d0716007c03e862f000e34548d450818db21e1c3b9505d871616c2524c6330c5e1ea43d2801f0cae29246dc8d6b0db21e1c82e82b920ee157418c83330e36237445c88250421417603e80070c6618bc3d487a5051a0e2c35384bd1a2a15142a4842920fe3672524c6570aba4174524507fa3ae106282ec38b003e34bc319862f0f521e9482e907784fa1aa282ec07d000e18cc31787a90f4a189c30e86a7097a34542a28549085213ac8a584ed0886219443388f111ea216444f862d0db21b5c69bc41918e1345630e86150b62129c68a4a49803e01f4003855d0c6618bc3d487a505160a3418c8317051e0ae4199813d063607dc3538a491af634f436c87870e36237445c881903d5292603e87a90f4e0844413888d10da110c22084ed08ba03a4343804b149134be03e8007080e100c8958009001e098c8724d1580fa18cc144807d0c661ea43d384b701d647945244cd99a5e36f463ac5a509492ffe105807d0c66189c30a840707ea32c465f8bff0c960b9428a8cc7051a0e2c6538cd90b4231d41bb864b198e1ea43d387a30e5641741998ccb0dae18b444f88a111ea236c433882111ee0844107877317d61ad421f8cf98cc2300263ac62f0f4e1e9429f8c750dfa1b5c6654cd980fa18cc3d487a30976330c27885a520ee2d5a63ac55d00fa18cc105828d06ee1ea43d385a10c5a227c45088f511b6219c41088f7088611043b98beb0d662dbc330820c97ff2ffc66786d9041601f4319840707ea151c2d082e5051a1e1c612c37718471dcc83f88f697ff333c65f820b00fa18cc3d186270c2a101c1fa82e50a2a0a343c38377184612ec66184f117fe0e2c2d28ca698471b6431787a70f4a168429f87730dfa23dc66588db114244ea5b3d2490812189c2038b6683634924204861d07fa06c2607c7a90f4e34525e9c23503cd2d8e00f8b62972f) (q (ReplayFast.packedGroup 6 0x19c6313862321fe125421741f3880e100c0f982648843189c311842109190c8e13581f521fd03f63138623083a1232056c141176a001a03ec0ad00fa18cc31787a90f4a101c20183fd0646193c10d8219000e0c540f8826d001203f4882444d9b0e36442318d8081fb100c056807d0646086c0038219062a07c4203864f04da013c18c80fd017610241c5919f02810c8e056807d080e100c191864d181d0c8e07e80bb00fa18cc31386150a2a1134191884517f222ea191c0fd089a283c30a8627017614541fa840705ca02b403e8633080619c45fc873d0cb20c8c5a046718f4a18cc31787a90d520ff422683f501fa283c1c683170c2a189c05d8515015a1c3432c873d03da2182226c6150c4e03f405d851507ea101c172807d0c661024144828d0716467c2268671108a12dc56e80fd01760fd420382e50f521e8c40080bf12ca25a2400c7a90f4625945424671889a03f405d807d0c660fd420382e5051218543138515015a08b43d287a316be2d74338870d0c9635ec3ab90f48e1b03f405d83f5080e0b94056807d0c5e100c132826b219a07b40f7907b000e37140238b408ce3113407e80bb07ea101c17287070e1a196432b444d97d6102407e80bb00fa18cc1fa840705ca0a341c5919f051218543138515015a1ea43d38403089a19c4325826504d60a840f78119000e22440238801059a35ca400c801017a25e432d898c90032aa432d8a968ce30b346bd444d881203f405d807d0c660fd420382e5051a0e2c8cf82890c2a189c28a80ad0f4e1e943d187990c3a0ff438386570cb219c422685b1096e2b748be8801062222444a2870b131614fc09d8a7d017a25e448d8991125e25b44c4858506b61ba44164945955a02f44c94891955602f44c7480180fa03f405d83f5080e0b943198289051a0e2c204919f015a100c18a91a3003243fc0278140889b195c03e863301fa02ec1fa840705ca0a3414480ad0c5e1e9c3d286230c3a100c2a38545089a0c4409f86ff000e07bc131800d0ab5113620480fd017601f431983f5080e0b94146838b233e0a240568403062a468c00c90ff14920502056c44d15e6101c05683f501fa02ec17186550c2a189c28a86530c9e1e8c4008acf154a019c6e34801889a193c05680fd10020b1c6c84801889a2bcc32a86150c4e03f405d85150e272fac19d444d889a02b420383f501fa02ec16e86330c5e1ea43d288010c9a19445078d731b22371c389833315ca0842400c44d015a03f405d807d0c66189c30a851510022fe439ec6150c4e03f405d85150f46101c1fa82dd141e21145af87a516ba1cf4325870d10911cf639e8d729093370c5d58d988e1b185431380fd017614543d38b5b0f321c3467c884916aa0c4409d8afd20f62cb44f9853f112204b45a9480181fa02b450786150c4e02ec28a840707ea0b743d287a307fa0e3440088bb81fa25141fe83f5071a22ec1bf84fb1a3d251627d8d869177283c20383f501760b743d487a316761acc59f48498f4a1e8c400cc4316bd12ae1998ba6889b212432c840707ea02b407e80bb05ba01f431986270c4618741fe88010ca2283c567844d088e112c0038b590a8e150c8dd842309ee125c6e1800b096e156c15b84aa9003196440048498e0e196420383f5015a03f405d82dd00fa18cc31787a90f4a189c31183fd141e195c567844d0896001c2a191bb0846346241bc7a70f4a2f8c3ac8bd88417102431384070236002408c40ad8416195430a862701fa02ec28a86530c9e2bcc0568dc71b7213ec19d40ad8416195430a862701fa02ec28a864f128a36cc5528787106e0ae410f86c1015a22ec8438848906f03f432a864f154a185431380bb0a2a01f431987a308120a345af838b233e2ab405e8993004a0d3441b494584162bcc319862f0f521e944a2821f1815251620480fd017618cc03e820b0caa18543138515067621145fc919f096e1ea41448acf15ba03040618945127a197c49a4af38caa193c03e86270c46123424a88ef8036443a105c0fd01760fd420382e5041521263d387a3219e110a410c7330e310cee3d48af30676198432e8bc486771ea43d38c010cbe2f1a105c0fd017601f431987a90f4e1e8c204828904160cec32686511af6371c1668acf088e2d6427b8dc3096e2fe456e919f12ca320a19dc20b01fa02ec3138615165e0cec6bd864b0a2a2bfc5ac8d728e7b03f442287a70f46195c6d98dbd0eb2129443c88f510ce208422190ef0aba0ccc395433b81fa2cbc10580bb0f521e9c3d187990c4e185428a88010cb2192c3438db908ba13ec21f8b5f16b62b1c686886707820d7c19d88f51092227c42b913b11de1cf2597c20b01fa189c311909f1af6192c5a2848d092a003403e90fe900320041a8865695f708f410748018f4e1e8c57d8656841731e45978575004e01f4319828d01fa02ec204838b233e082c40047138aea1c4a105c0fd017618bc3d387a50c4e188c30e86150a26113c2a187130622082c8534b2f98f203f405d87a30c4e1854597851515fe019a597c63301fa31e403e8289051e0a3405d862f0f521e9c3d286270c3a18541c590930d0e145422e8b2f06660c4410886ff104e208457e888d11ea16c44368815096e2d842ae837d0882353c6db91ab19d52d86311861d172a150a597c6150c4e03f405d85150c66) (ReplayFast.packedGroup 6 0x12ac61f4c0b858209da601c46b088130062368e0697f31ccc3774be783b6075c0a14bd989e642c42504bc788ba11025e2c07103820bb25e0c4ed0d6124063248900976b14d408d4ba58bb20ec43fc4ba389ca10d2046c0f501192e5618d8702971b11942204b87847e079a5bcc0710382145c07482d302392d861158229057208b413b910103cd2d6e1a6822a96ab0ddc5984a6980d643a24b7c733182e488c38c49658c92004c21a49018026080a47ac4a108ba12f421848e984f20ddc47448f186360c5a474c317063607aa46dc4f3088523462d08be68fef0e9c3fb48cd83a24592463c6b912c90d6603e8358917302b491f484d83a221323cfc79f246922ae03e9112889b02b422648a980f22fe244cc79f12dd2236056923c90e71e8492047438f3e1d0a0cfc1d1033d06760e8819c833307440cc419b83a2066a0d0c1d103411cfe3cf873e820b0754082410183aa0402364c7a10d9105560e9815482a3074c0a8477b8f3a1dea425c89910e5204644c88108faf212c3eb47cd90961f323f9c88d0fe51f5644687d48f9722343e54841918e2102090c8e90241222e474888a910f23a444348839202220a452c8b911a11fc645c87f08fa7236c3e9489b91ea22aa3e2c8f50f89224e47888cc90a723c4454462d914a18b2306c89b0c192146449860c87d7214c1f547eb90a20faa090c7eb024106ee0e781ba837b073c0de41b7839e06da081c1d5020506fe0e781be85ef148c17b498783b2261a053c0a714d120263d2880896a71e9c8bb4a6783ba299a472c1dd11c91fee0ea87fa93f71e844fd4b45801e474a59dc027235d2cbe2c99192965b075c8d34aff8a62465257ec00f22852bce5f5913e823b077408e411783ba045a08dc1dd023506b60ec81ac8233077408c41ab83b206aa0d4c1d9035106be0ec81ae8da71ea4369415b83b6056a578c68b21e51d563d387548ea71e9c3a947518f4e1d420e5c1d703951e5e3d187968f2b1e8c3ca47938f461e4a3c8c7a30f211e0e3d2878294fb01b453e449383ba124a572c07b22952b760568d86909f090c1f5884f105723a4415485587d618348c1885495b706940c6485787d6215c42a4aab838203a254bc02308b523de0348107016522d611a820e8a2f01c45d145118c5a41b445a42e78a2e184c28842e185c20fc417348a18a92105a44ec8790949218658b807d0f521e9c34091ef2405204e1668b5e815b204c34780ad00fa459a409c68d015a01f4311861d0c2a18d431d863910c20e2c2d8855b0a890df6844881481fb18dc33f40ad8d1a01f43d387a3213602b407e8cbf0c2a189c28a8db30c4636e436c878706fa353c54b884500f612dc25d84d50b421234585862d045a228444e88db11e223dc409877303ce0ddc147828a952f36cc3d387a30c4e188c6048a830e662a5c24640fd81fa02b46b5884701fa02b46b5807d00420b5c113822d00e60a241478db90db20df46a78aa98e82079a552c89d0c592a5e1c98db690ff01cc578486780ee10261c5828c815b34bc05641f5a17e12942d088670a8d02b6056887f0d1e01ec03e84090c4e1854203840307ea18d4212851517f2072c012834d000e08a40a081f517811466012851895071e9c3d180f71812196c5e5487f8d1e03f43138623080e100c6b98d7b0f0e0df41328b0b091a1904879487b8ee6455c43f40ad81fa189c30a850d015a21ea53ec68d054e0a2a44fc84509e2330a43dc7a70f46189c3118d731af635bc3c384f101ee3024399865b1aee2f2c436c3930919219e2ae908c8fd31294338c5a10a8d109e5bc8440884b01f414ac34d052902b6598807d0812188c30a840307ea0e2c012834d052a08a411581cb050a02b2210d0af09490c8e0128148852b0b5c010822a81fb1e9c03e87a310da1e9c3d1807d213603f20f9c8f1052903f60f9807b131618c407e83770ebe0c64146862d06660ae483c889e81fb109c2d080fd14b6371a07ec205131607cc03d8323084e10842ae853f01fa2c2c3c384250c5a227c47a88670882118c3208da6884b2c2c3c386d70c7e372207ec6270c46123407e84250ce11086102898b03e601ec19187a90a86108458587e90f0e29f427d84390d66333c574801f046a08f443d800694fb152431386150676145400f80070856369c2318859970e10fa191c40708060c8c132442783e601ec4c58631040a189c30a914b097215142a384ed0a2a12f407e8549084e15748f1844310ca23c442c84191b46304c6d3498f96f210520f9c7a700fa1e8c0f9886da13636cc4c58631040a189c3118407080636e43c3837d0c8209942468b0a83f3197c56d41f38f4e1e8c03e909b131618c4102840307fa21b418b81f3131e01dc14581f90c7e0cc24c7c6270c2a14344c5861d0b6226342a292370842263a436c6270c2a14344c582050c3a0e2c2d885450a8e10842ae886d108a48dc2788dc319861e1c03991e3161521b6102844310ce21b447a888d10f2209c66c833b045a07cc524c20f06660c524c8c68f0c6926365418bed1319262607b87a90f4a26224c7cb0b0d662c124c6c7a50f462e324c5c68d12f126265d2875b180519d65f6867492f301f431a496d8382470245dc4630821218620183fd0c7a18e4416c331062d200603e87a70f461ca439387df86661574651473da29e0842386c88d0fbd))))) (q (q (q (ReplayFast.packedGroup 6 0x1434562844d18ae1ea430e923b18ca49745d584f7197e436427583970d662d2a92ec6230c4e123430a82210a1a36cc3898ac5089a315c05682c7117232fc929c24b24a531963118627091a1854110850d158a113462b80ad09e2118c5d587e718ca0b1c1258cc724a74364462523b8c46189c2468d9d1b4613c45a08a8309422bcc885875720f91d763ae876301a923fe47f8416933b1e9c3d2899d03d123163d487a50c4e187420383fd1189478e15b86ac8443263c21d82211892190c68a83fd015a101c15b86230c4e12343d487a3158a113485e90db05222c5658f8b1196222c5286dc40708060ff41fa8d5722ea118c6a750bd880e100c1fe83f5193232442319196963f2fac3d487a3163e1ad45904d158d1601bc26e84b698cb01f462b8bd711713126345897897af006c11347138e262b3a562c7a90f4634545f58b430d662d1a36fc0ad20fa18b484187b104ee360422684148877263c34580ad00fa1ea43d387a50c4e188c20383fd0c6e19fc35486a70d02123c26e825d056d088630a86270a2a13b44c780ad18ca08841168ac50c8618fc36f843b1922353c56e8bd71b6d10ee21d8d911932355c5eb8dc48e130a44554443b880e100c1fe83f50e12312421d9196989310ec6c08da517af0a44578c6d715511c26203840307fa0fd421d91748dbf01d485e443b88c601f43d387a3082a216c844889b0876199c2ae87270dbe1c248ec46df882a218c8848d5d1b92476436f81e8958b263c11086150c4e145403a868b015a1ea43d2840707fa1aa435384dd056e07bc003802123c5263e3208af084433194056807d24a6089c4c78221189236446d987e717ae2b12624c6230c4e12343d48acf161622e435a8ae8931f02b434586150c4e1454311848d24a63124632807d044e13b4110898f1b2236cc3f38bd698931ea43d2840707fa1ab43538643056e312486d4bd79b2213b43d287a3094e20046e3878720be2ddc5b688bd0ec21ed413d498f8c46189c24680ad159e22e491d888d131e10fa110c07d24a6089c3118627091a31943d48d671ae635ac5678b0b08c6088435a84a717ae1d6439252578c8618d2929c6270c2a007c28a4c658c2a189c28a80750d1602b43d487a50c46101c1fe84bd0d5a1a9c3218641056e123463290bd1892436c010801723e2494a86dc07d044e494c86d91f0a4a734f46ab8d4305862b3a624c07d020e035c11391f1189234f411e8d56a3e347c46318235189947c6119823f1ae5319605687a90f4a12f4356840707fa126403a868b0d4e190c15b90bd18ca02748f84c6580fe188c313848d0176319462b801721b7002403050bd880e436a632c7a90f4a2ba4576894b0a3e17043fd84c911061f82416cdc503be1ea43d284bd0d5a01f420383fd045a42f411f8d7718ca00a41139253105a038c16b8bf7056d20b603e8029044e077c3d487a5097a1ab4203840307fa0fd4171827d1059494e116807d03be42f46bb8029044e1ea43d284bd0d5a101c1fa845724ae496c6e09253193a0a9c171525b8f521e94356840707ea1a2c25b827f05c5495e25e92571b8201d492cc68b096d495e0ef9253193a2c1e0348b06a4ab18dc3d652538f521e9425e86ad080e0ff403f84c1056e369432091a8a4a30da43a9524f85fe046455d811aa49b00140018119022e0c24031524b8b2e16442a152478b8e16c2922c07b051a12dc072923ca483004c218523f805208aa91ec3d5039548e62c9858b08a532ee65c8cbb0c55198e3998662a46b1174341506b862e0c541bb833320d548c607880e905fe0472912c34d0445488627884a0a437430c25052138fae2202908c141241b16440ad51838a92460a905c55d240f15242a1520589da110a901ce6f2403047c72f51fd874e0bec20546ed8e661bb2851c277051e428c0ff51fb88f209aa8f7c3cf063147b646e8824a3a7193c8e951eba3021d0a8f2c46b087d47861478278a3bf13cc25051d588ca382a849d0930885474e1268226a39f0dac13551cb865a0c528e4c55d08b547160079090a36b00a40118edca19f433c44051b38946168483a51af8c5e115a8d3c7b51179469627891a3894a46862d08547233f157485350b1891242c28cac009023102e605c80030169464e08f8f5aa31b0da43a851878aea150a8c1c5a10a8945f622e822d14ad23d627988f48f5f1ebc40b5179823e3cea47ac8f5087d45de7be916d823e3cd28b2c2c1213644da8abc2b90421453e83e862d22161ec48a5c4a3228f16842a291438a92106289fc57508b144ee15e8442a26b15742a151298d0619fc893c3730ea1444e2c68542a20b004421850fd8aaa1512879c5590a8543a622e845684a7193c12983430451439e27886b0a1cb421c22050e3831207640d2862aa1c31d4434350d58c7218d2869c70d107143463988680a19f1ed413b50cd86c22152860c47308ad42fe326847708ad42ee11981e6a1672fd485350b1801a45ca855c5290861361e3268d86a14f13c4221509f89e210ea84dc3772171303e83e9083181e09ea408c81107d5424e2768516a0f71684252507989da42ca836c2c10421361e23b84589ac72fd42204d198c7600448b984310b16173c3154d0d8d0619fc1b98cf98b1e1d42675d10104ed336631d8634990742ac2504c79847a43d2621c23321e9304e2318440981f) (q (ReplayFast.packedGroup 6 0x1e9420383fd008e132c19c8b17056e1ab429184bd0fc2220e27887128fc32b746a7829119211c4e89084a08ceb365436b8ad48673014c31b87a900fa1e9c33f822109961c4c24480470d0208b422e86270c2a143405687a511061f844468675087e21a4437910b223e128410784bd06661ab419c83148ceb101c20183fd07ea458463e8c4d087e219443487c32106442c01c84a1094a02142d0867504f122363f080530c6e1ea403e87a70cfe1174340822d008e132c11087130912220c05686270c2a1434203840307fa0fd44558bab22c11f8602986370f5201f43d3867f08ba1a0411680470996088438984891106189c30a850d0fc1220e5f584f115ba35ac62d8c91041a209c41187cb2186420c01c827704f602145f684a2908b0b1c1618cb08fc32b744468baa8e271e9c3d4807d0c6e1a0433f80ad0c4e188c247825d1189132e02387a70f5201f402986370d0219fc11086270c2a143405684cb1106097486c87e1227a1c4c56e8cbf108a2eaa3f0c0530c6e1ea403e87a70cfe1a0426588830c4e1854110850d21b2011c056840708060ff41fa8d6b22c213c43f08cb091071ea43d286270c46101c201848f04c6139c15986ac8997011c02986370c4e1854110850d10c2139c00884350f3e132c56e8cbf108a1f861638baa8997189c30a850d015a13c4265802514d1132e30a83fd07ea491c1c6898c808f1e9c3d4807d00a618dc340822d0cfe1174313861504421434056840707fa36b46c684cb008e0adc3f08beb058e0b0c6618d6f21b2008486b8c5f01e600e421f88738f9a21ba3f0c3fd015a088402984cb080e011c15b828f1b1a36b43d387a900fa18dc33f845d0c4e185428687131ade21843cf889f087e236413b479f804244aa389c7a70f5201f4340840708060814455826321b2227a023c22100a6132c6a980ad1b1a36b43d387a900fa18dc340867f0c4e185428687a50c461ab42918291192a139c430848f1ade436400480470586227c2c245238f521e8c58a44cb815a36346d687a70f5201f431b8681045a19fc22e87a50c4e188c58b825d1ade123c161820d104e208c84390830882157423886ad0836150a238c28f04ed014e03e88b90c82014c31a4139858641ba029c0ad117204e41108471192a363432086270c2a143403e84cb0d36014c16382c3163e330c6b78271052200845d48d530456004c1dbc3110405014e11080ad027236346de86270c2a14343d487a500a62b146ce8b4080a7088431386150a1a22e432080ad027211c464a84cb0d36148c6c68623092a014c20d8b7b00b20edc90b80eb1b8201c436b8d2720fa0dfc6324523815a36346de807d0f521e8c31386230e2612545b38bd703fe35bc6a982c305222c42265c221015a22e409c8d8d08e236f46d686410c4e1854286807d0f521e9c3d287a30c46101c1fe86ad051e0adc920845d092a132c5eb8d6f05862d6413b8b6f106a422483284410422157438787271b85132e1fe84070f521e9435682b71b1a08b48b5824b23f235bc6e082c30dae43d21dbc0ad1b1a36b41db8dbc88e3088405688b9027236346d68dbd0c82189c30a850d0c4600442738431092a43641dbccc3113e0b1c3cf42f3897a1ab209cc8b90442189c30a850d0c460bcc5628495001a04e427b8beb09e232fc00b800715ba0884056861d0c2a0ff41fa80711a3e16c41c685a506fe2ce21cbc24b17ad04e623888b90c4e188c30a82210a1a0bcc5628495001a02b403e87a70f460e5c6c8813917ae283c65b801709962bda09ccac500fa2dec02c805b099604e45ad8a0e82731ea43d1813915e600ac1fe83f5196e4364075887300e20edc1c68ba889972bcc3d483fd07ea1ad43ac89890a462fea1cbc4710c4e1854110850d15e6188c1798ac5092a22e403e87a70f460e5c5eb87e724be2bda1cbc2c705760b14313861504421434579802b081a1e8c02c805b24be03dc4c988730a4e01fc2738103072e1f842e08883099521ce3d387a30f3218741fe80f71812264c50881d50a4e040c1b0815307d60e743fc8a5888e322e431386230c2a088428682f3158a125400680ad08e21e7e5ac8b7b0b0b1e945ae87a316be0ff41fa875b0eb22cdc5ab8523871a061400344718c4e1854110850d015a11c2179c2210c4e185428680ad08ba494c27882f3168211c65d58d9085e7494c27888b9081a189c30a82210a1a02b403e92611b221f9c1638cc70042089c93180ad1b220aec1628c3315e61e9c3d187990c46100c29186b510e6302446488cb1182230c2c2884b05e64604238879f00562df48c5815b164228441cd836110ad498e07b8787108e371a930c6270c2a08842868af324a613c422e8a8324bf1d5c92ec7592195494e22e86270c2a08842868db324a62d04541888d0f0e211c6dc525395ba1ea43d28beb1b3b2dbc32d80f716e21d5c3ad908498cb420c13d4b6f97d61ea43d387a316de1acc5ba48b98c4e1854110850d0c46123456288b9169736f46d684631b4122e65a58d9d09e222e46328da29173188c313848d0c2a08842868ac518ae02b43898b411172494c92f4d9d8c46189c2468615044214345628c571b66367492e8b41098213dc85e90d9197d497e3118627091a1854110850d158a113430e82c724ba32ec2318cc6a477190c3534b4b8c46189c24686150442) (ReplayFast.packedGroup 6 0x1ccc3628507108a00a491f8227066608b438b86b50cc51b1e204863705020274023807d1b220b1c3f38cc70052089c2838d151155161620486d5098a41f45cb863700fa027434592570502101c1fe85851b221b1c68a82b71932148e14885228d8f13b482f45858daa41f45cb873316de417a262c4090c6e01f4023809d0d16495c1408d430d8e357436a907d172e355c3998b6f0d8a141c6568425858e417a204cc4901390a0604e868b008e01f4344807b0c6a0a2435184b9050210244388d5c8813168403d828d06b30ddc52d4281813a01ec345804700fa18d414486a309721684146837706b21e9c3d182810aea1c9c52d8dc886731b5441042bb859a0832140c4070416189c023809d0d1601ec03e863505121a8c25b850702320a3c14683590d12263c15d8339004e188c023809d0d1601f431a8637131e189c24b8403080e1a24136807b05121a8c25c822708b247c429f82808673188c30e840307fa0cc42ad83150a8604ec2228065045a2bc215dc549230d0a0620386890806098c023809d0d1601ec03e863505121a8c25b8507131e230456441b1803a116204ec7a90f4a011c04e868d00fa18d432086270c3a082c27586ad0c6e1a2430a81b1057601dc1408073098a144c3f0898c8577100c203807d0052089c136807d0052089c31386150576109428942bb80fa2e2422b420b8d1a0a9c0368288836306c45f5809d0d12011c346807d0c6a18dc31f86410f521e9431386230c3a185427586ad051e082c28986c515e6219c15d82cd198632ec6538c6d0b6216942608be8857734f46bb86e50dba3422105c0730416102430e86150b62151a105c20b004622e2105c0730046189c3118497088a0aec07541b1808e0274346807d0c6a18fc32086370d12189c20381b1004601cc144828f0d460a9c10584ed01d6115c08e82bb809a001a105c407080609943d387a5041636f46d18dc5193213043588b4f0dba2d32105c07d0f4e1e8c5678b5908ba11143938acb04160aec6e18d6f1b821ccc11a8b0285770ce486f82bb17a6359a19cc8b1154a1b0438886d71b910aee86f90a903ce105411a84c118f9082e203840307fa0fd48ba8d531ab231dc6ae84c10daa1ac20d8c4070806099403e86270c2a144c0d8801d08ae11741058d53195a355c27b8b588417082c36287a505762d645ae8da31b8a1b8c36e8a0e85770aec11a8d6f09ee32c215dcdbd09ee331a105c7a90f462b4456686b3158d06c6203840304ca189c3118497159e36f46b98c63198e355c11984f7158d0356161820c813b011c0138739008e01f404e80d50672211206ac04701aa189c30a8739013a144c3cc820b0f0e1ea43d281b10d662dc43ac8b69030621c44638cce8363011c03e86270c2a1ce404e851308ae03543c382bb0b0a2124265921f069e06c23ccc7870f3223443598871109123463d487a517f91e665f586b513111ce606a87a90f4a0ff41fa838d098a1ce45f68759176e1ad459e47398f4a423c35a8799167107de0fb8316813b0aec0388007013a1eb2179c28f05e5027631384070139035615d80470c4e101c1fe83f501aa0e3439c8023235a234404ec09d118a002c08e409d8f521e9404e48d187ea0ff406a838d008e1ce401180710f5b0704073473980fa189c30a85131675082e31384070232046c105806b1809132e3d487a50c4e188c30e84eb118a132c35645dd809a04720d8c407080601ac00391bb001e002431b82630f59035618c834d01a9027604e809f0d5903de03881870136039a06ac6c701aa011c03e86270c3a185401380f7058617742d88b3b0aea144c03881c1036246b207bc04701aa01f46bd8d6f0db21ce206ac04710e20c646cc86d90576360407b807d0f521e9c3d2833301aa365431f86fd0a92228c31688dd0f621c5c20b845d0cb619fc6c840d58666366436c82bb1b1a01f43d487a701aa364431b867f08ba2b144688542958b360452cc549141f475c20b48d18aba0b1438d47998d6a234239dd0c910711ce659d84ed0e691b1e43880468577011c03e82bb21411b165b787a90f4e1e8c5b242bb808e21c4199804715c20aec36283931b891b1619982bb09ea10346388b730f0e1b64023807d0e6a228c2768beb11ba283c38d8029239113d61c98dc08577011c57082bb01aa168c6e140d58f521e9436b85a3186e366461387b50e6a2fac5b784f504f61cec39c837b01aa1d6c3598b7081ab1e6407b80d50d8e1b14508c7770e6f1de442a47358c5a430c61387b50f521e9435884a5097a2fb48f086ac8b471b5c39987870a3f1c5c162c8dd11450aee03e8799186636f46c88dc70db21e1c45180f701aa23743bb87790e2e1c6c39b87350aba0aec27684f708b6008c66342bb8db241f45cb862d21861ac4252905f0a3e168c16282bb10a9283e57087a70f462dd407b84070806197432d8ad123f62d1a4c9cb3911a31d6c5b548c18c4e188c2038403108a0a8c1319255092e23046b982cd198d23063d487a716161ad46068af90cc22f3245cc07d227d22ae03e80750a0e03ac5a88456908b101c20183fd07ea44f44229160913f36541638cca911b1e1c6cc47e18f522fac4688c3b0bb9132e0f7800b24aa125a19cc34d247d08863d981e680a7305c44d8666808f014c31b87a900fa1e9c33f845d0442189c30a850d015a))) (q (ReplayFast.packedGroup 6 0x20ec6e187330f0e132a39cd0cf094119d620684c50502011c15c8c2710761ed46e084710f521e9453286ac89971e9c3d18bbd0ebe132c3d387a3177a1d7c60b9223214a1c5a265c281099506e620e81b90139132e41d8dc2837309bc31186270cb2123421d8047093a46c424b82810c3a185420383fd07ea001c171806900e2037c462838d0b6206bc1258675037110ee21d8046893b188c313848d050246ec265441d813a196414080470c4e187424e80ad0d1a1a243ae8a7d083a09fc416883709d648242ba8738906f190420f91a8905b1024003441d85021ea43d286270c3a1ab4354841d09d51d76056868d0502011c3d487a50c4e188c30e828504fa1ab4354841d092e13ac36fc01d17ed19d63d487a70f4a19d45f68759176e2eec32e8ade8ceb1e9484786750cba2c043ad8ad88ceb1e9c3d28c1d0eb62eba262c6d7108906e60dc86750f46062c0b78d011a65127604e8659008e101c1fa8d99093a365417182df004222342628b07037119d63d387a3183e2fb45de44c58c4e188c436449d8db21e1c39980471146305c46e889b0e2e199c199822d082301f420383f505c60b7c0108228813b127420886d70502011c3d487a70f4a1e8c33a84c51b42370c6c6873317c62f943ad8b990c5a09f43d8809d0d59131624e84110f4e1e8c26286df1b4d131633a849d0822101c20183fd07ea1d746cc873309891d7620886d705021e9c3d287a30c3a18543ae873317c62f943ad883720ba2e623aec7a90f4a18b43d88415097a130435682a7193d19d6424841089eb0a043d487a50c4e1874275923b1189127614084110c8213d433a807d008e46c422c845709da127436b87a70f461cd442346c78c821ea43d2840707fa1ab492087e300220ada24ec6d70f4e1e943d18d8d1b321ccc83e8be317ca442c41b8759093a14fc25e842c8ceb19044c5441189ea1964140875d1b82372436c883b113e3654613907d154a442488590a9082219d46d28641162646a233ac7a90f4a105425e882d0d8e1ab2208c68d008e1ea43d285a10cea09f435686a9097a19042a284111b491d7627a86590502011c03e87a70f4a101c20183f50c7e22e48d883930dfe0b8c16f875d0cea0c448e18229118a4254136475d89ea18fc03e8047117246c422c87a70f4a1bf429f83930f462f745ed87570eba223233acbed0f4a1e8c33a48b98c7e262a458c68d0c6922ae3469256913f35643448d948ceb2e743ac8b9a89eb02b433a87a70f4613d444f86df1b31227e33a84f510931b5c14087a70f4620ec423cdc30dbf1ccc3c38be489eb103414086df108a20ec27a48458db231c241dc62d184e430c3da86e28dbf02b45b94675815a19d436f86d90eba36046ca863f0f4e1e9452c86fc8ebb0a0402382b9154a18b461390a921861ed43718da11b8211c43d487a50d5a485c25e84118a921042371c04705721ea43d2827704f60a3c5f68b130d591b7e0568281008e0ae46e18d990dbe1cd43af875d22451b7e14090ed1b8519d605682810dae19d46e18d9921da1cd233ac6d7008e0ae43d387a50f461ccc5f18be50eb6309c3da827b015a101c20183fd07ea3604262cbcf19c110ee20383f505bd0a0614086d7131e1b8c21d868b008e0ae43d487a5098a190c35386a9097a0a3c36f44c585021b5c262898f0dc610ec02382b90f521e9433a86ad097a137441d8aa52152105485e90db05221b7a41dc44d23b119d614086d7131e1b8c21d80ad0db6011c20383fd056e3454276883b15ba113433a483b851e208615c906e9003118c56a44c5931e1b8c0568281008e0ae43d487a51b021314356828f0dae41ba262c4c5131e3524371843b015a36041408047057212f426e8c8905221b5c36f46e3931e1b8c14086d7008e102415c8c490c6e20043c388e29003368c60b9223116601f436084ed08b6157447187e18e661c52371c04708120a044c787e10dc51f9e2d790748fc301f489f86db088a1ce23ccd05f1ab91ce6311861d0ab6150a371c68b0dc601ec1408047081201f422b84b708ba12f420a87b10e231b5c31646e3808e01f420383f505c6141c59d46dd809a03a2291c29104ed1316345807d24ad0a061408047080e0fd426286dd0a0e0b9429184ed057241f45cb905f108e372236ec4c509da263c1408da5087636dc6e28463008e0ae456a86d90a4637244008d768d8b421c21f44c58d16011c3628005081212dc25e84c48d8b0a044c78da5008e01f420383f50d8a0b94171925b0a4602b425e845708ba4762363c28f03cd1b16140868b131e369403e8075096e12f4262845708ba10543d8862d0db221c46e44585907609ea291c07d0f4e1e8c36c92331b911316140898f1b4a011c15c80ad087636dc6ca8dc508c6105442e87b1210618b43af827a8813101c1fa802300520b92140c68b0c7e25e204ec4bd0829011e023809d05021024262863f10e2372436c907d172e16142628281081218fc6ca807d013a1a2c92b8d59080e0ff468a82b70a4632722c2c4ed0a0e227c82f44c5898a011c2c284090c6e198e4388dc6898b011c2c286d7050213144388d98898b1314023858500fa2a9486f8663170e079c116823510e2319c5eb8d7a8cc71314023809d0b0a1ea43d2828f05221ab426e8871193d161636a8281013a011c03e8aa51146214c46e85850d8e) (q (ReplayFast.packedGroup 6 0x11363d88416887745ec14c4407a1ee43ba201c01723590fd613d90d301990ef63ac8a94872701ec145433b80f60a32140c64506610856279871283f300a422c40fd85422e82071c00b177102b63ff8909037502763c3871480fb224c55240478f521e94313861d008e0a0404e845d01fa038c6de833b0d1a01f435386a9054e09f4275821516160ef4582875b03f101f619d80ad00fa027422e828101c603f46de86411b4211b462f801d227d0cee19d828101c61b646978dc286770a040718d8d008e0ae43d487a520fa420c19d84710d590cee14080e31b1a41f484180470572189c30e840707ea0cec201837706fe349c13b839309d6325432082911aa6004c18c82df042607fa1c9c28101fa038c6de809d008e139c0358b4b1b4246c4236839288070a0407186751b190e4e5fb8c5e86770a3c14080e31b1a208402340e38676038c206839310e213121c9c0e3013a117420186c7097a0cec5e08392880701f407181ef8c8222c2071c33b01c6027422e868901fa101c201862707260a0430a8513008e0b5c13281ef16160ef43ab80470676038c31383930502185428982d701fa07bc04e8689080e100c13283bd08ba2c2c276925c881308d410641ef907a0cec1c984ed01fa368c6e288470cc61ac2071c33b008e10241c986270502185428980e3000e0cec023840908760e4c31382810c2a144c07281ef118a49241fec34d028107be19d839309da03f40058b4503de0ff46c886e31b450ff619d839309da027422e804705722c2c1de8af51b0211b462943bd88ba1e9c3d287250cbe196c5844393813a1174023807d0812115a19dc0fd013a011c20383f5015a0cec318864118ae16f427a433b86762b7441d86d91a5e36e219dc4f1008e0ae43d487a5089a0cec35486a7051e12f439c433b889a0e4c023840707ea02b41de82e3004203f404e845d05720ff419d828f0d3609dc363883918ae430c25285a1131a0e3484a807122490cee2268393077a03f404e8281008e0ae403e87a90f4e1e943d186270c3a1ab425e8739094221e444088b30f6a09ec38884eb093a0a4419d801303fe092c10987290c4611742358a830f0e319a388c047080e0fd405682e301fa0274273909518ad127607e809d08ba326454187650e690cee07e809d08ba011c15c807d0f4e1e8c6ab8799105a0cea226c3bd015a03f404e845d008e0ae43d387a5089a364436384bd150628ec32d8c070eae1ac21dec2810c4e18542864393815a10ea179c013000d03f604e845d00fa1ea43d380fc84eb0c840f4409d8f4e01f43d482750c8202743408047080e2b8405683f505be084c14086270c2a1434171867f09120084056862707fa0fd48958b7923b5027613a839304ea190404e80470f521e946e283bd05e61a345c142f3813a371417983bd008e01f420383f505c6038c59d42f3813a36441408dbd1b6620741798869087d0ef6140809d1b7a0ef4056881d1b220bcc434843f1b650ef613a804700fa0ef424e840908ae20dc003449d813a0ef43448d5704ea19048d487a90f4a1a34354828f097a13b424e887721be46ac67b449d850212846de43bd813a0a046de8275008e36448d883bd09da0bcc40b849d000d188e82f8dc6893b004c0088d57193233dc208c29123550ef602391b104ea01f43d487a5080e0ff422b8007002646ec20f91e284eb011c03e86270c460ef413a8711236210ec42284ed08b6115c24e8497000e011c20383f505c60a0403480d1118a092c208813b00b921164308281013a09d46de83bd1b221c444228dc490c30a0404e82751b7a0ef46c882f310ba368c3d387a50c7e23fa422c6630e690bce02382b90f521e94841910b04ee0bcc25046638daa198a388c09d04ea1c4440ec281246d1c46311862704ea123404e83bd1b220a046de804705721e943d186150a1a2f2c57a8bc88dc70a046de804705720a3c1598277193220e4260921a84eb0ef4023840707ea18dc13a886105bd09d613a84bd0f4e1ea403e86370d02011c1de843b04260a043d186e31b423604394888d108a20ea371c7a70f5201f431b8681008e10ec1098b17045a0a043d18729103a105442e88630f62420c8859109133a227c37187111b29227e6e18dc110db1b54316481d8502350c6a98d5d0db220ea13ac7a70f5201f431b8681008e0ef421d8213162e46c411687a50f461ab4147872904ea21b440e8d99113e350a40ec281103a370c6a9889f8daa2aa240ec047057209dc41990df03ce20746ae488d850236846c08da7103b1b5441d4275877a011c31b87a50f521ab414787a700fa1a0421d8213162e46c411691f90dfa0c6c2a4831906ee0ef402382b900fa09d46c08b611a9109d640e84171a862174841827490db01f46ca8b611ab10ef614087a90f4a189c30e868d077a18dc43686a8877b20f404e83bd1b8920f634682810f521e94313861d0c7e20f4436c6a710930a9c27543bd813a368c423841521520ef46e386d51549211e1408dbd0f521e9425e84c10d5a0a9c64c43bd90e202b210ac689015a0a04023807d0c4e1854203840304ca09b416b821508f20ef204ecd2f013920b610987288ebf13b4651475d846a079c896820c8997447c457441d866606e618d8314813b027420e81b909960ddc20684c520e219d689c80468997103426282810cea) (ReplayFast.packedGroup 6 0x584682444d955610040ee81d703b20fec20283f3190e316c226893d1442317c5368c6f0252314c54381f118ed30de08f8c72889b31bc62d81dd03b21134091892c889b31bc62d8aab190e10041fd840507e6313462f8c3718f6312461d844d066630e4104800b103e318c63b4c3798b6317c6378aab190e10040ee83fb080a0fcc0ed8c6718722a540328c7718a630dc1098c3a98cf31bc6338c5a91ff23fc0d04c6782461132631d0a921be105c09681e898bf07740ed822d005a019461c4c5b83b607644d68c4900020ff2629c12b025220b2624cc4918dd3136000800303ba075c6294c499892316c62681dd03b601945558015190e00040eb81430a7e281c2a6812f19360cb44fc4c5b83b6075c4e4800303b20624504816318e5312662681dd03b6019461c8c7b1556005462d800103ae04ac09481430aba317c0168c4898bf18940ee861f12f625ac196855a98b700040eb81db18ad313663d800103ae076c6268c5786660502629c2b9017a039c6354c4d845a00040eb81db02861574624c57508923232226c02b1556321c20081dd03b210140ed892d135a00b45188c37057230ec199821304c631ec0f8820918de291c413812d089930ee0ed81d70002050261bc1d903ae28840ee892d0002000c0738c3695570004001840103ba075c0ec840503b6004c006801118722aac4968a21135a00b4518814104c6084c1768c37987628f2555c00d002230e41f9840508020fec0098c77186e08cc5558c7a986f00446378123186d30ee05e8c6a986f00340098001080210140ed89e118670ff41314aab802208140008aaa983b11b42318c5896fb14bc5be4c0d86d60d8c11448ad88da1ccc20b88ad0ccd03be00782b3040503b6076800501dd302603881c112da301e0c38c058b9a1fe25fec481003a115a5fdc05d00c614e45334bed862a2fae1cf831897d30d8c321820097cb13ec8754be3817a0f0c0df4bdd86ca0bf4109826a97b700640a44bcf979e0c645e9c3cb03962f362b88bcc979f0f4409e81cb179b17bc2a34bc9a45a1a9a5e0c633045608a418a831907920bf41b5832b08150ac62c9858b08b10abe15882ab08150aa615482af08152ef61d5880897771a2c92b48ad8f6222b25dcc0750a0e12da5dbc64f0d052eae3298634975314bc5d3c5eb0a292e8600784dd056602ca5cec24b0016006c31e864f23a608040718229079e0d8c0234b9b8c9208025ccc49708b10f661ec85fb03952e2600081f1044d2e0e1448003000a089c31781fe96fb0bfc06e811896f717b43ca4b798d1e0f5c1e6833a96eb1a3c1e783c706752bc62f48af096e7130420a4b718546190c3574b5b8bea48f207ec00f054203f45a28b5b04052dbe15c828896c30014000828b051207fc1018b4d073e2d825adc39f16b52d9e2608c8308312d96347839305122d861e48b5b85fa102a5acc5d70ff12d463e2885b082d2d3e2e987f8969b080c1b581fe8fb31f3c3ec4b4b88da10525a2c2a1001e03f41b58202968317d40e54b3f81ea00e259bc5370da52c7e005824b163d2c862e7862a963f07fc1d38200962f093432781ff000208a258ac02908b52c4e03d84b69623038c125862f04512c2e02a815a9613163c3aa4b078bee1e5a582c7cd10c52c0e00d825104452c0632a923e94e729cc3334af98bd617c42a34af7851a0e841444af3a48e151a578c58d11812b8627b84a4916f237445b4adf86d215f43aa4add8b9213aa05ac2a714fa02d40bec3a302fa06b2568c3c7159f0d9456647db89ee12943ed80cc913b446444e43938d1e0e4a566c3030742102a565c5a50ee52b262a68416958b09343278684952b07740ed801b15292aae1fe8c7a952b002c54a43fd83ae076c1fe4aa983ae07641c58186952b092c02e45d58d521aac1d585d50f052a0e29683010da529ce84388ac94cb18cc31786af0d52298629986d294b300648de4a558b1628ee2f8862a9473000484487c520ca110401d820f0aba052c19981468e1f419484484410e1e083a51bc3ad03592676390918c931f163c3a9473f8aee150a372c5c5229245fc0cf837f05310d761ae86e50e7d263626a9258931716741ba815a92a7262c041808712a5262e51b808512592626186811c899708f433384cb041d25e600487f883330f741ed819911ff47cc0a848f78bea2cb2475c59d0ea9239e273910491c701b414483c9051523662e485cf0a89234605b80b1060a046a023c04723f9231e0238d18918b011c87148c1808e239a257c047095d1fde02387f69173011c8c448af808e4662315c0470c55102e023840a913f1b4c180888d853e0a22438c8d9087d218688481e8908f0b0c59f4845897a13b425b46e38dc62ada41ecb3d167e1d6459c45118a221b0241dc7af03d520de3d888d2905b47dc20b48218a0e12ea40eca55154605845cf46278c4e28e20b4ca1b14ea05a453847a9817e02f439c47a7833e1fec91588048f4b47d447547a3847a08323ccc01303fd1cd61bf827a8e4b117421f471580e22aaa388c6d90c591b8e5d8816114c11b1e03b818e8d13447c85c46758b621512331c5a506fe448a32dc5a50dae4372313c16314e5188e10981408c3b01b40594615801223da2ded0c3103513d686f81e8898b1304358449da0be1b642884471974e296a162c0290451027636c82c50139)))) (q (q (ReplayFast.packedGroup 6 0x348c35a86b322451d6613781d703b2062c1fd840507e62cc46858999108e1d6416f82c312ea2cf2423cd0b04de10141f982df108d26660eb81d903161d843b38b3107f625d4685826f080a0fcc16f82c316ed265e2c490cc932b1e1c38d49738d1601bc26e84b892e30a3c0ee81d9017231cc042808114950e561ca80ac90130fec0ee897303ae07640c581dd07f6076c498891d12e226643ad8997062e2024513899492e725cc4bac975062d267e2ac854492eb20242a2497392e61d843ac897492e725cc3b3899e986701d40ee81d70572039c01082c31a1530b631c87450cfd305631c87450d0106660cc819c956b13dc60a43bd877a1d843ad8ab8877b0ef45494587857207740eb84ed0b0d289e0958cd0911702e4639458781da0304652452591da1d0a0a9d24302a6161c292471d8c2e0fcc38e87948e3f185c1f9871f0f291496017852502aa064c082485182d6289a2b1c8511116158a52fca5f02c22ad25f3c1610b8a2ada5f1c1d703b2076c4e98161136906fe1ab8811037d2f460eb81d90ece1d6c3714ba3804a08a25ccc34f06312dee2e681ac946f173451b438387060c5a5b0c29103cd2cae7aa8b13823e3e72569ca07173128860e881d5039e249c02b8a20959f118c6b14aab86da2a7e2cb815a953b0b1c35f4a9982ee2a1e2e681ae94ab1a3c5894a4786de1be43aa4a3d860a0472505c4d50971281e22c852b08b528161d782fb056d27e625c8529097526063c183a512ff0ca418b497d801a10ba4bdc3f907e2060c1c641b188f206c24b5c003237d24b61c5839292330b64168840a921300445d148ff862e0d8c18c48cd89ae12d23ddc6110c261eea443c68d0c862d82402c3c704062b3c90a480389e2429c8578c748fff14a446c854714aa15123dec55122e51ee64c685eb09711c8e32684770c761a0a311c32d2429181e19981448c0307740eb840507e603b4074802105bd17fe2ae8142889b007c07443e188ba0f7e116868487bb07740eb913287b718940ee862903b60174032800d09190ed60ee81d70046141c07442098b5e32920dbc45d00bd06d62d78d1c834344b40f3419d8466295a0cdc5af18e5066668e84651889053e2328124826b075c0ed83b4825f36142328c50824f456c25140ad815a0672092c62503ba075c0ec861f03b6000c0008aab089a003c0048125125a246449e8127025604a44bd896b0ab61be437d86db12fe26041b08589073a17145f3853f031225f40b1819f1a2e3114682880318a6460411f8742824f07740eb8125127a076c48c81d9125a000400183f317ce049c29f897b0b7e160c0a0812f029e06640dd85e7026a260a0ccc1dd03ae24f40ec815f1259053e405880d22921ee40d083e102a104d63918b7a825f0f6c1ee88fe824f07740eb893d03b224b40c4897d02c63342092c44d0012003c5558001000610041fd840507e604946208c2d19c63354093802d07be04d430085b90b7e20b43de835b072a0bc4097815f03322332097c1d703b62a6c0978a98826b000c000844d001e0024092812707be310401683fb080210141f98cd51556053c0db81d719c6189430f85830b1220b43de8a99153a0e5409a855b0de6201c36d8a9f120e1dea0a7c003000211340078009024a049c1ef8c41005a2aac67183fb080210141f98cd5185a075c0e681d903b6066c2ff86070b06053c20b882d0f7a216c1ca82f1026a050c0a090650ffe20144038333121248ac1f58be302020f140da820919a2458c0c483550a7e2dec5e8419b80060004226800f0012049409383df188200b40cd43df988200b420081d703b210140ed8a3104c6188c0ec81d71442077407383df147906de2268009024a3104093802d0802003c202800103ae066c6198a6c83370fec200840507e6335420081d707f610141f981db02be066c0cc87ff1006050448487b9066606dc0a880bd06b607a440a906504120ff48b1412783ae07640ed89ad1392057c09343df817a3282093c1db03b226b409280010006075c668818907be16fc09343df83b6075c503812f8a7e050a093c44d001e10041fd861f03b6049c36d83310f0627e43748a0a824f152409281db03b226b40cd88052456200c44387ff121233440eb89c90006153c2ff86070a86049c0de83df0201049e0eb81d9031216bc0ed89c90c2e18a405d80bf140a15d42874125889a2aac52381db03ae27240ec89ad0012003c0008003025e2a1c0c389fd02c231146828001024a049c41683fd0466342a543c00103b6075c0ec89ad024a27e4504c311028104be5048a8703b607644d681d70286050429f8a07025e0c444fc4a8783b6075c4e481d9135a061c4fe81611a2d28260ed81d7139207644d681891412058c68b4a47889a0024555800103ae076c5238c55005a050c0a0833307fa15746b284490aea366a523c12300060004226800f00122a1c0168ad303ae07640ed81430aba2cac1888a47025a105c42d85752112110462c4b2b83ae07640c38ad7823e3112569c1d703b60502543ca87080207642028c53186628c2543c40103ba075c0ec840503b6311c0168141150e288451882630426039c61d8a3c950f076c0eb8c47028200b420081dd080a04a456b8ad3150e098c10980e7165630ee05e8caa95af076c0eb81410802076420283fd0622098c0c38ad714da) (q (ReplayFast.packedGroup 6 0xa245ee83148b1311b420b457f8a5e0462290c07b09711476323832f03f913f618a83eb86320e7c19843bd89f60b3465143bb870224621c8c6d913290de6329835504550d5e1a8831485e3172c3c141bd85f60b720b8c00f056607fa0b7cf1109e23c5a0b4c2fd079e084c16e41538bda1e5a081c61707e6192c3ca4101820604040b881010206059c08181530201055610281d703b210141f980bb059a0b9450e415383ae07640b68a1e820307640808a4d0206075c428410182061b8c0a981550202075c0ec83bb037a05ba0aac1dd03ae040c3718161128607643d0879d0bfa2adc34e869f154602e40418c2a82a7185c1f9879703ba075c08186e302c2250c17c85fd03b20bc40b4869f077a1472080c1d702061b8c0b08be303b20fec30f81010afe160c2c48ab1155e0de438e816f17a21bcc3c1410183ae040c371816117c60764080835706c20d6c545837915121c7c0b78bd107f6187c37a8782820307740eb81030dc605844a1839117c618940e681d90c5246441f5924302a62a6c290810109fa21545f385c3032e16fc40e8155155e1a74015841b0bfa125c32c869089fb040c371816103ae2a6c05d81d702061b8c0b0861703b218a41f984fd154e14542228ab10bc21e5c0b74101839a1b8c1c891910a421fac91581dd03ae040c0b089430c2e07641f981010102020c0b4881d0d4a14743cb83bc8a4307740eb81030dc605844a1839103b21484293881d0bfa1a74350851d02d2020437246e38206075c0af8a928d230be429387f48bfb075c0ec8a5d02c22aca1bcc10306f22eba28ec10303ae0764371437983ae076452f42f5954a224c378421783ae076c0008142833f0a44684410383ae07640c58103033e342a081c1d703b2062c0948d350c2e0fcc3ca81031a221a340ee862910fe329417a82b90676144c3c3821712890bd60eb81d90316040c688868d10fe075c0ec818b194a040c688821703ae07640c58129093a34d210bc4ed09ee2b94691419f83ae07640c581031a2207740cf8ca500e6085c276844c842f075c0ec818b020634443468073025234d414682b90939067e0eb81d9031602ec0cf8d23025234d416681bf89ee12720cfc1d703b2062c10283f302063444346840505ca0cea094c5770a8d040e09481d703b2062c30b83fb0c3e0fcc3cb880902061e0c0cf81bf05ea20f43b3821685eb185c0ee81d70c520b1c65280ed18661434175c5730a8d06fe0eb81d9031634d43c381bf042f20f43b08b76837f075c0ec818b0c2e077431482c70586329468580ed1866008409a850c833f075c0ec818b1a621b5c0cf8d350f0e2db42c382c7219632946198d22833f075c0ec818b1a62075c0ec818b037e067c5b641bf837e0b1c4c941bf83ae07640c5878d0f1e30bc0e681db042e20f45498a0317620bac1618779037e342c1a78b84842f075c0ec818b0eb62dac0cfc2c31732342a094c1d703b2062c1fd861f037a20240818783042e04a43c3819f1a6904a61bc837b03ae07640c58d3104de189420081db025234d43a882f50ec21ddc1de8a13183e162415c826f185e073420283f305c6127405d85e50a3a223a17ac1d703b2062c69a81db142e30a43998361080a0fcc16f81db142e30bc0e682050632084c586802d05ea213a263c40507e60b7a10bc1d703b2062c0de81031a621b5c15c9084837b185c1f98796833f09bc094c40507e62662081c759101204a408182b9033d040e0eb81d90316185c314810301762e441638b6d16ae1e1c28a86511a69040e13786db020607740eb81d903163294076837b098e2a045b682172456179c40781bc898f185c31482c318662efc685421783ae07640c581dd194a03b431986250c2e18a4202875b0f0e34d4329864b0ca2342c69586d31a3a14341618b6900ea282c5218b6b0ff612e468b848d01021a942318b1c833f076413788090db61d64094810306f20dec263819f0d2202ec10b85fd0bce17945318c1b0f4e020413b86b5a34e1b02348c40507e60b8a0cfc1d703b2062c0cf8ab8842f085c263c629080a0fcc369864f05bd085e0eb81d9031630bc0e6840507e6076c10b8a1318360be40df8b8f043e0b7a10bc1d703b2062c0cfc40507e61e1c16f86531a69040e20081d7080a076c5498a031766179c1e2819f175a0be429384c7037a203c91591f502061b24015802d0d6a196456c8b39042e09aa263c1d7152610141f980bb017a0b8c59c419f83b229342638b190d3e1a845d88b9f0b8a0e74041819e898f076452681d7031625c41cc80810d3a2ec42e2819f8ef6210c0cf41298eb218fc40481d703b2062c09488470c6a1a4c34a8971163104a63ac880904de0de40eb81d9031604a43ad863f0c5210141f98787111634d436987450e520d3c68582df05862dac3488634825318fc36d81d703b2062c61783fb080a076c5098a630c6a131c61085c5109a1dec094890716fe201c196819f00fe020415b8b24898f075c0ec818b03ba1a5c34c8bf30172131c639488b83ae07640c588470eb61e1c69a8635111625d413886b516461a6460c488b83ae07640c5868b1a46077425184a5097a1acc60c8a5d0d32020c445497584de10141f988810f6a09dc4ba899997320b7a4bac28f03ae07640c581dd16d6290c34b80811115211e0eb81d903162ecc5d686350d16) (ReplayFast.packedGroup 6 0x44c208ac11504be122c03250a383062f3a850c68f00f60e1c16a828ca13b00940a0508f961a15125cdc013173541be1a382229aaf290c6ab4b718d1a2dc2835c5c9094e16c282ec0030511415603d868f0511413e19288e6a08717242d84fed8c861aa273bc32d0c8e07f26e4c73f0aee0d441ab8dc797b6371655581449b870cf40128dc19b5a0c525c1c2cf170536f61a786530e5d36e643c8db79166417a6d9c7871f0d36b619f836d0281369e0c38da587a20c625c1c2471705368e01082229b4314ec3694d9d86520e041894d998ba606b25c4c5d7035d2e0e14e8b830c6618c45c44d95804a48926c8c38b00ee0a1a6c6c30d023136061c3879497070a741678b829af700041968315100b201418b4d778f8608cc631cc63007535ce2a180010c8a2bc26b7c3cf0602102a6b5c6950ff5359e0ad81409abb1aac3538d59875e17443c147ff8c661ffc25c4d578b1612ea6a9c5c70b1617a43154af195e210ca6a7c4c109452bc621a8af10a8935262f685469a8717ac3154b21886610c42c58b209a7b135c2184d37859a3fca699c2c3187d34c63268651206134be03c807b1ef51a463d08690872f006c1cb447d8c9a11f23f0c6d50fc1330e31c8cc28f731a2c3dc438580ee0e122b5c64d0ad52656326899487fb00941fe4d27819a16841bb81b3031d347e236823f167d2e260fe8b8903fd346630d848e9a03193c12a8a9290ff1a3443f4cf784ba002c1004c9b80e60a2a54bc507152d325664a908920ca10fc64d820c958b0c6c5624ce18586427266ac463046a1122668c7310d09333e3468ff699971a343458fd2998f1a3434590208f3b1e6c3ce876c99871d1437e4cbf8c96264265dc25d02e1282e88f8a0a8ed71e1c3b543858d1a0a941c2828a996f12f43574cb1a1de3b3a656d1ed0721329e2f98790993f1e1c2c24c9d865a03ba64dc22d246932662a68850992b1b0c35f4c91851e1aaa644c24d03fd321e346857c99070b1c13d412789820a440934b9d86362e743814c7d8be61e5a23ec47d0e9619fa583cb070e4d2e563988b9498ef228c54ac8dd07210e5e54a839698e31d143814c6d85720ddc19d4c678586428a62dc7450e4d2c7e2d284a2872f2c7c1cb824b01c608a410082fb079e30342054c53981a011a626c7050dfa0dbc4c74c4988ba115261dc28f050d30ce1908850985f0b340664b57874606a2271c4e316ad30b631f8637205d289e31f8a26985718fc31b904e8a07142c281862a985313dc8654a0b846a282a0d0c23505860682610c3cf05b92c1e39683d3160d307e32086371ebd306e1b48754884313cc21088da973319045cc4c198c8618fc31b8fec982b18fc31b901097fb18fc31b8f7297f318dc7da4bf38c6e18fc82a4be98c86190473b4be78c8619047be4be38c7e18dc7584bd18c6e18fc7dd41a1834210225d0cba115492efe0d483a3075a0a2a5dac05d11ca018a5d9c6371d112ec63df88ca975f455421f4bad84d607ea5d0d0a917852e7e16384fb1a6d2e763988666973318fc31b90429417079c505840897232e447b0863b1ee52e4631c86451ebd2e3e8a980c6970b08d413a46e7847e1b9a5bfc465087d2dde02f917d00b92dbe2328ac896db442413a4b6b8c1e186c2864b6985fe102a5b2c34f0e5902be05780b30bae06b25abc4e90c552cf62f59246967308d41198de489b701bc26d862b09fe12da592ceb9023e3b2a591c13d030d2c76318838706320f3c1464b19815e2ed405b4b1786de1d52249c6ad092602ca58ad1d70b112c460ec81dd015d298e2318a62961b162c2ad4adf8d861a1a56cc34f04492b1611681e895733b5c08f8ec4956f01b45934ab3878e102a26dc4d109b52ac61e38ab0955318bc5544ab187922c02557c3a303592aa62b282b10a852a9e1d287829477169486e44bb897627e451d4aa38c1e18442ad4a9b8c3618842ad4a93803608a2545c01b15752a262a18a890a8d046e17f811a9513171c2ad4a818aee1cb215acaf90a1d0ab615a82ad0815298e2328de494bf0d3418a4a5d869e0c5252cc2c3081129361bf906294970ddc18b4a4788ca105a2b5c02708fa15ac22c4a438b8e173c25c497192e22142513c6371e39285e2b48542942708cc85d820d14170a3c5b747ff8ffe12ea501cadf133b16542a149998b8e18aa4cbcc270666447c1074995803a120422c499387160c5a4c4c02708b11b9e0f486e70ccd25d6845841692e3229440c490788c6283a26dc4db0c5523ae11a8f1091cf0d0418a48cd858641aa462c1d3132d1a460ea869081ef000407b488f80d623122dfc6430b7d20163238804911701ec5b240b580da02d207ec3c901f91bb636a86ec910f1a3c92248518daa2fe2427c36517d11ee626a87b8909b002452c48478c9630b2421c64b182909a63458a0a84cf09a41ff82668f7b121c3de483d8546221a40ec06f119920260378ba0900f006c58847fb8c7a2c5a3f5c63d15891b1e1c586c68a431a3c2904379804a0de20b8c64302e11e9e1e681528eb316545234135804e04d21dac07507691c7e32a8b148e3b19345fe40ef8c8603ba0fcc65503f11c3e54a8b9c8de701dc55446f186ea23aa372c58f13391b8e29d89888bfb1904473433b8d1e0cea2f0c6492481094e0128252814f174c05345c38e1e199a2dfc68d054607f410180030016))) (q (ReplayFast.packedGroup 6 0x27642e6876113a5028e0e781d3139a075448681cd01462a1c0d7840b139612d44e985d30bb20da424d8701145636fa1c2c09500b2074c0ea81cf00d20e1432e890d01a2270c1388b57138d20fe546827114f11e9664282911a891a7e548827114fd198653d8271151d197604a80690356174c8824385812a01a40ea81cf070a24dc2c0c3ad03510e1685c8095021a074c0e789c106ce22bc04a8069035202be1d48316812f19240ff4095870a02540248097011e432204bc1a903560fe430d8118812b025402c826f03aa073c49b809703520fb41fc83a3127609c41718938812f07540e78581127e025c2eb8009012a24dc02c826f015e2abc1f683f9127609c449c8bd505b916060ea81cf070a160449d813b155e174c8764581812a0e1402c81cf03aa09bc49b827112720f3c1b3858107f218761a682dc8b0312f40e68d6f0a4a06b204ac3ad0352002404a90fe870b074c0ea81cf121a16041d680a1070a186c0d7458183aa073c0e9890d00b209bc4e08581138e09c44e183cf0c0b0bfc1714581839e074c4e081d5121a016413783c707460c444e281a90136023c088800717aa010c16e89bf03f6270c1f2c1e119520b0469c43858142299a053c2711385028e0518b8880b326ec69480a700ee01b4039838507ca073c0e981d5121a3634002800300b2493430d8535035e0eb41d886ac80b3073c0e981d5121a363402c88e517f60fe40d785d70a4b176435643e5870a26ec053807300da01dc1e881cb0c1e06aa1c2c9bb014e01cc03680771a52074c0e881d5039e268448583d107b2072c6c689bd0bf226dc1aec6b313610d0e86c8316853305dc2e68297930e001a120c05d06ca0c0a053cd2904820f444dd829714fa1a34146828b054a0bec0e6840b06ca0da414c83431532006409e805d014e15021a1c0d914ce186c3fc429985f6074c0e881d512160364472801905310a5e4dd868d048234a40e981d103aa0a5c153835d0686242a1aec175177d0d0e12083d113760a5c14f81cd054a102c1b2836915660a8c69481d303a226a44dc89a3068604f42c0801701b6001c0e881d3136226cc305860907ce00ac02689ad08aa198421c8ce708de352c190884b0a490d0e12083d113760a5c14f81cd054a102c1b28d2906d20a9c87f8001009a070414cc1d103a626e44d189ad0cc204f46c6857f13661a1c4d884551b5d0a5e4dd868d04820f4469483e907ce0f940e981d1039a00ac144829906ba03641a189a50b020e14559840b13520da41b289b91346078414b883f1056091433089ad009a0114003458187a2072c00c8613232a001a1a1c0d907a222bc1a182e486bb34a44dd860507d20f9c1f281d303a207340ea802b121624440ba83a3115e2acc1b48365122a248448781e1052e20fc420882b120a091444c865d1246247c2ec869d12f218740d7429983a607440ea82ff05a2242c0ba81cb0c1e2aba120cd291376074c0ea81cf121a0d7434691250482074c69481d1039e26841d181cd115e2acc1b48365138a275c4df82991382160432c86610cba272459b89d48b03074c0e789d7138a182430283e70d3e276451588990b021d0a34fc1d303a2073c4d0860b0c120fa41f385d90d3e2754364878311861b6c8f5429983a607440e789a107460754486860507d20f9c1f2802b03c20a5c41f88411056241412288990cc227644e485d9009a01148ce81ae8483074c69481d1039e26841d181d5121a26ec1f483e707ca0734199802b00fe041c08880a1041622bc55989c105720d944e280ef053226fc41f81e1105632a41208211229a03121aec7a503aa34a40e781d3121a07344dd81d1134244b43468a7d051643ac1b48363039e074c4e289d703a22684304860513b6276444c890323020d74383879293b70eb42ec87f88f4b075469481cf03a624340e689bb03a2268489689c70c1618241f483e713b61a3414590eb075a0da41b289d7137e44c42ec869f0f06275436d865d0d921e943a15131839e074c3ad89d8a25b0f3c1e3868d051934a669489baa24b0c14890c2ff051143ae146828b05fe0eb42054d29826604ec0e881cf21d600648909227225a01548928a25144228648f3800700ee01b46c68a290cbe34a48984d8d8a763632694c9951a5144c60e781d11a3610e41738a229a5333cc08f8d289a37339c08f8d1a9b5f10e46d7512d83a207540e78927224b001c2e9807700da06aa890d0bd0ba625e41c28986a20b04ec0d590ed8b9a1502875c13b0a850a8603682a1050d437614e825703fd2016196880486070eb4205830321b9438e18281fea1bb0c1402e50db8946484c04550d78caa0e5a85cc3ad012a06a2515c1d3039e45bc4e24a1f827a062a4ddccdb21720c4408f8d0f109a26ec2a390d70a8926ee1a483510622074c0e885ad0b521e5486c8a1f027a04cc2a189ab137a2ef43ad89ba943f0c440e981d1039e26845168a1f02761d6c2a18bbd145543661d487f8a1af04f40c590cf87522d3a85cccdb2172047c68750c98082001a85cc3170706213485c90c9217a1fe460285d30a8943362ab8544a193070409e90a30a8d42f60e981d103aa073c4d08049124d42e600c81d303a2073c87f919d02fe06144d0813b0a8d04de09b800695670d8c5594ba386aa2e8a568c64d0c69080618a831704022b4410150a58466) (q (ReplayFast.packedGroup 6 0xb0c50e40a183a2073c50c860b0c120fa41f38243105e212c237843724320b9a047c08f03a2073c02180450266025609d8a24811f15740478045008607440e780911442288c21c884d1a3502460998044811f0114021801d08aa11740998a20809b190c0ff404580b2010c02281d103a6073c4d0813d136601341e881d512160064003808f134a0c1404881190afe23943098535136211544d681cb135e10e403c81811b52126c4da408f8032074c0e88043039e268402c8045027a26cc026800703aa242c0478539012a363408c89b705fe269c13889ab165a17ec2fc835d137902560e881d303aa010c48581cf1342016402283d104de044442683d9039626f42fc89b10d7218744d3408f8032074c0e88043039e268402c8045027a26cc026800703aa242c13789ad00c60c240b489a704e226ac59686130bde17e408c89b513621154049806f087226bc24d8da8809b07440e981d5121609bc305860907d20f9c0158009009601346c689a3135a26dc32f808f134a1a7c17b8291119631a43df8243040a0b0417089a6811f36344db865f060a15fc4d882f708722324425846e808b07440e9804303aa242c0e789a1002e036c06789b1027a070400389b3009a26b422a84391a35010e047804307a2073402283630752102c04a810d014205cc87f804307a201141d481cd06c6102c04a830d060a023c4bc8b590a4902860e5860f035d025604a80a100860ea40e981d500b20c441e881cd06c6102c05182fd00320172051c1a7034502560508043011e0ea454c81d303aa24744bc83110bb205ea022c0a1008601640e981d5014600640ba83a3076201140ba83b107460fe405180190142023c02183d100b209bc0e981d5012a05a40d181190096184c00381730395025602180a1011e074c0ea8bb500060a643308302808b04f40e080450346037c14c8384808b006405180a1011e010c02c80d901b6033c003800d0016012c4c3804d0ba6175c22a8045053212d404a404583a601140f089ec82eb010c12080190146028404783d1039a2a640ba81a9081605cc003897916b2176414b838583a60754181c17b1239090600c80a1011e010c1ff83f706ca2a64120813d176a16044bc4241838206a20bac175035107860e987a504e227c44f7840f13e9068e489891104e2245a051c0a1011e010c1e8805904de07341d680a30346069e00c83028347073402c826f00860f4404780a1075a028c54c81d303aa102c182891d12f206a42ec817502f7248c3b08916814f18bc31986a681470ffc15b800b109d02860998042811f010c099801900124244050808f164d028600c800900860f4402c826f03a607340ea824100ba24441b28169122609c448b8175115e072c18585f9123e1adc48d409583a627ac4f389e913ca278c24d84391b5101160e9827113fa277c4fb8a0113fe0784481404380b209bc0e981cd03aa073c04a80a3121a011400481a30142041c08889c1014e006c61089c304e2271c5598043039e074c4e289c1137e07ec1f240a7870a01160e981cf01460114005884f03aa243405389c1060a07341d6865d138602548e38d8d0afe275435b89cc814f011400581d5039e074c051890d012a016413781a7008646744e3817b014d069e14780450016016442781d5039e074c051890d012a07340fd83a90cba270c1388701138d011604a804507520e0a0bdc04302f605a2022c059012a028c0e781d304de20fc29d89c1034e075448681cd113222bc559919d06ca271402289bf03c221044e4489980b2025405181cf03a609bc41f853b1382069c0ea890d039a271c13889c30cba0d8c1b289c5137e078442089c9008a23940bdc17b238121060e781d3137e0754486802b08ba1a7c03189d5002e363229dc3ad056d069e0e781d303aa243402589bf009a272400680010006073401587a51082069c1d183a9138e063c4e2827103c2270c34f8b7d13aa273429d8899139e354c4e88455120710e46a5489983aa073c0e9890d081e272c2d781789083074c0e781d5121a01344e4897916b2210241fc1d5039e074c051890d00b20fe418282ff1382270c13889c7107e003402689790f4a2d644e488418ba6272c20789ce907f0254380c01923391a7e1f483e70cbe0bdc5d882448cbb0f3c5b441798a6a13aa051c0a3174a19740248041014602540bc85d30ff20fe41d6800700e2198608c8d8d0a6a1ab20bcc1790cba012402080a3012a073c33087f9075a0e8c53b8a7102f61d8453a4661827643b230ac305056d0a5e18686ac82f3028c09d81790752185486c4179812a0e0c32e805500920a3c0fd80570082028c04a8059039e1fe45ac861b0ba625f43d2829702f201c4927883f0cc2103c34f465d81460d9c0ea81cf0cba24e438083a3015d05ee0bd80068e030f3c0e687f916b235bc20585d905f61ab232ec0a3027601640ea81cf0cba0eb41d1893704e224ea32ec7f90c2b30142c0c5d30a810e1655d80948147213404ac095002e0e145fb8095002e0e14051858103aa073c0d483ad052e24da2c0c0a303a607540e7890d138202842c040a3812a0a3c05183a9035a06a42eb861481470e1404a801717ee06ac2e9910501450a5e024800681470e1404a801700b2074c0ea81cf121a04345ab89c704e2270c1e78b7d01460a5c0e781d30762) (ReplayFast.packedGroup 6 0x17422e82650902366c10a8713197213b41ee402d837a0d8403d86290c2e07740eb81db005a040c0808ae504fa00640a182ed0d46145422788b0820700b414784bd02060d74081802d037a0d8425385a107fa0a8c14784bd00021a8c352816513220fcc1fd84050802458c03d83dd19420b9419d82cd06ee1d7467a864b14b633f20b2c07b07ba1a3c31a81dd03b60594326818100ca08b433781e7102a206c84487b1083215242a685430dfa15746648db5033313ec221418188ba19b420a885b10c6419488481eb23560c6c18a86ff066635d48778cc882cb1034312840103ba10140ed826500ca0f6c22e865108961d4c2a18a890a921bfc18d87aa820706f41518cd3023e087a016c1bd06c20a8c25e81f7094e060435183c307fa0664202840d0c4a10040eb81d90c52098c0b288b1005a125c6aa846d075629b40af8a30805b103431281dd0c52076c32581030c9a356c2478d4d0f0e11945778983005a28320b2c199051e103c45885a1087206740b24439833a35c2207c46d0756295a0b2c1d703b232fc0818d7914b61e1c0b2816b1459067614781dd03ae067411990bb08ca11b4110881b06661f5418c811f04fa03b4207864d19d1103e64b808d19890f0e0de82a306c207dc25381810d4612f41e1819887cf07740eb844c8333066410fc6f31a0906661f386f318e60a3c0ee81d7116206640768ca5011a1f443e987c5102e347c85d8d2b0c9e342a0ccc28f04fa0c6410f81351a1631140cc8d0487cf1bcc62243e5823e33a21e1c11f18810d860de840d0c52187c42441f7837a0a9c0de810105060a8c35181f7003e0d821d5c23f047a34ea1b0c1f715ca18d430b862908a214520fbc40d002a489a0dec40d03ae07641fd86290c3e0fcc0c084eb037a129c25483c2837b06f41fd840503021a6c30f8629081a13ac15b840f07f60fcc454838d03ed086e36b8138837b00941d581810c3e18a420684eb07f610e400281d703b20fcc10d8361037a129c1e1c101076b06241c641bd881a18943148497003e0fcc0de839d195e331411e8c3c873b07740eb83e486c30eac21c839c843710140c086a308020eac21c826b0c3e18a420684eb0d361a94350821b0c4a1d5424b83f307861004202826b081a1894314849707e60ed41f382df06c10f0e0de8361073b009c1f3436183ba075c0ec81db15d227845368a3115da2bac4a58ac30f420be41b085c5073a149c1e188c50d22177c2f28ae7094e2b8a1d5c1810c5210341fd84050d361a8c35286a10872086c15b828f0c4a11bc0f6920f081a11bc126822d24ae001431484bd0c2e07740eb840507e6193416f8317062a0ddc19982ed0a2a0eac107882710461ec4841841504f204ba1d5cd6918960eac657446f8c4a100431492570c9a192c24790e0843710141fd82b7043611bc0f692570cde1bfa237c0010c45086e000840507f60adc3118401080a09ac10d92568873060430f8629081a13ac20283fb056e0064005840f87f60fcc0038b93095a0e340804181856606021f4c11f1a210eb608086250c2e075c1fd862907e60eb21f3cc1d18c211946d843ab89f611941d543e5a31e0eac4ad80c312790eae0ee81d71665060604c80ab075612f426e86a30d4206021d5c40d0c52187c24c84eb015602648ff83aa87b309e42d0837702010eb6447838c8757187c314840d093213ac04c80ab054e0acc25e84990c2e07740eb8629080a0fcc16f83ab01ce03b4011850c87570a3c200840507b20eac13183ac87b3350455a8caa875b185c31484990a2610141f982df08020fec1d68c5122c232d427b82cd04662b1a1d6cab5187a32bc1618ceb21750eae147835c870b2ad465782c309e21ce20c0c28f1aa20d746a8818122be317420686250c52123c6d5846514ae08b411f8bb71b750d760ee81db00322dda0c0cc5d1aa2100420282631ada067422e846d08ca36ec0c08daa8607162441b885085ef18f467b429984ba1a1207fc01701fd0a5e906909c84e30c9418a42458c361252120c63b0d09086610c831483c3118c5c541af898242b20d4c3cb1b49069e1c480711b4d068e31e825921c50606326868282f70d3c5f58a5c82ef194c56c417580ea03c20b9c17314ba1d641968b090a8505ce3a9898f133905a611482fd0455044e82d8dbd0b1e2c5a087c59102910436184811c81b33bcc2788ef0814718f48e640a18b9a05dc0e583ed035902562c585d10c5502461e783c90631023e1e8814680b30eac3c14045803e051a021c0190281010602281330082005c02181d103aa073c49390bd00b20344003405983a2010c0e7804503aa249c02a8a190082043c0868a21217a005c02c860b0c120fa41f3802b143a025451480a30142023c04840a188de21d43df80a081471964369409583a2073c50e81d5012a249a050c2c30485025635b8091a452288a020c0450086016430583e903a207540e7802b008202444938a2100aa363450c8a290cbe0254511857f16fa0c1450e8a1b014220ac46186c881430fa41f38243048a0b041488c68812b07540e781d1124e09bc3598a2d07a61adc3028a1c811f10e404a4041808a04cc022804303a207540e789271442015408981111432010432c865f0da628a2020c1d10086073c02281d5124e015408880411442023c004805904de00ac05082051842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14000801916223174649846f01ea244c495812b12c106766608dab03ba075c0ed82170286001400c8b1118ba324c07a84fb12bd021e09a802d07fa168420081dd03ae0fec314840507e6076c0438d8522c2067415a82dd196a13cc1d5849f08a221e42ae908920ca05140a1843f066600641078c51006200cc48d43ab83ba076425e8085017232020cec3f308020fec1fe840522c204d46c281d703b6007c0a181410aba0ccc0aa8071029d021e04383fd03ba075c20283f3033a0e7616f82ec833b04d40ce808700e202620cec1d703b6021c00f81430aba0ff42d081dd098e41e40764155803e07740eb82ed06c203a2097c19d19ad021e09a81d7005a0ff42d081dd03b218a420283f303b60ad416e8087025e05546b48d0b09e610842ae82170286001400c8b11189631ec07a892f02be25020aac1350b4207740ec82c102aa085425184bd010a02e4646421590f2220483281858f6a45920aac5a109e6129410f8878825f0854043c02d080a0fcc1fe82dd010e075c6e48ccd0db2305c844812f06660ff4657906520c104be09a8cbd03ae076c0a281410086157429f8001187a11045c6845d106232e2043c61707e6075c6e487950c5204d415a83fd0b42189420081dd03b2187c0ed812f030e0ddc0aa8217028a461487f8333030a0a042799123058225146bc8c4b18f61c2c043889109d643cc3a842819ad206f61d59136830b07742108d69191a316416080f512c5055609a81d703b218a40ed855d084235a489b82c1106a20e4832821121860ccc2518141008612f4042800111a23232097c1d70c5204d415a83fd0b42187c0ed8003000a01ac0c28143062e157429f831b02aa13ac09781b7073a0f74043842118b104be2d0862503ba18a40ed845d091e123402e825d045a04bc252887910ee422486f843d03d235320aac40107f620c40aa8965050210d20aac5a1097a128c43c908908ba055421e8c8c82ab11740ee81db087a05540de812f19d20204091891a8937190435741b783ba076c0db449783ba07644a98a5112ee020458d443d887a427c66044818c7a3222237c42119dd10f6097843c88a313cc46d90af093d113e26a87e2885310a42a2444d8c9e336221cc0c9229a08320aacd690c2e07740ec8629080a0fcc65e851505ca0b340aa892b017e2902212c47722e50f7e31d83de881f08b41f4c45d0891079e2ac873e810f07740eb808501ea2612042c1dd03ae079c04283e9010e24dc061895087d307740eb81d91256030c493408583ae076404280bf0106286a0f3c3e70106079a1f3c1dd03b2255c043892e87bb10041fd840507e630e46468465232d0f6e36c8c9e87b301c40c4402d87fa00b21e1c2c709390e1627b8424844b0934327822483db08b40f68a48833b047c68541258e66132a04ccce9023e3472016c19d026a00b4147861703ba075c314840507e6143416f80ed024a0acc1c28099000a075c0ed814102860ccc2ae83bc875b302c1d5d06720d904960ee81d70c2e18a4286840507e60b7c0768cbd196a330465781250586087c5a440998c2e18a42868d6d013235821c2c6170c5214346c280991b550d8615c875e843f075c0ed908920ca110c108855d0c0d085665281f7823e32820f3c1d703b2290405e8a22836f006402f419d826a00b430b840103ba07641fd8629080a0fcc0ed850d05be180415981e71b1645846c28cb5190204941668a4112be03d40418c51033a085400581b683cf00b415986170c5204d42868601080a0fcc16f828f03ce02660de840507e60b7c0ee81d9024a02646578c6b05862904041895e813310141f982df03ba07640ed809904ee29044f9895f106a020c844906518f63234106872518bd079e30b86290a1a07640ed8dab1ada330427d82cd148227cc0918cee837b0e1455a8cbc833b10141f982df0c2e18a4286840103ba0fec0ed8d8b22c2361465a8125059a085400c89f312be00bc628418199de047c69141658c2e0fec30f83f3071a16c4080414f87d23372055c5a115c1026620083fb080a0fcc0a7402d83ba07641fd8405056e00b405580110131053e16382cd22c104be27d81251b5502ae016840507f60adc0ee81d901560266058806b0131049627884f7197902ae055840507f60adc03f828f0c4a18a40018001001205940928135091e053c6d54125880a0fec15b8009000606042d0828f015600040b2807f026a000400186250c2e07740eb8629091e143409280e908ca04bc65e82c709ee1cec13b4181880a0fec1d682b682cb311c62e8c5102ca06040f5881b102e430c84183d909490606628831b062e0ddc13c8839218612942d083ac82cb07740eb84ed09ee03a461e4103949609e2055c02d080a0fec15b828f015601ac68b811f19c502ae0ee81d90162000467181d703b202ac0c4811f1a2d02ae6718d9f1afe07740eb81d90b42047c68b818706ee09e441c90c3094a13b409a80e91b3613cc65c40998c2e187c2d883ac805b10141fd82b7051e12f4016869b0d4602ac04c84e71a8e367c6bf810318aa0ff46b28233030242dc0b241819b3e06041bb8101062e168418d84a30b7a078a0c0cd9b1afe367c8ae84ed09e60f9c65c41038c4a077431481db0206006c8f4805f00ba095424641039b3e35fc081801702cb2ad465c41038802077420281db00be) (q (ReplayFast.packedGroup 6 0x75c0ec81db015a0234018823b006608dc485890d02c2245c6e48d81124a179c1e280c11a9a2bf40c940c18f36020c0e6846908ce03040eb8dc90f0e33f2060c197032a2152046c0c1080a0ff4200802b011a098c01681dd03b22bf41f28099023e31bc07a8ca081830f94062840507fa1004015808d04c6020c2328127005a07740ec8afd010611740608827023e1f546378ce3011612f42f0412783ba075c0ec80c5124e05b449840c5880a0ff4200802b011a098c01681dd03b22bf40eb8193018a057c0b38942818b026406088270e1a047c0af8ca1059a0312060c02d0de6185c0eb861f03b607b4107820d06660ae40a0800505121a3c2d8408d811a020a056c083046610141fe84010056077c131808d83ae07640ed808d005e268c0af89be811b07740eb81d9011902660eb81db01810236494815f1269021e8dc820e810704d4041802d0de60262041c08303ae076c0438333008602b2041c083011a0ff40eb81db010e0ccc0a081450aba1104437911f10d21f7443287cf0f860004016840107f610141f9811f22c604ac0938cd301ea00e4116823d040e33d4062863d02be07fc1478088825708cc15d412783ba07646378afd19a5023604181d703b6021c1998141003e07da043c3fd010e023466b40878106075c0ed80870aba050c00f81f7018621bc080c4fb087d030e88f90ee810f021c04183bd03ed030600f85ff010d02b6620808d823e020e1fe802d0de6075c0ed8d0b0106311400c804302860ccc2ae808c810700b437981d703b6020c2ae81450286150c1998005003e152465280ad104e421c3d8843f09da13cc6918a55097a104c0da40ad87fa00b437990ef1a15020e0eb81db015a0ccc0418005028102b601686f307fa342c046c087077a3292041c02d0de60ff46858087194a110443487dd10ca437c3e181d703b60ccc18a8141063600040418c7301ea00e410384fb0191021e01681d703b6007c0398c5702a9021611981e8810700b437981dd03b22bf45888d05051e0212040d11b042100b60a780870c4a185c0eb8629005a223c0b2402d87fa00b463d8c6f010204d46464081805a053c6498c81010e04041bb820918d6020461b402d810e053c01681650103075c0ec83d8805b053c095802d010e04041bb840103ae076420283f303b607ec0408c3d195632d41fe829105ba098c6578279046620cc5608a6b145e277455e90df0bbe05b42dc82bf02460e540f1408183f604ac0a7802d010e10040ee81d7039a07641fd840507e6076c1fe82dd04c60204618916118a2350411980f5129e24a448789351292251c2dc839902c6177c17482c9015a06ec0a6881081031014095840103f60ff413183f305ba049c040814f005a021c080837703ba076c0418d3b188e082416080f51a9a25244898033030211dc4ad408383ba075c0ec829104f220e441987d521be023462582c112a229bc51a80830f510236148861703ba075c31481db01ea03040468b87126e24444a380c3058212f41f38d710066143c23b849683f70204095840103ba10140ed8019001a06dc02e848907fa0992093c0810256053c01681dd080a0fcc6c58cc11aa20ff414882dd1ada0b04060875d18ba36ec0068489036d020603f812b029e00b4043810106ee0774314861f080a0fcc27583fd05ba049c0fd808109da0ad410f8d8b1ada31741408d50843f130410f42b583ba35fc6b28c551a8e0a0616080c0843f1014200826303ba087c69d8c471a820b0407a895c843f10040ee83fb080a0fcc10f916118a208cc07a894c843f0a448ae41fb880a1004131861f0c5201fc275802d187a32ac6578cb5198232e4148823309822afa093c40507e60ff416e861f0c52053c03f84eb025600b4043810106ee07740eb81d903f632ac65a8cc119720a4409384c106ba2554587862722ba000c0c4858683f7053c20283f307fa0b7430f862900fe13ac01686170a260202095c3fd029e00b4043810103ae076c0fd8043001604aa0fdc1d703b2021c0fd8189043d07ee0a7802d010e040420081d7080a076c001800502820c4410181fb0c7a09aa10fc14f02c9064e67481931919082627982c1226e087c41a414f810e04041fd83f3029e01e41c6419d90d6237419c419b95ae31020c0c233047a35520a7c08702020fcc1fd81d703b20ed2043c1dd03ae10141f983fd010e053c03a839c829f021c0cd819d029e0ff404381350b5e0fcc1fd838d06320ccc1de8180836b263468b419d87fa021c2d7812e829f0ff404381d71b9216bc0ed855d042e050c0028019029e04ba0c0cd85036a32f41bf8280829f16bc1f983fb071a0c5c2a18bbd0c2e1e5420282dd029e16bc1f983fb071a0c641998181033707dc10441818b5e0b0483688232106060489b819b03ba0dfc62280f512ce1d6c4b4419b8e6a066a0c0c1d90c52137446840c181ea0a444a840bd852220ea042c23303c502060ee81d703b202144c280bd161e020451f40bd817a0304550412b8c860eda043c3fd03ae076c09a80871b5635b4095801f028605042ae833302aa01c40c0412b83ae0ff409a80871b5635b46c5802d0c5210141f981db056a0b7466082c1033a15740958141066613ec651412b805a04d40438629056a10141f983fd05ba35b46c58cc10582067429f855d1b5616840ee81d903b6) (ReplayFast.packedGroup 6 0x227406347398752436442681ac8e4b022c63f471d803e44aa04bc14713161cb201fc1d303aa117423b803f1b1e08b411e823f1abe025c69f403d83a6075411e8afb236e00f201acd871b1e074c0ea81f91abe08f457d88270f9600d2389cb51006d037629780dc8e1b0c5418b8377037b0ccc0de470b8bd216c2026c4dd009917ee05c86af23360ec213cc1d704f20f5e12c81fe867b0f5c19e86530f2a17cc2fd8518867b0cf41eb82710f2e31f43c98611069e2d943fd91cb0ea91c065ff84428def047c7a7433d87ae0994138c33d04e115fe192804684ab09542bf46f380ea2082378c0010dc719442b9845b8a8e150c22d8a070bd6171c15881d88bef194422d872f0bee1a961e687968d4715cc544459b8b36165c3108619106213aa34fc68d1119173e2f5852903b116662cc875087cb18ec006899521621f0438e858b0b9e17c41f281d88ba31d1463885d10dfd1a6e31e91688d23192c62d457f8c9e2f5c00d8489001a1f94030853517aa0344049857e8cf70b4c111467389ce1f92337c4f3087d0d8e18b8363063119862a285430b4e159c0ec45f58b5e135c26684d300f215440ec865f0bea2fc232fc18f03120e8c5ac411b982213ec43840dd81ba046a32ec52f03b1014e36a873300a518ae27b84c109410d8e1b1833b07262dd4023420380ee1a34151802f05160a241018b4d05fa0b12314c23f10c1189e2b881d8821b0bb408680f08c4b189423191d48c4b30047d7448d80c6017429c848c8c47182c316461f89e607d230ec62f1501185e3d981e88c17421c3d886098882181e2ae9207082d18162ae85c48c0313c456a45ffa10e1ec421f8845082917961639084868b16bc1a285468bbf44ec86541b58aee06d439f41cd8aea07322ecc07d0ddd070e0e185468baf15dc2ba8f6a8b8b118c2138bc28b7b18b423590e4868b18c42d78079068907360e685468b73150c2d381e28b3b151c1a2c3450a8916462008bcf1b91161e18b88ff008d041691581048b030fb41fc82e28aff0bfc08c456b8bd6144a212c6a7140a1aaa1b9c63b084a43ec391800106e633e46c3453b8b1a07621d5c3ab23951496185867b166d143e33b8b5282a31ff40a8450b891e142c3dd41798aea1502052c6210c32027c0bc80a50dc600543458fec8a0725ac8e344e38b9e14c40ec43758b3a0dd43a8429ba2fe0a6a26dc56f0a8d132e2db877a872b08ac0b48c0d06320b161cf83c903ad089e3278025069a18e410b8634812f004c0148655044e0b145cd8097079e0e520edc98d0c8209a40ed844e898f15440ec44bb8c6218cc68644af89e20b0c89142dd8ab20b72086c52f021912b61fc83ed05ca0a1a21cc4fb059a10e2254c1c10281127e798823d1e75125e11a8dee8397164c889408f811e072a237c3f1056d11a60e0818688cf0d7c11a874288a317ac3dd44478caa1c7c50385eb03b110f62f585c70aa20abc0ec81db215505360a181490b2e0532205c01f0382050a202c3111b8d10066e4857717be060c2a34155803e05520f0c5490aba07821fec64d004e2cec83a85750ad617ac1ec8a070b5207621fdc4f71b7212921f9c6d90f0e0dfc161858487cf0dfc2c24251849e09440eb43b18bb20ec40d643e58a520f76241843086cf17c4218852906cd0f662a18b3d0a8d0eee2ac839883ef18ec21884e103ed0ede2d0854087330e642a143b5a23a0832100c23d115900b60168200875700b4402439d805a35ea1ccc02d15e10e560168c5286cf00b45904095805a02521aec02d1add0d160168d5685d300b425d42dd805a35ca164c02d0ffd0afe0168d52856b00b427142af805a140a156c02d09b50aa601682ac850300b41dd4279805a0aa2132c02d055d08de016883c843f00b448c4217805a2f02104c02d111507ee0168acc81fb00b407e4047805a011a0fbc02d118d07b601688c083c700b425741dd805a1fda0edc02d11710766016862a83af00b420541cd804e070e016862f08b617ac5038543155226620dbc6f70b2a1bc43aa8345028d06d6317802506aa08a4396867306e61bdc2ca8754832f13340cb819b800612da0cbc473099a12dc2188005235d065601684d50c82180c216800308ee11d423987b904d218ac2e586a70d5e0c1c59b40a5814a28f20c9c013012e2e6c31e85e108661a8434186870c96165437c836f0ea10606155830b012d05963618c9082c701d43dc416180e2070c918415f8232299c890415583822d8c0a7c143029b0d9c0ad412f805a003423c857508aa1164317812f086641d446c85290aa2350a09ac5710b5a151a097c62f088e10c2095c6490f31049e32084d5131a000c21840c5801a03fa060c6f9062902b62788c748147135434586a68133002c051408d85221ebc5b04083a206302a026c68b0d5d00c61bb883a805f0a8c026402d83ae3724017808308ba00c410b81b7188200bc01686f3010611740db8ad6806300bc01686f3006200640cd4033859a1272018c55d005a1bcc0188d35023e33f2018c1d703b605041998cad03ae076c0a08333006200bc041845d005a077410790ef042208b415c8065187a01cc073403187fa00b4379812e805f0ff401686f3025e00c404183fd005a1bcc30b81dd0c5210141f981db026a347404c8ca50a2a0b9427d82cd13e600bc4af4031826a020c016861703ba))) (q (ReplayFast.packedGroup 6 0x184c28547ff8ffe0c522c1c6d512dd04b62c1812c82c3184c0b04113869e044a292c5251201074631f81d0888f00a4223483f8712369a0b9c27102e5108e00c84228ba318e42e8467b804219ea101c643040520f600590d6907708dc91341958d160652051c641014506060098180906f004469e48338bd641aa418c00b21b9173e1c0897e872f002c1cb45c98b92173a271c59309c520ae2e58aa690431b6463b45f38e5a17cc394481989ce0acc29280ee9023309c402c7b51821149609580130c0617845de85250d591ffe00c801f0a862f3c6e247fd804a0d340a347f98b1e07623fbc2e105fe238c17247f387aa0f3c0a047f19caa047c73347ef8a5a1aaa2c6c58d0a7207623f6c2c31e9d1fa61618ef8861b0c346d047d987f20b7a23ec233052211f2364c2a90bf5146e87b88b4893f146c36444978792011a0a8c49702a2127a369c6190c4213aa183c3070da51f562e485e903b10f0e27d83c28fa713ec84647d1a1ca1c423e7c0cb0f9316b40ec47c786a22f7c2bb87a70f810e5652e834f0ca60e523e0c3150a8e150c38f872f0c961d622c3c0770716219c2c3828a8bef009c1a885f717bd1efe193832b03ad1eee00490b68ed71b643b545058a0a13fc0ec85950cc11ece64182c71b6e20d207ec64314fa03f410547af864e239a362c46b0d8a1c423d5c8632212216c83287a9841e19fe20e81e884270bf41e7821305bd064e12e8489032511f606a906721f10dce32684770c7619fc23e87470b2a0dca380c70120bd1e963b186c08a9f1d9c36043bb80060d6e32283ba82a308cc11f8f48825b04b41ad854f02a2222224bcdf9092e37b2047c08f02850f461e881d68f433f0c7e484631f891e6e11982351c511e66012834d08b11e560f184308f270c84428823516da23523bdc8792112429a0fbc01103ed1d8626681d88ebb118c5644755846a185a395c5950eb2494418a471f86321e9c39547138002000c2f585ef01e117e63a286310c66211c342830b04c511661ca831484531e1c71641d58b56074e345859c832f13fc0cb41d18c6e18c431786e51405073e3968729079a31f2097c1690456303416240a1873e00a432a8ab102d20282072c575004e03860a685428197151c2a280c78ada02ce2aa81d880fb1b5403e8850816302c451b80b2814330340eb408b823e37c202dc52b0a7203a2020c4630c0e304a01fc501096d00d606385430082117401a8d7d007e313c0e981d50a921c4a020c08b1b06009c01a8d7d007e313c06381d303aa116432685431b1e15242368589160a00da01fc0c70116360c0e881d5008200744ca8d8f17b6108c0a3803f1abe032c22a85f900b641d42a1800b009e01242e38d3f055e08d4050892881970104063808b1b0600742118bdb08f641d42a185ef0b8e076202dc08b1b06031c020801d17b617e400380e1165a0c6201fc01d0caa07e402d8228806b022c6c18035007b00740974035818e022c6c181d5039e313c01380351abe07e438f803f09da1f1c3ee803d02922c0407282b9019632ca01ec035069a357a01ac0c70116360c0138d871b1e313c3ae8755066600d422e803c8ebb031c2a14755818e022c6c180270c13051c5558314826319142ac842d085210ca063c08b0aea360a045c75d1b1207540e78609011632cc06387552232157443c87e8811704c4627808b212a31fa304c131189e1d746c4808b18fe13cc84a8cb2826304c46be81d303aa18223afd20b08811d760988d7d03a607543ae8c4f0c13119401b87c50f86216c43286088ebb022c63f874380de2c9a211c56902b2051a045c75d08461d0c29f808b196601fc2e9c5030ba60e8a3a1c1311afa15140e881d50b421d0a211c1311afa07440ea85470b42108c68787438b5e362426090da81171d740988d7d011636240ea81cf0b5e151c2ae84fb0e85022e0e881d5039e1304279808b0fb2031a3aecd0f0847047c66d4131884604c4006873b8c820e62392d10709ae01bc0d1c631096d04c621180190e4a34fc2ac8d930aaa1524211800d19b601040e981d10346234c18a87f3063604c20d1ccdb008207440ea81cf023e001c6878071062a0c642c8831b064a0ca439c817f0712365c49381d710a2068c6c747258ab2364c66d8549084600340e981d103aa0c8409887ed0fde1fc43f991190fa620644698275045a1d746c787e5091212f43af80610e4a108c39d800d03aa073c0838d3d1966031c2798d888ebf0064211475d845a010442882351b2e357c3298a928e7715646c98cdb0a9201040e981d10c5e18ec3248d8f1a7e0c8409887f1103209d411682351526357a211c1d303aa313c21186450c7619246c98d8f1a7e11ac11f80370f8a205413a8cda8847108c63f80110ebe15443b08cdb1b12047c39d8d0f0a8e471c2ae875d19651d7e00883988847313c0e981d50ef6117401b87c90fe2108c2a1855d0ebd108e0e981d10a9215642118cdb1b2604c418d8321005a34fa3bdc07f03aa073c3b08d890ef615542a88cdb023e343c39d85470aba0e8c65984f3171e236a1d1c50312da0e8c3fc473b99b6047c68781d5039e168429f8155196613cc39d477b83a2075421684bd01161f3c43b85450b42128a3b0ccdb023e343c03c85af04d11d7e0e981d5088221cc01b475d89e61d560ea81cf0e87031c8a984428e77) (q (ReplayFast.packedGroup 6 0x155421782e9125202c429c852f034610c2174c5510aaa151c174881d03c614ae3188430885f16bc1a285470f2a207216cc42f086a14ac16c4941890610b249fc68b1ab914262808508927b1aac35383af875e0bc249dc93b059a0b1c7fb493b9de60b0c77e49398002000c25b863308ad24de2b8801f0392053249ac01100de076a498c5a721f9246e2aa83d303b2246c2a34453804e05342f79074818f155406387cf07b2114a23ac55108ea10b421780011551249e4938bb8829f053c0a4456b8ad641d2497c01f02991c560098202898f007c38a411d8a8e150c2d684c6813f0034201404b861214d404f804b023924ae00f80ea925315441e946f38de6249e3198a968a0b19442828b06924b006403149238b1602ca41bc1e3106d2486007921883f707ec1b1420983b2290c33041fb91320e041c381fb0411247e85081d6923b172c37e49098c8a31342e5899e89cb076426c84e50c761252272c0110aaa139226cc555121110ce2398433085a000426c476186de33e226cc5292181134e23b81308967134c3b042bf918a1a2c43a82bf096d111634584d9099e1f5417442bf89fe0f4a0cac68b032a13540cb82bf04d212cc0018445089d246e2f485f1096500fe03a803e833710b421a852b0335121626f8485001a1f8a2eed1c700e2145c07482ff0bb90bd62a682f492331b54552889310a215241cc477b8ef648820dcc6550a8606e42a34185a23e061248ac0790b5e0b22486c3770b09238e8458b4a87a716ac1e948c589b2133c0ec48bb9ec6047c7d543d787ae075a124c2c320d243e2123c2470492075a456c34d042d10e607a843883cb0e9438241038832079442e831b2106040a2dcc38703ad0b663188af90a1a0b642dc854485b3290c2c981d885a30b4416c8047058a326a439c7412355217e44c88728ddf1b5c36c8eb4859f0b3c1c081d685630dbc19841b980520ac20dbc6ef0c5e18c492b863710be39fc2c8873f0aee06e400f81b690bf18bc318925710be1bbc45d81cd1cf22fa4729875d0f6221b20cec19d1825217e377863f0c6218bc92b8e7c8dcf214c86f846d047e1b9c45647a9954a309c86f911f0f511cb62d585a7098e150a377c1cd00811876422837d86fa300a020c8b900810fd611f846b14e6300a020c0410c7e3a2c36b804107ea190431f8e851d063a2c72a854d0eba0c8442f88a519321bbc746873103730d4430e404187ea06e411a80410c7e3a9c396820e914f0e04039869f03ad1cb611a881f21be09d472d404187ea06e445a8827210e1ec402083f5037222d440f90df046a238c13a86411cb10fd60dc8bb30c6e24547558ea507ea392c279872c87eb18dc46283f5240239bc453911f03ea230610884ed12191cb639688c11d65245631b83452405230e03d859c837306e45d983f50c6e230c31b920291871b5c199831906ee22bc4538e951186081c84241b983723a1431f86411d163a0c36b820d959e482c48341b9866608d448a89191236083440a81b903d1246e4578e6b023e396a48cc333062a08d418d81e9102a41941068a591d21245e36b8aa4841b4194106889b2112118c21f86b70cc9245647186d7066608d418a831b12271d040f449119036209c3d4490fa4962a22486c2b90a2d242e461886e920b1b5c56749038a922e2a480c23508c61eac20b48e9846a230c3d588e590de0102471c63f0c823a82068c0050006018c02e80d105fe23920a9c5470c96054a127c24f0cf5234e2ae8820831b151418b90cf0319234627d8a531905231e879899f0aba168421048c587ea1b5475984f10e5923061fa86d503e91cb63208e9f0c5e1cfc2bb854910b211946ea8019036e0d4439648bb8c6218bc31b92571cf5181e2118a888a97152c230841687eb234c5f183f5185a01b40e68c2b183222e45938c1511a223021fac8c71176289c16081cd1856238c10883330c0e23044628bf309e6234c5f1831906ee0fd4891816d109a2f42471c8c517e622ec51381cd185613cc41390872186468a46ac2bd0949181e0e68c2b1832181c119911f0419234e46a88bb144e23145f98b99098213cc25088c517e622ec51384f3173221e443b90892152110c90584189177231c46988c1212a2f8c47188e9117630b2474c83910363064473c29111d1238e4628bf3212a2f8c5cc84c10f62430c8a548bb915e22ea469c8d311ab073461548d39832234611988c30c0f2e64232886f10c6181c5c648c986ee0d8a463c8b9182923161a288bb91762f42461d11f22121ea2460c63f0c6e38ea45dc11f17f922e6012834d115122be3188077163a161a0d5c1ab0b9a4332097c021025d22a6317845886e3007c078405586e22c2a021c055008522761b6815a91330d941b5831491231b64613488fa1ee41b2446c46d167d222e32186371fc5222627b82c72245147e39986d50a3d21d64fc84b909b20762284c50903b121ce12f81d68a83154c2b3854090e30dfc3d940d5847a0352430d0d301911396272842e9097137405b46bf91661afa424d10914151fa65bc87968b87170c3f48eee8b870b1c69b43d38b4e07620a9c7450d221cb41e981528a171bfc382859524a1138e235823d1136170a223c2330c2d106e271841b165e008c285432386aa0c8a158c5c70562111a3afc4630ebe22ea422c23f03d1210600f810c8a17) (ReplayFast.packedGroup 6 0x38240068bd506620fbc1ff8b0301a20a1417140df862a0954327863b1c12116400080df0731033e16e86450ab2085c1ca844d019d02067c08315063601742ae805f1f5a02047db82631f6a1874704801b072a3ee4399809c84c701740fcc64f0f31020618a831b00ba157402f8fad01023ed430e8e09003622a41ca805f1f5a3ed42318fb9019e15240cec4170f621c42067c5450183098c626408180ba157402f8fad0c9e3404704846501023ee42b787450669020602f87d11f59017602e80811f6a3e3c2ae856d00be3eb40608f81019e0eac7db819d06723e9446b864911260e64016854906362142067c00b002638247d2846d20ed030602f8fad046a335445a84491f4a209423588dd1c120ce4006835b1f6d01762b680811f6a3e3c199805d23963edc02f8fad0aba0c540608fa50c92004c1cc854906362144467857109c6248c2428e0880bb15b42ae80811f6a0ccc7c7805f1f5a0c540608fa51f0208d40fc8fb717da1ccc1fa8e09001a43fc00c833111320db46d6805d019e2f3a0fcc3150636017c7d686450ab20e6400681e906fa3822060c31b1826219486f90a921e23e048e58fb70eba3caa040cf8f01823e940fc855d053215dc31d805f1f5a02040fc83bd1f02004c0168fb70aba3ee43b08466877b18ec7958fb70642111c30b8e09045a42c43f284890d06090429986e512460c542b7876083f315dc1998bed0c7602047db8fb90daa15c40fc80130732248c24184df0bc107e618a8f81066222641b681f91c121224006892483f30c5418d8233122503067c780c10aba0ef40fc82998c9620847dc41f9877a18f40408fb70aba017c7d681f90dca3cac1f0885b16de2b24704845d05310f8684483e088cf1b544368c17210e0f86832844107c2083a1dec0811f6e017c7d6855d06663cac2a681f90c963ee436a8b8b08ca38243e9800b01323b548f3828f02723e6a0fcc0811f6e0c54795854d00be3eb42bb863d0aba1d845c5845d08ca1a1412e8e0881833e3c7c080c10c963ee42ae882101023edc7dc86d500be3eb42ae8333062a1d843c387d1182e1ea422e88b3045a081c56f86bc818315b47c08f8f0aba20840408fb70daa1c1c32c805f1f5a157419983150ec203042a28549171611745fc8685045a1ea2060c5a1066611c2040c6390182192c7dc80811f4a156485881f91f02004c1cc41f99c1208cc1dd82dd00be3eb42ae8007002239b421c8ed503f232b410741f985ba0ccc18a8bed06320c9c2b4815b13360e3410f88a68103030432581f91f02157402f8fad073a0cb41d591cb05ee000c0078333027a38241de84651daa1124040822d057239dc07380f10a5e28f20fccfb90aba208402f8fad1f7215740fc85491716118422f86db1a423494199831906ee1b643888a5b013a1ea483f90870b6a119c22188ed09f2225a0fcc1f905070ccc41040c181823e042ae86390c6a017c7d6832d0756472c17b831700260ccc70483c71f4a1194224822d1cee0a0c1d0838c818303042b6c5771f710cd618c86a50e5103060608fa50ab215148588e09046618e42ae805f1f5a15a419a833308921174289c42d0867137c3ea43358ab207e62a285a108e1030602f8fad0aba07e42a48b8b08ba1b6431c87a9066a08b419980c10d0907e62b8805f1f5a157431c854503f21b643e8845d066b228c3d488dd045a334438c41f98b42017c7d68d211a4a0ccc19a8337062a0c6418d83770b621b643e88c230b662a9445187a908be11843c4860d21be23e4117885703d60e6c3b8405f80be070e2ba81b880bf017c7d283fd1f6a3e3c2ba89670c5e19447dc8f2b03863edc0fc8f8106b3004c2a1802d0403152418d807c83f3481c3c941c380be25247d240d38ae615b42b286450ab2242421981d880bf0ff4206897700be1954014857503f2070c41e8ad30b26150a02fc97707fa3ed47c7857512ce19447dc83591f6e10342a185490402382400e800b000e2a2454d8aa30b26017c22a80d30a250d664b386511f72151c19685a106b20c5a4bbc97712ce194436c8fb892f3162484587a292ef3e041fe8fb512ce19547c78975846a1ea24b7c7931e550abe157845492cf15d44b2c02708b5258e368868692c32a8c923495f8c8a15644cf90f30e0a098e2f485cb0b61037e131802b155600946ca834d213a001c06f8bce84c700ac44c833107f22fb41a6826292bb0d348e5495ba14e13c4672495788c618fc7c289558dae188a4a8d0951cc907862a381e10a89253e7be800d1efa2f9c1cc47c78f8e151a4a6c01b0729252e4a58577129619642a3854306ae0d443ac871e92971b647c349498aea43ca068c0212256093c128800d17aa075c6d1836d01a1165e107846312e9017e2cb859300bd05be0b784fb09ee41223fcc5e90ff114ee2f4853a84930a4412449478ad207624a2c46b22221e8a4a1c34f0ca6009422c49398dee3e5a494c3c905bd1f6615185248e5f1c9c60d872e8aff47bc2bf40b3804e15d422a907508e617bc059854289371a2c24d452b8a5a29520cbc47309fe065c49c852a8f2b170442a44318d5e10c435646618cc216ac2a2463187921f641c6421d843a0b82058c06f0161049e2968537024d10c631b8a82885f19142ac90f303c610b205bc011016d0ebe320868b014609a41d786aa85d3190449f41a380de)))) (q (q (ReplayFast.packedGroup 6 0x449a202c0170b0a3e0c2da840503de3dea202c05d1f0a36cc20283330a3d16d62ac90f3133e24243854585802e017431d88b11ef61014199858488f3309c88482751e5d115e199803086cf152403e41b1801a00740d8847906ce115a2d9d10121f1165e2a285430adb16842ae90b481a7034c8794017802e3eac7c586d900ba3df44b38fa30ada3e9c2bcc23511220f8c884867e8adb3e2c7d580e90a2313f47cb43e19f3a39bc8b287bb1dad005e02e80171f0e3e544b38fb307c223a47de40c18a8a03042a143e19f2a05e40748fa082f30b0c278804102f21d943b486c1142a12920bcc4f1058612bc13d87630d690106161908521961d9c288401780ba005c0208f790db205e47c88891182e2a943e6908907c23e342318ba10cde13047668e67212a3804792823f18c50f8636c8f79154a22c41fa863f1cce3e4c03686df0dce38020dbd09507ea399a020c0170082017436c8333182e41941fa88b1036e455c105437189da0dc21b2c4630c01010600b817906ca01744b386d9184e442418a831b11620fd4878808500822adc70543659f0622c44ab89671efd05e600b80e98c6e22c200bc05d02f2005c7bc8f910db2305c6138aa521121f14884856d1f1a118c4838ba10cde130425f8ecd1cce425470086e7108a08fc096803a802f03a400b83330db20f8200bc0e906663e0c7bd86d91122223c552911f1d9642a457d8dff212a005c73284c10d622e8420a84ed21d23dfa074c36501d21b6461387b52212305c832831522ca0c6c1fa90f1010a0df2074cf9d1122442407443659f061b6460b8aa52152259c7bf880109e6138c7658dff212a39942608bc282f301741b285971f1201742bc86d902f201722cbc3330b2e1b6469945978c6e0ccc36c8891182e447c459922312ce3e64107822d0f0e13c435d87170d8643422c2c9671efe109e161842686cb01741b28f890ada15e67c68711210e1b641e184f11d9a13145bf8e67212a38022b6c6d902f111c62ae845d0fa1113618a8319077b0e7c1c683ef0661059660b88b30f0e0b0c09c81650d7905e631690c3167615d42768989094a11742d08a0f0a9205e21b2c05d12ce113423886d906320ddc1fa8c17184e41943da906306ca0ef465844fd8586119a238c31506320c6c1bb889122121ed40f4820704f63e64233c4f1093911367bd84059b661012213c21109e220a2202c2c30db20c644b383771efe161415e895a87eb13048a743e1982e419469983e087d73b4c70390951cd50f8645a8f9c877b42547344031862a0c6418d803086fb3b5c73790951c1503a6074831486eb08cc1f143659c063dec7c483150636111a1acc14116b6051a19cc2651ced0cd601288ac85a32a544354299984e2a94507910910a615245ce81e8851b194c5d14285862e0c5428583770eea1db2130c7bf062d0906325874512b217e412083ef06ca17cc3cb8728824b192c0e787450249097e2bc85f684ab0b44146423785020e1c453421d89f60b341da41258e920cc2074c31b21e1037e00583aa812708cc60b8aa520ca437c02fc20f083a021202ec05d0f8e3ee406f809300be3e3c031c271069a297c10b831880bf024c06f800b07563edc0748fb500ba017c324835880bf017404980df01d23ed400583ab0a86151c2e3854900be3eb47d282550ab6072c2cb822d00c503a604980df00ba097400583ab0326097c03140df80ba1f1c02e854301263ee40748fb5022e3edc06f8f8f04e22a7c3fe40df80be3eb4704846b01be049208bc647065a472c18b850b078e1dfc2df838c81d307e47dc8f8f00ba150c049863d00be3eb47048f2b01d23edc36a82251f4a004c0168aab0a8e206473692470f0e184c2f685ef126e05340a28ed5022e08dc10e82cd01ea25a2112d1d716dd03a6049839d00ba151c2a1814d179a491a049c05d0f8e024c7dc8f8100ba03a41128e090ffa0d3452f815707d508960748fb700ba150c2a48f2b064207e47da8971108903a602e85430aa603a41a6801b00ba43cc7d285430a92017c7d68d01062a0c647da831b064e118c4168417045a216c1119089058a2f9433d8ed481d301743fe889d14bd024e7c08fb91f1e01742a1854901d23edc049896f1f69024e7c08fb91f1e03a47db8225050a3e9400687e509123cac1908093045a098430b833309f9024e7dc80e91f6e3cac19082251f723edc36a801921fe2494030837501261a1c7368d8d23ce067c7cd42859f1e3ee4074840d00ba098e2a389610a85097e0e58a8880c70064487806284ab0174199860681d301742a1854900be3eb48798fa501d224047da40e9844a095402e85430a8e171c00c825f00060f642d886d9080e17bc76a8143009203a212fc6d904aa34cc7cd91e7080e3b5212ac05d0a86154c2a385c706660c5418c86f9080a0f2c5e687bf03b2097c2458962844b382411980df041e209c40f87b121be017402f8fad0a8615245238fa50ab23edc13a8f2a81bf017419987ff0c12150a040c3f5172a187202ec05d069a01742ae805f1f5a0c5418c831b010209c48e58fb71e56033c7da80df1f4a192400983990a92085c7048c0310ca224c428856c842f092c00d8807092e088a06fc05f1f5a157423184270eb9033e11284970ff5020618a831b06322fb402e855d00be3eb47c080811f4a033c06f8fb50c3a) (q (ReplayFast.packedGroup 6 0x1ccc5528c171126138c6ff894f0a9215542a8807d0dd60c6c18e831f0eee0c54242833303b2147c1f185830bb61e2c92f82390abe13bc42a41658db220043888c1709e6421c3d884e31d960fac4a88dfe80a73e1c03681bf1b6605947bd80531efa16d47c287330a3e0274199855d062a2fb42a183d90662009c6d685510165014e00b86551ef23e1c36c805d00da06fc552907d2152442c3158ecb10d637fc236823d0b12014c2a480c11f09059600b86551ef23e1c02e86330c5e1b643168165218612f48d9406d837e005c1be86531f2219440368fa71f0612542f9860c86fb06fc00b837d1f22017432a8faf09e23ef40368fa71e5a3e0c2da8fbb1122127488482b904ea08b46ca437d837e081400b865700da3e9c7c185b5007a1832036c1bf1f06005c02e84711f7a1b64448871120fa447c3da9087172e0f847c886551f5e01b42788f9d098a2dfc1c2837c87c3081432b83e101260fd47058e6f003a1c8a1f0cf9d0586148c04983e090f70fd43918e6680db13c431684c5210e39bc5bf806d186a382a435c7bb1cca20f62608833a28e353a14cc2991f611fee14c8f928f47009c83a85750b42150c86585490ebf13b46248a0e8e3318bc3af800d073223d42a487190ed242547288c331ce11da675b8c331db11d7e3178e0d1c1e37ac6e6832100222462300c62f1f423e5c7cf87691e4e0c84552807d21be15244228399001a380a288c46b0c0111e6278869282070a442608102884f102423c881e810b0b0c11987a3103e426486f837711e202121f0c3e11c150fae260875e837f109c00b864d0c96193c319862f00ba14440df8f951f1a13c436c88910e221274884908721860ae41f58f8b0ff63c947c991ab051e0a24001807311ea3b321f5c4c516fe399c55b8e00837f144400b842707d60174326864b0ff606fc435805d0c9619341f587fb037e1f1c02e41bf9f6611dc0498e07001a479c76982cd037d0fae02e864b07d620cc7d5883d1e5d21ae7df88598dae1b7a41ec4f108fa383c3c48ab71ce51e262788788906701743e383eb8c9a192c7d98fa30db20fd483e809307d62e5c27b8829859a417a412c3270d6b0cfc18a425580e608dc12a83168a23109c00b864d0c96193c02e8f791f0e3dfc2788711093a421c15c82cd214e3b2c2ae8073003e0f642a1854701e20724923447d88ca2dfc6bb8864884f005c326864b0c9e01742138f951f4205e47d9442780ba005c327864b0c9a1444213847d1f1a3e2479286d90ff63e4c19083c3033e1ad4766447d80ba005c327864b0c9a1444213805d0c9a11f23fdc62f0ab204c44cf90f3090619b4269c91d0a7511f63e386d91f3211f423a84d288fb15641ad90b10022381c23e8e6a8f8b11742fe451180ba005c327864b0c9a109c3e28f8b1f5614447d147c58c96193c3e287fb1f2a05e47d047fb8f8a1f1e36c86de8f8b1934325864f1f1a3ecc7cc86d911220fd4049818507d5109e7bc8f7b1f0e36cc7bf84270586256c199855d06322fb43ff814907970f2c1c6479787ea0faa3c9c185184d18260c2860910de46823c4cb670a92165a3bfc29102710926124829108ad1da67d086d51f3d1c5e38b8faa8ecb119433d475d80da2f520dfc1bf1da51d4636c86d71f7d1cee16a82cf06311cc63a8918d06de0c52333c733047e199a2a7cc270f6a305c45982c7190630a427b854e818318fc060472380da2fda38cce73212a3b6a38bc6d51f5118ae38884f72186127431582b904163992385c55d0505005e3cc80168dcb21ec25246df89e207d235ac71d1ccd1a4e231867b887e21644348549221641ec2a2466f9b5a0cc2309c2dd0776443a2a0c6190c2216c42a045ed8bda1cba2f9c05d1f761b5c2f9460d9f76382c36b80928c1313cc10a84a4892b19141ad899f21e60034098856f0ace125430d85b08c0f01cc84b412586ae2f7c1a8839f0249177e4cd838c840f081c0f44479a1be43c223bc6d71f61005e00b84718aee1f1a1efc4f1121610fa1b9cd990a8906c62bb8152818f22cc64a4017818e0f7c7bc801703623e341b98e01001a16d47c98f911f2a3c94190807d0a921cea1b9cf95080a3e4c32283728363034c7c984051c0219040d844059f2a3e444489109047e09d479243df818e005c7ca86d900ba18ec1fe8f8d06e63e4c436908709e2177a1b9c13108e243ca063c0c71f0e005c1b98fbf0dae0f7c7de823508f10f7e36b8f2f0642024c70784892162152461385d922121cc41ef81e886e7191402e81310b6a267c87984770b42157485a8fb2818f101400b80c706e61b6402e8c17184e024c832910912ce161400685ef116a17ca2fbcf2904ea3ec22f9c00d184e44247d78f2d1f7617cc30f8ed68be742548f38e6f08223e722f7c333062a0c645f6833107de0ffc44c836d071a00648f38ab7176916167058e0d170a37aa1b9c017080a031c2da41318ab204c4879842d0bd2410a063c05d018e0dcc66c863b0db222c423a84d30b0a003424487e50f7a1a4c894458589fa380a269cf291f32381c7d883210ce6067c7354373818e0dca23ac6d901250dce36c863b0ab2267c87990b10bd215742d888d9085a117404987d11c0d031e269837319b211dc31d86930d9611d4063842c89a711dc31d82dd0ab2134c85f8833085915b64cf856d21e50dce391889506e6) (ReplayFast.packedGroup 6 0x11ec6ef45b3979e114c44a42bb8196216c44b85b312ce41d42d082bb11523f6215dc89b115a08d416682bb119f447c3d248ad9a620b040c287a48b67225c065885b0932259c83a86330b42161c5e78017222e0ccc45685b31187047c79f45b3846a16cc10748ad823e3dd2454c21515c1226e613818512ea40c244bc0cb0fb60ccc18c90752146445a44ac575004e243c0a147db8db2101a3e7c6d90dae40ca3d2c4f7110222f43d28ae08197070c06547a382e203bc19482468d932e0c2e781d68acb0e2c03b86c70b9e301a225c11f1d910e167c58201823e3d0a069c2010731032e2c8864d09321b241c288a7112e22b4069864521e615642b2844b0196137c2164385893215d401390750a8616842a4838508a61f3a1c2c9670c6641d436485ad0b0e0e12364c4990aea009c4b381cd20ea150c31985a10a921e8c85681af097a22543ed8bcf07b2445c0a180e508aa0d2419f805700a21b223edc7a320ea16844b385750a8615240d78895113618cc0138587109a22a40a681b3058e1f6a229c5750a8641d4923803d08a50e162ba854320ea171c2d080270b22432c83e84ed172e11540e581d908e60e1245bc75f219522b645385b5112d22a636c8ffa870b3bbc1c28ff2914f1b5c36c901491431b647e6489b8db23bda44bc6d92005225636c8e8c887b10f42a880b3029d1f3e55290cb215213b422a845d082e30a477743b78a920eda338c7cf058e157433883fa870b0e14801488f89822c7a307c5511235177600f85dc8263191409841a38022068a174c4d505d1114e2ba84528aff156448443af89aa0eba04ac60f01291336346825485ab15fc18b419b899a066a167c2d5059d21d634588748837164c20d471f8e3e151a228c5e908a121ee32580e88937135424d44ad8d1e230a0cbc4cd032d05f62e6817c874f0cc41d384ac8b0f47442c383cf10cd21ae2d286d91851216e24c83fc8f9f13dc3e784ab0f6520b62d2837f14b5207e1c487be812b172c04a85448f9f0e4445b838481971f3c2d480ca8ff70cac1c147df8f663f7a27ac4f510ed1eae2d490cc8c9b15d432689648f2f1efc18a478ba12a37d21f4c33307d11dbe74790951c451da672f90951bf11d7671e90951d651cae23d84548e5311c481647239d56425471b47199d2a42547144709a0fa2a9484190df11cd0f8e25e83e28dff097c80b43b5858613c41da46eb86a2409a2eec1c10bb91b9e71386938c56017e119805e840f0ccc18c831506ee0c6c10390848207040c8c18692863b0b0c18e468985861a2461346939a9e21dc44090df0f6a239a1f2cdd707ca3b020c7cc07031d161632585848d2313dc250467b88ca1996278867a8c571194305460d8aba0382300c2bb043a209c2ae90c30156151a2fbc55d10ee150c85491428be7047c7ae45efa07e1b5482045b3a2a22b822c4c11f1ec916163a286910fbe1ca22c1c6410859031e27d82cd018d157e16082350e1a102418d912e89df0ccc87744e386660c6c30b44c5823e3cca054d1c70152140a23fc415083211742a4859e875b0a441d641ed88fe07b224ac4650bfd11b61618c0e88cf209c41c9164816325cc26e80b088af20e441382c32136418a02fc81b104e017a202c11f1ebd0fae08f8e5687c711743f143ad88ae0eb2139c35717be0c6c1bb81eb220209ca1f0c11f1d7901860308d8d0d0d0df60ac808e86cb0b0c87a431da14a0c6c466423f852216cc0f542218b22409a0dfc2910441059608f8f50818313c4865406d94b60ddc029c235132e0c6200ec2cd07f5005e238805d002e030403681bf003a014c32a81651f661b5c2788fbf0b6a1a4c7d541658db20072029c6d91f29007602e801d00a61b7c7d94053803a03040368053037e005c02e8aa520fa305c86f88932106442c8448165063a16d411f85f70a2218bc60b908920fa442c552889321be0d9438c800d0e120e6447a86010a92479c3b443659bd609d4706423f837e16d4029806d002e017411f822d0c5e195c1b2800d073215241be871911ea1da48f388e70c010df67948fb1064201f21b2ce0708ce0c7e15c8d94863b3e2c7d184f1093a0a6615c81b794be2b146ca4165954a18bc1b28f8d02ca11b411f86e7053105961fa8e6b0f2e381c2a780090eba3e6200ec0c100a601b40df801700ba19547ca801d1f1616d401e8f93080a380200ecaa50caa18bc00e8e0108da08fc37387fa803b195400e81b710f63b342a78f888183014c03681bf018216d43a8823502ca3cbc7df82398e8209d20b2c8910472447c00685ef1169030618e80c10db23eaa060c16500da014c11a81bf0db23ecc36b84631f7e1eac060431d80da25d402940c1914203020b2c053037e05942da803d0ea208e6552809321be16120b2c06d00a608d411c81651f5508e602e801700da014c11a81bf0c5e1ea411c86d71f7e3cbc18e8e0f003a41d42ba85a10a860f6422a85490e56117441684170636216c42e83170dfe226c885914506ee1dd433284a50d661dba18ec23508da02146bb8fa1103e2bec15d83331db60c6418a8327046d08e6029806d046a059636c87a880a73e1c36c805d00da06fc0298f7f02ca3de46d984f106ca3df42da8f850a3e144424e83331bfe0ae418a8bed16060cc20b2c0531efe3e1c36c805d1a0e340c03681bf02ca3df42da8f231f0a))) (q (ReplayFast.packedGroup 6 0x102460b419d833a0abc133807b0b220f64212c4c508da047c204c6d91e7d099e2c883d904ce45b21eccecb07b23e1a133c46304ce1a2c204419d833a106e8bc8f82880b1b643e8920b141d06760ed80750d1616742d385ab035a101423885690846150c19f8549099a10247be8f8708c60672204d16d098a118c2ff8456880b01d400380af002906b634580750a12231425b40af80ea1a2c2ce85a71a2a137428485692496266c0a38143067e036c15480b9035a05f405742678d1e17fc38888c283b700140008267003e076a157cee709f60b3424e85911fdd099e00f826700320aba1f3c6d708d90abe6ed859109f60b3424e8e1684cf00ac13384910b221cac1578ee71fde0f6627d8032855f11ac11e8aef047613ec166894484771e1c77541cd9f8e05b40e4c0790b5e074a0dcc509096905b60e18f7881cb2b8427b82c71a4e320a02bc1c1108100f661382c70f4900a61488810804700a401185750a8600f4283892702da106c22a403d805200f4072803d0aea150c2a380290046101201ec9670c6615d42a385430b8e06e40148023039a00f43dd82af04760f64923845503922bfc44a91170286037c1a4805707cd05b62ba80290046141c379816d124d10162298451248d0abe2ba80290046471c205815900a20aba1f3c0ed05be0c0421240e5838203921bdc11f1e950d962028fa6868f1b5c7bb42f58f0e0b0c84c827b045a20d434088b305d71b0c35e42bf823e3e2a15dc271068e1b2211dc029004601cc00385470a86116c2e386330b0e0f642d88455179a1b7422841ed8c72155c19587048387047c79841bd823e005a0d0c11f1e81065e19082f48273238c57d40418586010483e907302720d945cb838f06f60bbc11d86bd10ae232c24f41178f0e2b2a05fc257222901b62608a3a805300a405f806d07ce065c2ba80270fce193483a81430a86045c2d3843c832f02fc03680290ca215cc37882eb0a860eac2d3850524721a8a0cac37f20e505b622a85ab03d902fe01481a1057600a2059c11f00b9023e5648f46805300a403680290aea259c01e845320ea150c2d4855101ca11cc08e80b3062e14b42948bbd014d01b60ca81970e5a41d2029c37f190500a602987e700a6023c014806d0ca215cc37182eb0a8600142d385ab0a0a48e415f406d88963b6a014c053011e0f9c383802900da1cac3af80a10f0e081476f82e105862a14765816d07e501b60478029236a3b7432a80be8053014c04780290ebe13fc36c809320fa420c036877f149a390c3a18dd880db1b640498ddd0aea41d44ca85a100da3bfa014c053011e02843af802881430d8c15684ac805300a436c81bd14b616842a3855d10420ccc18a8319014225cc2fd41bd86ee0dfc18c8ecd0666234c0dc40299dda195401480bf83721c2c22c408f80a61f9c02984090386023c1f38591017e13fc7ec40bf837a3e1a047c0530fce014c1f381c30e0e1cac10282cd0f0e15d4013907509fe023c0a182e1000e492c54284b107a62d7c22a80bf0a7225a21f3c7e7179d070e20481c307ce16447e643e780a610240e183e70fce3de21f3c40903861e1c36c907509fe16847e082c707cd102632684088ebf1f9c029440989fe014c3f384090ebe2f3c42d855f0b223ef40ded11706fe06f242dc4090b221f6e7d08791823e3d623afc4090386014c3f385911f2a047c7a644098db210240298575004e259c83a8543122a15240478a0f000e117425884548e57329c6a487908dff16bc03c859c8813070c20484ff086e1bfc2c8872a8dff1bfc80f472ba006157c82244098386014c20484ff80a61a3c2c38027011e489a204c5c30db210246139085030a0dfc3f38f8a88133fcc80d90f708110ab61bb85a114b5014e02985750b2241d40dc85a1055a3b947f58fc70db2296c255840687fb005c08f8f38855b41d42d0857503720ff42c88053055a3c6c7798f170db201b2156c5750a8615244b386330372014c2c883fd004e0ab42c3893b09fe1cac80790570abe40b2395c6d90ebe127227fcfff207a157c80c42ad8b22014c00b82ad023e3dc2156cbcf222e0ccc2ba85430a9206e40138053055a0f6422a845d03390ab63ed8ffe811f000c4b38633059216ac2d380010aea023c92583d3055a005427f872a8bf73bb47668e450522309c3da85e28b331664340456b943e0c6215dc56b057516ce36c86d71e41164e413883918cd10f6925855a80a7014c21e856b87560cb4005831708e741d485180e4887b014c0d0849905750c36346858681971a3406542bb8aea009c2a18a891536164c2b58454835f1b5c82341a1839a009c2ba8013007a151c21e839881970a8c82e802e810b13dc61740538b220aec42d80531dd63b9c36c80270aea41d42a185a10a92296c1bb8317063601f477490f3116e3b82029c85b0576032c2398f1f0aea009c4b381cd20ea150c31985a10a92014c87985531e1a06bc78181a1010a0a44856828f1bd20c3472741af8a8615242c38bcf029e2adc0d78e4e80a7259c3198f1f09323c842d986d70b0e014c781847b86ee41ca239c85b057611cc36c847a861b12f43558009061a17ea23dc5750a86152483a85a121e6009c06588b700da3c22239c0cb09321b6483e8093221615d401390750a8616842a485c70b6616b425288b709da11540e581d908e6) (q (ReplayFast.packedGroup 6 0x126417384f108e2165c3cc834d14be1cac3278319155612441bb87fd0aba23447708ddb047611945e54055809e10dc04d8055093211c4278814d212a11c40d285a1056222840604055a12a0d3407d842317da093c15b834d17da0c643cc86331172007c24c838d03520f244cd906f0a3201542b880ed0a1a14a43f7409b809e055424c847109e20ee42cb809b029b005c0bc83a31f99026e00f81c1238e01c4239814d0aba14fc853896d0a0621a41bb809b210644e41764473802a471a1dcc01f0a0e09b63cc834d14be193c18c8bed089a0c9c1c683f1079209b483743a38f0e1b642d28538853700841ca41758832110c25e84ed096902be90284b4809f02bc0278ee508e212aa027c0af009e0ff42388feb212a070403880fb1f8e0b0c0d285a102370f6c1bb8c09062e0ea40c340fb83820d346e18a5f06322fb4127881f066102be05781c908e20e8c5e78b25069a146418c855d094902be027874306aa11c405784250db205b423d86d90d1102be3a1807506aa00643cc834d14be0b2418c8423049e113419387bf0b4e142416281a902e9013e02780af1c2a11942398ee509f60b1c08d8baf16fe21a43ee9083172e032413d86c101ea03ec0b5838f0772179c0dd829b101511ce02780af095e3f1c1fe84711fd6007c70a81c10db21e1c79c82251fd2183423944af815e141c1fe442b8aba240a057c15508e202bc08481c9074710941d184d716490e8e7bc85051db904263cc8025069a24545e785191b864842057c075003e425c08480a9015d042600f8075002a001a07cc4fb0f6502a62d780a912d5013e0aa8fdd02aa03e43a184711fbe013c7e184d71dc20d548bb404f8f320d3448a83191efa0d345f68019071a14141e4906f13363b8402780fe81f305542388fdf01f23f0c16184d702123b821aac5af034b174c2a2410980ea425c0aa84711fbe3cd400a811f1efa16bc084854709da157438040f98f3224548bb40a9815206945f880f90ad2142217ac58104a10b8e325868b22cd042600f91c7038201e40ba84c701360424494818683eb2fd45bf41c38a6a172426341698906248a0aac2f503863f4c0aa861310b23f5a0aac2f503860554262801682ab070c17a83a31fae3f4c278843708e23f6439585970f0e15240b48fc102aa0b9c76f82e1102505568e3842b02a905a652f8169063601f47ea41c385ea0d5400b84af02f2070c0fa80d18c26297c1a68bed06620fbc1ff8b0301a20b8a257c2f507fa0d560fa82f5095e15d41aa44a586ee23421aac09f09e2184c238858b0aba151c2d084a505620d547e6457591de184c2ba458ba14e42d4843858b058e23443b3895a8b173bac4368ee88aeb297c1a6831917da05fc6e18330895f184c04f8ee51fd21b5c25787931f8d12be00d839509570f0c7f541f585ea07d400b83fd02f212ac0e1431f863e4212255c5970ada297c012834d15560c645f6814706ee0cc42ae8899214e365443482b918c907d623881f4856313c4252887920ca12bc255906083eb0ac42b684f10f8e3fc436b81f48ae71c3457a8bbd16b90d5643c88b30ce23b74161905e82ab154438e83130a7e055204bc653004a0d542bb809685630bd421b82b11f8e067431d82af058610dc26b8ee50e3a070403883130b4216a41ed8377062e43640c342b18ae605ee1ca8a5d02f6194c1a782dd05622a022b9c2f51fd6141c1e18ee481cb420c88580e48a730dfc3724507869a07045b182979b860a5a258c64b096113fe27d82c70e010e8e2b68fd28627174c0e080710cbe0e8c216861b16d61772129c785170108ae36b819482d3193c1298025069a089c27f822b02d21604171833107120c4a27fc02104a60d340e0921116c512c618c81cf8e8a073a239c47306661c6c46f88e1210e447c460844288e7007c0e0831516c60504193920c87e713ec166870085eb11cc0fc84b1086e11cc0f1840909fe14140e187070c76233408f8eb906fe0fcc03a85a10a8e267c164876105e9141627d887089ff18ec7bc84d71d9601d434584d508360ebc66c803f0cd2183c21644d7830a22f425dc4fb105112c621b81e308e21092239c437093211cc0ce41e3893201e437f85af037211642a28547133e06742aa85f5096a17c428a81e30a5a11c425d449f89f62a72239c4590836116e1a6844c883713541dd89310835068e03781a288b324543cc44578c7e0c9c3a785530e0510c668a820b09ba0a9c218445589aa190400684850c1e10d2229c07b075e049c44f4451823e3dfa225c82b086110f603a9096884b3cfc08f8f86883710bc4c64409898a3dea1ecc07b21fd07362ff862c81231a3c496886705f60244172419d839a06741ec840908da1b6415744099fa6332c2c343d9839206720dcc5af0a8a151c2c580790aaa17d40dc42d980f21eda0cec19d07f90abe2388fea833b07340ce8f7f04ce11c47f242678db241f48418a4d01423f420d1c4d70022068c16c872483b71564322819b0cc106760e683d9055e076c0ce83d904ce3b2c27d82cd128a37fc006800706b634bc1f38f8484cf076c0ce8267001a489c1ad84c508da1b5c08f8f3c84cf0f640ed826700f61644212426784ce001a1ecc41b03b601d4003819d018a099e1338dff129611ac11e8a39182d099e23883d908d6099a1ecc11f1bd9099e11e8a39023e) (ReplayFast.packedGroup 6 0x126e146816b09ee12645e7801718ea21dc86f8359869a370c39d81b685330a3427b829882f70a341ac849b06d6088424c84f7058e198c00b817b004600941a68a5f14d20c6418d8ea906ee02f224dc02309ad0d66146802309360d640fc80d114be0c6c36c8671204638943a08844898b2f3c14b449b82d60a3424c886b002d0d660118671202d0a36011828d098a1b643cc834d14be126c613863306324084884858706b108860118220851b1164011828d09ca00941a681090e860c645f68377071a0f2483781b7045a205c046908300a639aa272c28d004613860b28f9889af164481d44d1851a0344084429781a20d3414b85188533224414c849c898b250c82644af895e309a1acc359036d12be8428299a2120a6224dcb550bc903d607a849a89571b643844359869a0094167836d06b10c1e1638b9f0192033436089fb0bce0f1445f81ba8147028c0938306894b218c47240e58fba039224dc291093505a631d8168893713ec163886118211246235866688f313ec5bf445789e631d2229c5af068a2fc487e883710391146008835a8857193c86a419f8dae067a212c54708561512205c5a103491026278905e87fb168484042d78d1601d431f82d70c690ee68eb8b4a87531b0c3414355a0521874713431f984e44245988a5f06ee0c6c0f4822d063d0c1e24d830701450cbe52d902682c317ac0b0419f8642067a17fc4f10745099e27680ea83c71afc60b414b8b321a0a08dc24f03ad03ee23184651c6d02ae0558b43168e1acc59440ab85722ca435c86b717c101261978704803b00cc01180491dc6046c0a58fc501563dfc07d85a5003a16447f240fb804600cc7e28fe101f6099c7f240ab804600cc0248ee302963f14166811b012247447f0833309ee43bc39e88270366430c05586c68297008c0198f3708a205ac08dc02300660124771811b02963f4208dc11b004600cc0248ee31fa23cdc4a68fe50ce23f8422c84508237008c01980491dc63f4408d814b9f8a06142c888911fc9046e01180331dc63f4408d81091fc1046e01180330ce2250c7f240498092008c0198f3701ee114207dc0231fc2067432c888b197d012601180331e6e114401980231fa203ec7e282c303c6046c7ed81c10802007c7f282ff1576012473c84ed0982052a17fc0e10aba15a417f8333062a22740a042ff995a084208dc2c300e200cc011871d034a070420085a102363f920f1c0230066026c7f040fb81f60ee20b6c6330b0d05ae1c58b30829728cc82f4049a38e145c26382ff00921fcc16f4033886e052c24c81e305ce13c4019803708e21cac1868bcf002e02b443c908920ca22cc0b58b7f06aa200c08f855d07522f6c0b684ef1d710ea66ed8e110976385a1aac519055f1574401416b815a21f447c85a509e23f7c3c3908102d62ab20f1c03700e6052c278849908e2425c07b8017015a21e445988030b2e047c2ae8f3f0a8e417c92382b90e2503de03990970716264c0e088ff12da061c2d490d90752087c07b414b83c60ff4157814b1dca3f1c166847106a90ff601982af1fba00dc2388feb0db20ff4039838b132607044b681870b521ce40278e14855f11c415743dd8b2a1c9a1eac4ad0b56169c0d6845709990abe01b84ad0b5e1094050803683c700cc0f183d51fba052c15786d9100207e47f343d5806e0a3625681fb06c6428c6ca8dc3059d078e10c803680670a3401b80330932078c2b683a7002e05b408f8eb9059a169423883fb1e7d0e9e03b838b132623fc1d341e3851a0dac01b403388e20a3401b836b03c63f1c0a58ee500663faa0f1c03708e210dc256836303c616841bb8a5b08490dae52f834d063247445f68bd30a32370c84e85690662184c0ad428d86d615b414688591e790a3608f828c86f31684612436b88e20a34461828d006e047c0508f38851b00dc21b826900e60a3400b4355893a3faa1a1c46506471304441431389a200fa05bcaaf016d076e34781da83371a3c0cd416980220e642a881690a8e16b427281f789c20f720b4c56f02d207da17ac41b02b10b5e16485a70b5601540d6426980f61a3420d82690f72135422985a7035a1544243858285a3076424181c30859066e3228559133e43cc498819b0b56251a0e6c46503990a9e3478973054e137410587f70169094e108858504a6208a14ac2d1214d0a361c588af0e3a070418981870b9a0d0a10cc87f05ae0a5411b8d9506d6086211dc64b0d0505664c687b902ab0ebc0938514829b1a3c03d83ed07f20b9457b414b89e213ec772404f88ca188a01bc04f02aa3f3c2388fd90db200dc76f84fb10023f540fc80331f8100de02784711fb205547e7801f029a12642788037212a39d426092210ef621e42ae8f331166047c82f8017057207048e380710816039e02480e6806f13c424c801f02aa013c7e784371c2611945bf886510d21f0c8858b9718ea417c00b82b9038201c428b80e701e614bc01b850d029615c4205414d9fa6026c20440ed8396154c0ac856901531d2c2cf409b887a02a41aa40558aa6285a027c437009e126402a82e709e2026c17084710b2e1cac07682c70ce22d7c2b98fcc81db3bac27e8edc8137015402784f102aa026c0768799069a193c18c8377029a11e477386711fdd05363ef8ee081db15dc1bc828d06460f5417a409b886e))))) (q (q (q (ReplayFast.packedGroup 6 0xe341fc83f707420e9428e8049243a08b413585490cfa083c043882701e61ec44a984128117074c011816503a605f437b808b08ca059c0018043040a047c72b8f570646472c1968f53062e07541e3838d0c621a941fc83f707420e9428e8049243a08b413585570aa619e433e843903b202ac2808ebc82fb074c13d86d702f909ee37b81d38046074c13d83e709fa3ec213dc1d30456008c08f88cd065a3da2133c0232325074e0b381d30a060f9c00085dd08ca000c238840923960cb41998349062e0ddc1c683a1074a1474024822d0aa6083c51c8449010e209c41a855d01e6421c13d814f16fe0ae41338bce8bbb13f4706450383a60f9c7d484fda3960cb418b8377078e0e341d0851d086308b484c43db84c6467c02e41d383a608ac08f847107b610a619688cc87b737ec17a804e83a7059c001811f06fe11c43f68f6307b60bfc2d081d31eb9059e01183ab02ce138423887cf08523e7c7938f97044a380a214c4710dee1f3c0bec11f009e37c20b3c3ab0086008c0b3817d085211dc3c9907d154a3b4c88590a9087a13f2214c023075608ac0cac11f1ed105f60b38471075605f40ca8e0d08133efc0ffc4650809065636b8643085105f623883ab023e0bd40ca41678046059c8c98fa282cf059c3218471058610c47d588bd09761024768843d00b9059e102817d0c86047c1bf832906e60c94238872b0fda10c484c8f6311fa08b4840878703fe059c5278497148905f6016863d02f90f3e36b8e9682fb0c5c18a83c702f90ad636b8fa8854301ac00788af0716173c5a291d105420a1c1e781d684b7106420a8549226a11948538e268087010c06bc02301ad05f61c683f702f9095e319868282fb0e341948502808705f4426804281730d2c2c2404382fa206400783ab02e203bc159825704b60ca40eb8373212a2f3c13185710ad20d2402182b50171174e08f8ed68b9b11c432b427984f23afa1d8c6090bde1e4a13cc11f1da105f6007817d0c7a00b41948325076209e2249c6d71bf50dce5bd8372876306a41f8800f02fa18f4016832510320eac2e4858b04c60d242b8856902b60504002800f05660ad458c83b10925156e36a81ae87bb14fc1ee855a8b9301a4007909689d3423c2a34309823e11da0bec6431032003c1d58205005a0ca40b882b3045a473c185830902fa15142a182f10bd21ab42b482b482fb2ef42e486ad230a12f42748b0d08e2151c2d0817d06320ccc107882720ca430c25180cd182d17261318d99161a236405c45c780fa3c522cfc6d91c7d16661a483188b170d242c2c3890631126e011849a8b03047c7cc45759c96100c737457380260d6a0f9c9170a9a07ca1dbc4c11a9e0edc20945398d1624542be44e588c61392187c2e1061d14d636b8f0a8a4f1b5c81245098dae4072281c3f907422eb227ec02300ba20f47354287853a07fc17e828689df18442f485ec89cb1194714437185720dc224dc4712075035e24d89211a2a035c404422184422bea26bc76f1df113463918f16898b13c480c44af8dbe389a250c6df2031126e68a8809175225ca22cc1c1003e050222ace9517ca391a218c7b5223e319a214d07d182e420c8328c6687af09941eb44218aba358a1f1c6d720550f1636b8ea686d7028c59b83f90f050d661198438868f213402e431f8c92164c2789087218612841f1843e860f137c24187e285f30d241324169804605a2066c6d901990326064831485eb1b641a340498c8e01220e1c6210385068e01181a285331a2c22a41ed8f0207b214bc68b0861025630d8094807b077c01e408d83be0232146c0231d8109463bb88548443447c25241998dae1e4a0bfc08d0039041636b8f12811b164404640d19df637740408efe811b0234068803d020a11640cc822103f2297c167831b0aba094478f8f1b0c3a040c0bf4251869a0c641bb86d9095d08860b581998046042418f417f9c9e2a2c6f4416b9e0e1f1c7864105807a023422c802302fe0b3c0b5855d020a42cc77e417f82d63bea046c03d011a005c5e78023069a370c18c8bed053206dc40d90df21862a940bf80ad02131b6478a408d833200f45e7834d02121d0c6e1831917da0a641bb8d95036e08b486f808d154a1b647274199807a2f3c1a685191b86427418c8bed0ad20a646ca81b721be2a94082838704a2056a0bfc6d91e35041636c8f0281a30344082826f0c8200943cc834d14be0a5c534863306322fb40d4817f0306001c2a2899f08522ef419886af07fe0772082c0d104de1312068c03d00461344082836b1df63c0c0fc80d109e23bfc3628ddc820b00f41b58efc819b1b5c82c40c98a861d6438f403d807a0a340ae8221059e157416384fb173e23440cc837710d20c5c3ee9083172e0c6c06480cd18221b0429382f90bce0f140dd8291060e203c30e81048443164414682cf0aba0882167c34d0632151c0c18518844300f40cc8869172e219486f908909f60a3422c816b182e06dc15c86c104421d8c2104221844240b214cc3c9059e0e32146c03d179e0d3428c831917da15740cc886521be0d648ac81b6822b415c08a8e3884431b643e9417b82da07ba093c02308361a2c17a864109aa000c301893f024e183a01ec49b053208840bd828d093213dc1638663002e164408180231d5207e452f884d20a20c6c71a86290079) (q (ReplayFast.packedGroup 6 0x1f3c0ca862d0942421c3d8804f04b61304713422b834a30242d0890c83e300bc31e80bf005a0c942c583d6817318f405f8023209e02e432583d703ae099400580490d9a1a0411d8747091e186c29889810d5907863988cf9133906567478e57044a373a065c401005d02fe1948382809307c412c838303ad00be024802f0196012400983ab004602fc0ca8fb0817f032c02480130c9200b418d83990a92008c0f080bf1f5e01f42388fb283c3032c011811f04563d42065c049005e0124009864907320eac0e680cb0092004c1d5805d10b2004c0f0421b89de136a0f0c31f1f3d032e024864900260e641d580cb039b004c324868b05d2113c31a81810cd22cda065c049019600be0098649005a0eac151868d11561f6401785d5030219ac53040cb8092004c1d580cb039a047c18f8f56839b047c7b740cb823e022c1158f52817f004c324802d064a0ca41cc85510aaa0c1c1eb81d90352166418885711b8d022e2d286d701810126011808b017e3ca47d180431cd601240658e070016037c7d8883b00ba06ae26081f2819702fc011808b1f460124065805d03f606ac7d781cd04f63ec20e6cf290a9a07844bc41ab895a16841b18377004618f465f8a5b1f65032e05f802301163e8c0218e6b0982032c7d7813907720ccc8e58476819702fc011808b1f46010c73584c11e5201240f98fb1065a0c5c2e783870196075c44c82ae81970a7412c8e76817f022c0248043017e002c8f380df0356032c1ec821b00ba07342318ed7047b1b5c30f40cb9da20ad430f883b00b902fe3218049017e008c06582050b9a264205fc023017e022c0658625008601240e6827b0437017473882631f76130430241cd80ba1b6c131855d088221948548ac916e63942065c08b009218f406581cd00ba0d8c25681fb197e0ddc15785a114b63efa0e6c0cb009202fc021808b039a09ac41390872186086c2788b7e84370e946e641cd9c1a0d0c73840cb809218f405f808b019601741b184ad197e168436b83770d1e01ec0e68a5b1c1d032e36d849904c6157436b90b2817f022c0248e05017e3e9c23580cb04f63ea2065c08b017e012436d86d70196086c02e40cb8932108413140bf8116012431e80bf1f520cb41358317104e208c1bb9087218645148d2805d095a32fc2d090811f5502fe31e86db10b201741b184ad03f61a3c65f85cf06ee168417880bf1f55022e011808b0092032c133823d023e09ec7b4423d8086008c08f8e5b1ed20cb418b8377047a3d940fd82ae847b008c2d2888f10fa23e484081b11ed5088618082c48197010c0118267023e396c36b907d221611c47b58787111e3d941b183790959022e04580490196002c8f380df023e3b1c00c8591244e0bd430f8f6e8197032c045804905d6047c13d80431bf639847b984a5047a08843e68333111a0c54763832509990bae08f8f6104f70cb42df40cb809206ac024863d0116047c175827b06460d8c25681fb0d1e32fc15785a106ee20ac7bb80bf8f0e420447982a3019622cc05f8fec86470c8c1358827210e430c1d28df708f220942668ec2874b130491043239bf60d0c7b7427b808639846e583ab04d6000c41390c3015a09ec347849485d73d84196826b062e209c4118377218645140568f5d036212b41fe8f62855f0a8c73b427b80863ab46e9832d04d60c5c413882306ee421c8a28b8d0aba151c0a985a121023aba135d1cb0666083c108822d03c30ae4065408b8092022c00583d900860124045827b0db606ac135811f03c109ee024808b0016479c08f8ebf0dae187c41d8f5c835718f417b883106520c940b3c1d7070e1662045c0430092022c0b3826b0db6047c0f081ab0db637e4249820c83c301247b6826303c215742f485c50b6212f404a8b7084d7126436d811f04c6157413584c10cb509ae4828e5e82cf022c36d804902ce047c7ae821b80f612b434785cf05e20a8c3218b7103a71aa4267889e82cf126436d82630aba047c6f98f5f18061b5c5fa408b8086012431e808b02ce047c36b907d009e45146fb8363095a32fc1bb85a1210237f20d5c07b0d1e05f636b81cc82cf1b6c24c82630aba047c0b3867b1b95022e024808b0c7a1b6c08f8f5d06c612b40fd868f197e173c1bb85a105e23d8c840878711e60a8c06588b30d5202fe15c82ea8117126436d82af04c501260458049017e3e5c0118f990086002c0be805d01fe3b3c27d82cd093a11c47d0417d81be3e7c793854d00463e6473484c1083221748859220817f022c0118165017e022c024800b023e3d4c07f8ebd09f60b3424e84711eb102fe05f804301161e241f540bf8dee022e02480df0016008c04580bf02fa017407f8ed3004611dc3c9417d80463e8c06f8fb11e5215340218e6b098210643d884770c5902fe02480df011602fc005817d00ba03fc76c8185117a11c425d8fbe82fb012406f8043011602fc7388fa909321304131855d0ef502fe024808b017e05e402e800b01fe05f436b87930c46118c76b417d81320a3c10d416789821dea05fc0df00160ad405f805d01fe1e4c76840bf83be12645f380df00160f6c84385928157075c13280be8117012406f811f08e20bd4236408788e23daa024c0430046074c0458e691f323e5c7018465009225547cf404988ca010c10291cb065a06ac1998317078e) (ReplayFast.packedGroup 6 0x192c3a28153150215742b78567066607643658847081e210a103c471040e088436c8f708443047c1a3421588e2092436c8eae840f1b6471c41cf982e41948308aa521be081a0c2c11f0ed1019e017803280b7016c0338185042a1e4c0e7421580b6019c0c281cf0d1600bc00e86ff042a0b8c36c88ba842b157c1b241cf84de081434586ff1da20dfc0e785c32109079e86f80cc839f1b642c88f0c830b019c02d8126820b164408440cd846a19fc28d406780b6033403390351e0e061445e84bb0b224102033c067030a05e4448849a80cf3c14137820508e23c3417082e70b861cac2788066819b016c06681050f2600bc00e870d0636073c22886d90dae164482941cf8582429404182911ba2184c1e24105820a073c72484511e2600bc00e8ec1184e024c8848de104ea19cc47541cf805e071e384801c820b04140f38108819b016c066846c8367137c4a040cd836611440df86090b2203320dfc5910b6506ce017801d0db21b5c0d986090e1a0b0418d90a5037e184c0f38e38837f08fc75641b38366079c2b68f1a836716447904149803e2fb418c814916c6071c1c641ab8c96073a0a2c15b028903c61ab8bdf077a0d5c5ef801f03820e7c337405b80b611c407881ab013622ec36c846c835b01d40d685a710e906ae0d581b3212a06fc81d84751c5d06fe01781b3212a06ac10a8017037e0bfc2f9421583661eac84a8069104a007c0e080e10aba15c42b4815b03b212a40858333098e0d8417641bf9c6641041198214836700bc0d98f5b20761b643c3811f0586005c3fd822a836708840d540f1883609bc879899f0bd20eec32282dd0ab2184c10281b3037e16c4098861903da23645b585cb104a1bf40ad850f13360e340eb83190d5a04f417d80f0837f19142ac87ab0ad206e62f482d0836743cc4cf85e90c8a15642da86570afe313431a8697085e160c2c684c682d71b6475440c58db23f9202dc47100b606bc236405b80b611c412c802f018a09bc0dc844d0666068c69981610dde08cc0df405b88e2016c0d5816b212a06bc110877f1d3505ae0d5816b035e0b0c62181b2835f1b640d741ab805e09bc0d5405b88e2016c017801704de11341998d33023e0bd212dc6d70db2414a02dc71d00b5058636b859e80b7027c038801f034a07040b085a901c214fc2b481d90386016c2c14259805e0072110c24902f23a7210ac2b1057a0ed20f8c55d07d105ae717816b012506ce0bc8e30835700dc7ed4199933e43cc2ac802f040a090466184830efa14ea0cac3330961062636b8e6082d71b5c81c415d88ba14f20a7c4f310de220446a88da82731a344ac40d58df21a1a065c325109e0c52051c8af014502e6321832504421752051c2a1106215942e780578716474447f83d080932aac0ad859b0869010e32484d5014610d46ac85248083472c1968317078e2094132402f808600bc05f80410b0e0e2c4c9856523a21a3c47f832d036606a419981d7053a364415c821f080208448328c17019a16cc27b873c808300bc05f8043019602e40658057005e010c0118041202e408474884c101aa0eac8e580df065a0ccc712831702720e24024902281ab008c06580570082405c81080431d2213047a881f3204901060178041065a0c5c1c48377104a09942188e76808300bc0208643017e002c01683250b1602ae32180aa8083190c01780bf0086008c0ae84010082412c82986d9058619c43c3822b1e25010620080230dae053c613862d223e1ec48618041209a3c3c60482ad03490106011883d191e322c6e88ea901aa1e1c020415d804640d471790390dae10040cc8f0500e2007c0d281c101c216842d685a905e215a439881d900b6070c0ae90370d962f220aecc7906e2432a0a7c02308ce08543c987b1078a1b5c066883d2071051600f8c0903822822065c649002600bc05f804307322d3c2aa81450195015e02b8649002600bc05f804307322d3c2aa814f028b12140a2811c829f015c065c013005e02fc021864907322d3c0168aab0c92004c0168325073215540a2811d09be14940658264828b004c324802d064a0e642a885550a7e15c42b581d90712137c1328524819706a41a4814480af00bc05f804300ae02e62d780790a8a07545a781890b5e15142a380790046026c09e91cb09d22a6c46c85150969015e05c802f0086008c102815d019606541d5839d2396037c323832d00060ccc18b814f02d6139432b850b22821a6473b822d17ba083c2248057104e447c2ae90870f62430c2528455076e40a20a7d01f2032165c14a85530aba151c0c1814e832b008c819901d20563a5c260872b0b2e13c43bd878715362a8c2ae850d15121b4c5f7415d885205720b5c32d005e0c5c1c483ab00932094024833882bb032c02180b902ba05ac066846c82d71b7c3c486ee82bb05e481f40fb864a1ad205cc02f00461b6c0ca80b90db6010c07d80cb0f9e057425040fb8172032c0b586d701f505ae12c86db005e02fc02183b102d611ec604415d8c46118c7aa8e95035640a207dc02f02ba010c31687930f62430c07d800b0806188c23181f081f718b486187b1009e188c23180fb107a375212cc6db0ab507c62ba883d1e2d02e636d802f004602e40cac5af00f2151427481d51536236425a809b0a2902e636d802f008602e40f8800b07ce))) (q (ReplayFast.packedGroup 6 0xec00e80970b66042407880931bb90426017801d01263782078c0970b6600bc00e80931bd2028436f8de2812f00bc00e8023000e034431c8097012641f43168de11bd2442c5cb878701e2377c3d48623045a11740508007004637846f180ad09e2005c35d816d075103c60118de1033603c46f1409780460344017801d0212025c1198693019e1b6478640cfa1e6066c2ae80cf0636185c0f48333102a47448448bc70261033e4c9895e812f1b646f44007812e033c13d816f0b22001c0b981750b6505ce017801d01262a940f38de4800f05cc2c880cf04f600bc00e80970c26001c2d98aa521be09d40668ec482e705bc067827b005e007404b823516723b1430983a70ba505be067827b005e007401d80d11dfe3af4003823502271b5c11c40cf82fe05cc0678653069e2a02067c17f012e004c324802d06360e642a48105000e008c089834d019d044e2e38f10819f05fc04b80130c9200b41cc831904e2085c55585490636008c08280070b662a9408980cf08ba178422784bd1e2e05bc358411382fe025c0098649005a0e6455585490636008c08280070b662a9460b9089019e07340b7843e819f224c4288de90b7a15743fe4097812e09ec0bf8271020a001c0cc81bf062a0c645f682170446298c06785b3009e283c2a68dd6819f033c08983cd048d088e04b827b037e0c640bf8271062a085c0cc81050502377a0dfc097069a09ea0ccc09704f6041400380231e0a3c440cc8333069e168c78a4199820a001c0bf827100460c5418c821706363784760854d0606250c78a410582fe034415d91ca812f008c017801d012e3c4411a81050f51025e04b802f003a06fc7848235033209e40dfc097061a00bc00e88e91571025e01d8023012e3bea0ccc02f003a4744271899282eb008c879899f033617a409d856702f616c412281308277114432290f30776156462685b5174a47441c58b2281a3008c0da827b005e00ec00e8efb0276025c309855921e619142ae80d0827706d413d802300763bec0cc8ef902763af42c88f030e2205d408f8ece833306d413d802f003a00ec30981991bba11d4781413b836a09ec01d813b0dbe3bf20dac95d02fd04ee01d86d908e23c0a04bc02f003a00ec77c88e91dfd001e04b81b5005e004c77a8025037e3b640038b931e31001e04b81b5005e3bd40df8ed9093204ec0098025000e192413880e3069a00b41678049213a23dc18c41bf823e3b1a0dac17f1dea3b1c08f803b1db20e9c780413b9032025a071c02d04e2038c1258d95092e0b5204bc09700463c4a04bc1bf086e3c2c14b802f1dea009404b8c270f6a06d4125870f00163c740038463141e15242a18569091a04ec4038223051e0ae413f82771e0106d614a8de6812f06d43298096852f05fc77a8f0b052e00ec780429782fe3bd400e82971e32024c1fa8de7156e393214bc68f1d8e047c37f8ed8852b16cc02742818a6a3c242de855d059e2f3c28c427b85021a2c37f827a85033bcc0118ef10b221f1c77b417786ee0c5c18c831b06661bb43ad851e819f09c41ca834f14ba05dc1ce8319067a033c0894097872e025a13dcecd023e3aea135c48706d509a603d833b0d3e16e2087c005021e0502133c50702fd055e0c28b830b9e09c448f414787de006419f8157028e2d040a040b983fa39dc05c415f80f616740af83d303f6072c925806484b313542a88582849300343de84b30fc908fe00c856906f908de19f8dc08417082c11b82a5043e0cea105d05505020e4a104c0190ad2050a0e7c35304c9068602e8195823e3d1a0c4c1a11f11061610c817e82f33d140b0c11f1f19055608f8f92825b12e45d384b6820f321c2ac8543133e15a42198583090619a429d877d014d03c6843919f21e5037603d898d0f72106c1348154816b3d1424a8dee815f082c14b84dd12e634542e580b5054e041c06e40838cc2154c10440678dae3f5a01dc0230075016e3c58ec0807711b401d805b04b200bc03380f10b220424160870d063642940418743109a02ba078d09508e20c7404140af815e005a041c6d91c69019e033859102120eb40b5406780ce026c2388083015f047c36c8f6a81071b647d9406788e205ac08186d9209900ee03381cf00b6019c0bc80af00761a4c07885390b220584386831b0656020c1b9828f0db201bc0968009109505863a18dd7023e3762078c07f212a026c34988e901e20b8c36c812d9c1e047c6fe40f18ed2047c705403b8076119c41381bf005e09bc84a809b089a0ccc107823301e100ee0ba803b005e09bc22683330dae1b6416182111046420c39a85911f7d00ee017826f089a0ccc3d887cb212a00bc078823308ca291c01d8447082a16ec370812c81e303c40b040af80b6019c0bc80af030a09244748189104e119c72586d9032a393a0c4c17511d208fc2c881891ca239042828e6282eb1ec484380790b5e151c2a2855d0a9205d211fce5f023e14e473742159072206c4734195832a41820c2c0af11d21a4c04d8249030a062436c81b11cc5062608f86d9036239ca0c2c1851cdd02be05782490b221bba057c075005e10341378189015e209c04d8ce1089902be84380af023e11c43a8418984920622057c5af0a8e13a42ae88d9015d05e60338179039d081e35786330d0905e60bc806700b6085434982068457) (q (ReplayFast.packedGroup 6 0x1e62ac85450a8617a42b9861305ba0e542bf841b04ce16c201cc33306320c542b980390c9e01e201cc33306320ddc18a832717da15642a285430aba15cc30983bb05ba008c04c80d30ad2106c44e80b31336050422e84830f7e060c851897b0a76005c10f8b6b003a24ac22080f310ca21a43e19145007208cc7a6808f0db2045a069c0231e8a00ec0838f50808f15642a1855d0ae6114416e8023008e3cdc72d80d31ece089c7a280990466083c6568f6a81a73cdc422881520ca2bec7a2839502fe3dac10c86d90e123d42023c5590a8a150c2f4855d0ae6184c322873f0ad2011c2bf81d90836137c2da858304ce11740a8801d089202047a440478ab215142a185e905ba15a4309882502b6266c2ae857308a20d6c1dd86450046089c20d80b308ba107c0848677090619b429d85a9012a07b400b87050d5a321c00e850d0c2a011c22080eb10d2001c8858457011e0d6472e40b38ab215142a186450a2502662b986130c8a09043a281088113013c70c4079825e05fa035cd91115e0d7434140579f1a05f4700402786f6009a014c0ad218a178a013cf9301f201e47e580272002015c7fc80291d16213470f8471202a229c1e181f504f613c404d818a805300a413d847100e2007c03582b90f5a03cc02b8ff900f23f2c14888a7184e2cd43eb837701120644234406b80ae3fe403c8fcb052209cc13b88a720e100a602b8ff900f23f2c14882c7078609cc80a402780f23f2c02b8ff9013209ec16380270052023c0358e8b0a461ed43d28c2680d709ec80384fb00ae3fe403580e510d21f1421f4029804e401c02b8ff9013209ec03c8fcb05b2387c07a89351d15009e04c827b00f23f2c02b8ff9004e097c53488a700523a2a04cc0f900ae3fe438e809f0132034c04740998382007c2cb81a50a7e038203cc07904f602cc009809881674004059808f00f209ec7a5811f01363e4a059c023200e02cc005800f1c3e0d0c74540b380f209ec04ccf4b023e471c7c9407980ae3fe403c808f01660ddc33880988167008c80380571ff2028e44482bd11a101e6011900709f6015c7fc80d3200201e464187b3106a405484488b308f22f9421f849f1c3e404422e86c30c7a097411d407980ae3fe41bb837f1f2601e42d784e915b602ca02bc37b1f26015c07b83a681332f7c80a405780ae03f474580a30132387a051d00101e2023c0118343200d0266051809881f3008c8034057802619247a5802d065203f40aa80130c9201dc1c58565050e015a078c68f0dfe0262069c0d31d16114c04c40d38046401c03f837b1f2601e42d780b3013604a413d80f9202902ce1bb818c81330dec7c9403f824e106c34584d5126201d401f8163075e07641358258812f3d2408f8f90811f025c7e38099011d025e04b818b1ffd025e0598fc71e8e025c31981a10b0e03c47fb40b39e8e034c05940979e8e07bc7fb80f11f8e206404b40f18c82008c80280f102de136400885fd09ce403422e86d7122e305c86f9089023e46ac21f844100ba0a3c27d855d233609ec085811c81a71c5440c81728133034c04b8ff701323ffc0098203034102660698e87013204e480640d390323ffc04c8c9d20190266011900501a6026465d82a302e504e603f81730ae63ffc31e868d02720a8c80780990db205d4568900482e7025c7fb40f182e640347438f470822437c0788aa482e705cc7ff816f8c82008c80285590c263d1c70d85430a8a1574040811f201601743d5816f201e15a427f81b904f505ce04b818b1f8d025e0478023200a025c0ca8fff201a037c0b94195812e06547ff40978c7a3d1c00987bd073200b40658555219e0c1c19483d7023e076402e85ad0712025a0cac023200a09bc0b9809905ee0a3c15581dd01e22cd41bb85988317008c8028471201e1b640c5820d2015062e0ba8f470442062c31c8f471d0e047c02e87091fee05b4458418ba01a03c48068f4710e61d048068f470a9a475c20b845f148e106419081e90bb20bbc14784bd0a9a241c805835f048620bc44281970eea170426486370522333c3574175809e386a0b9ce1b08ca05bc202900e81a7386c7a380f10449023e069808f201a0cb41d583570016403c70d8fff004607fc802408f9ffe402c0118471200a403c43684630f62023a069d00b00260eac806864908e2034a078c6d501e105be0ca840100b9034e01680d3201d03c6238900e81d313ec27b900481a30d040eb4097838a062a003c59101e203442d98007012e041413d8023007603a436f8efa81d303a407880d10b66008c36f8f05051a047c0bd8ed281d303c424c80d10b66001c04b810504f600bc011907d22160fd4074816d002e05bc0568e4882df2adc04b40f1800e025c082827b007603c43a18ab71df903c60038097020a09ec017803b02de3bf4074816d01e105be00380d1012e041413d803b0d161bfc0af83e11d9d057e31b868b0c6a0d8c256815f10561b2c26780a6820b1c3c0bf40d1800e18e40688105012e1a340b7836303f60534057815f09161b2c26786870d561d3413e826882df0344643816d012e037c078c0170046047c7608ec90f8e3b0a04bc0f1012e09ea095c41b026104262ac90f3133e120c26940f1800e008c0bf8271020a193c126869b0c7a052c0f087eb039614dc2478d6b039e04aa04bc023005e) (ReplayFast.packedGroup 6 0x9547b888ff0f0e20841bb876d066e284202fc0b9005e007436b862308be1ea4118822f154a42a42a5907d228a033c25683630b420ddc840877118461e743bb87790f1e1e3442a8cf305c633ea015c0b9005e007401586d7026100ae01580b9005e024c00e402b810e1b6405c802f003a08cc0158117019e081402f8f5f1ec22e447b187af12661d140a9864b0bf207c4540405f817200bc00e84650172182c02f4117817200bc00e80230072045c006812105ea41f48858b97026237d409c80f71bd602b406e8df68263024c05c4121804600e406780dd10f63db47b388591ee5045e01c80b900460484098802b23ce1f9425e811710f604ea08bc117049104ee17a907d22162e5c09d83e521ce3b0a09dc6911ee212ec7b24131824200e405c802f003a04c443d82f4826302e431d802320fa2e5c30381311266024c09ccdfd1bea12ec6eb413181721a3c04981311bad048601c80b9019e00bc00e8f730dae2a9460b90df20ca0484039910d1bf21a345094121819e00e40908ec4826300e40118df51bf608f46fb408780461b6404340cf826202e4017801d046a033c30b831b041e447c18a802302721b641a88f6a82730c6c18a84a5027200e436c83511ec504e618d831506a20bd2067c13100461b640438131017200bc00e8333046a10740f49109084e0b3400380730db21b5c2528139019e11c47b141398cb20bd47b080c9221a157430e8dfa826302e4093c02f12ea0072090c0b9005e08147b982cd0dae43d4203907d02a20ccc3ee910b172e02147b6814d0122051c8ee4091817208140484085859a13dc04286c118ea179c1df81bb0242203207ec7a7079a31f42a340b98172049c5c1834d1b3a03f2093c18501731a3401180b90b0e05e2075d1df0bee2f6205cc30d024e009c01c80b9011e03ac0988f8b01be327470083431ccd04c601c82010172023c27880df015a21e408f908916fe37ba075c0b9002e023c05690c3023e11c407541298f0e1aea093c6d701720262085d0951d1903ae3888f4c8173055c03d868f0172167429c85a101d60d8c1bb8a5b08e23e52075c11f017214e41ea8bcf06c60ddc0ab868f00f616742d08dc90255034601f8384817304a407581570172009c36b868f003a342418d810b12662644093829f054a0d8c1c380d10629042e0948157004e1b5c08580b9003a342445188f90262295457284bd0b4241fc37488c90ee104c60948157004e1b5c6139109017200748d581310a4216841b18377025504c625384ac825f133c365893d13f104a60ab802702161b5c14780f9097a133c83f85490a8615142b487d481f303e4290412780f61a3c14582c901f220ac0e940f994aa01ec347828908960a2a075c157007e02e403d80270dae042c09485430a9241fc25e8a550c6e008c50787a1022e03e4093924b0c4203ac1a28c2722121a3c44f8515025e221c104892e825f1684013837710561ab414791ab0257296c7a64129822e15a407c41278c3213a208bc5ab15f22b9207cc0eb02ae01ec01386d7184e442405c8875035a23142d085a707a600740a68a550a5a1e0c27686ad051e46ac07c8f4c81d718dc317803f00f61a3c2ce821b0fd203ac2bb872e81d7169c317862101d5042e0ab803f1e86055c34786ff057d02d636b81f3016a18b205cc07b0d1e0a8c14582890c8607ec05c410989822204431883281c7002c07140438026010a074c63707ad036607480d8820f184411f40dd80460372008c01103ed02ee017808e807b02ec01e4105a12a041207ec0fb02cd03e624e8c6d14b503d61cf81e481e742540bc8471003e070480480e1046e15742b482831acd03c65de82f10a8903ae1ee866081cb008c7e240d3804205fa062ce1d00fa388205ec6af0d5214cc56e40b3805e0cc2040c0231e8a00e4040802681331b7c0474081807e023c2388f4d0daa1b7a03cc6330f3100e603c803903b605ec04c403980f200e420d813a80f315cc30980790836099c04c4079807201e418d85590a8615742b986130046020420d80bd0166067205ec41b0132020403c83270656114430985590a86231c0038569028902ce047803b06a9020620d85590046012c0408099807215642a285430bd2184c01185b5026216c42a0824481031cfc2ac854508a201e41958c050776150c0408b230631020601c85590a861914626877500f20c9c18d85450b4215cc228861305ba008c1bb83110306359c0e5842d097a011c3b888fb2186128a023c6d9018a05ac05e9026807315642a28079063616842a185730c8a008c11380390396163c21686fd097a106c095869d003a05ec343822d008e012c27a84a28097023c01d9020808f01e42ac854508a20cac60283bb0072072c32285430b1e1bf4095883f0f7e10b434e868705fa17a4011841b0c42143416e835b009603ac003822d044e1574463821d011d00e601c8079064e15642a285730c260b740ad841b008e0c640a081830379011e03c85590a86151420d803908a20cac602857307760c4409e8187037900e603c831b0072011a03cc5590a8a150c32287050e060c5404a858f0ff20da439081b30ea5011e2ac8613004637d420d85971bed00e62b985590a86011c01c8079013200742b9861302a215642a1855d0c8a02047a4803b019e3d5204cc0231e6e3d1404986d90bad)))) (q (q (ReplayFast.packedGroup 6 0x7c054802320121b641fa401f8046402400a8ff5003e19c413d863700e2004c0c98399060e1ef42aa893703b101c60119009002a3fd40728071009619c413d807301e600e47428027033e3d12038c02320121b6400a8ff50d161bfc7c6837f0e12179474280f304f5007e0119009003e0394038868b0dfe05e2038c023002a3fd436c87091d0a03cc003854f0095007e01190090db200547fa8657177602ec2a7882d04f63e3403880230b92007c05c82f31ff903b61e18e3281cf015402240db8b421672067c015004638947a890250466044a05ec643017a3fb41858170814b0b4c6ca409ba4161f8202bc00301cd011605285a1019e15a42bd868b00ea026c00f8015004611c40e58045029200fc92581e106660d3400e814301b6009c45380ed0e1203dc7338f8b212a015a07bc37f023e04aa076c0150311036e01185430a92005401d80350f9e18b46138c170f62447c91180db1f323e5c7cf8fa11e4e344c1078c3f082e21cc0cb839114b6158411782310596117c1c7825081b7008c00a803b02ca005401d87cf182e488c613911f20fa45145cb862d06ea00d42a1854900ea083c61f88b5045a08bc11880db023e3d3c66f8f591eae17fc83f876b05960e442b0845f09861cda06dc075002a1c643b7868720fe1b0c25e84b709da036c03281291c59029623880cf0ad203b42d380cf0c8610f4009800b0ad21a2c03a8015130201140a481f9069209943578fed094e029436682df125503b600a80ed069a0522076c0230d16195c92b40e185a60b6c0eb40dd8ca62eea067c5ab0359008601091c4819b1eac02a8517178a04d432e40b980460fd474240af979a15c407040ad80761b642bc901a81530054011901700763ff2043c0150046012c2388f51204e3f447fa86d901260fd471280871d2101b600a806d0db21e42050c015009e187c1fa8e19000e4254740408b8db240c2042cfc300763f3a03bc0150046023c025803b0dce3f4a039c015004603947fa80f31ffa040c742402b802a008c047819d007640644749028802b005405c802f09320c3400b811f005501ae3ae8f1e80b72d743ab8b5e802b005404580b9005e00cc02d80b9005e047c042405b80b60c340358f6f017200bc0de406b8172022c03b8c272212033460b88b300d611c482b80730976001a039cf6d017200bc03980a1023e0e2c00b406b80ee305c45980b90072022c017802b08e201ac82084bb000e03dc0de406b805601dc05c808b005e1ea4311822d08ba01ac0de40a1862e23fc18d832b043e30ec684406b82da0e2c4c991d111fe0c6c1958d09051e01aa03bc02b08e200e404580b9005e1b6482088e90d26415c71c8ab701da047c00b838b00ee264c8e887ab031a0cac1a485ad031e1efc0ec81330229024684a8006811702e40178023002a3d9404585870379022e011826f198d021e08f8083909a005a03dc2cd07f60af41f94015817200bc00e801500f6082c0ea804503590056011801506c6321c31f8087017208140a6807b0d1e07540418657104a09a413e86ab118a492c0e585690aa602a2041c3630c7e01ec34787af010609a4267827d0d55005605c8205004602bc03d868f01222efc0158159002a022c2568363000e2f3c0af85a106ee42f40508309017202b44748471035d02b608f86d71f75028605c8aa5184e41f408f90df2152447c42491451f763e9c7378d2d21de3ebc3b9827523562b240cb854b03e60f043c6822f04620a4c22f879481170f6400a4087810e133c295408780f61a3c05c8205025a227c35086cd20aa0e4c1c382e4802b021c05c8205029a024401180b9040a02bc03d868f005e07ec25680dd08e2264400a8657244e04bc1e981cb0ad2150c3ff8595067e1a1c1ae8268810f02e40118091040a053401580af00f600bc3208015244e11c408f8087062a1ffc18d855d0ad2111452a80f909da0a3c0f5881521be4224552844308ed021e05c84ad05e2489c03d8b1d0c820ccc0e8833f026e04fc13481d706ba2a2415c82fb0d5a084425e882720ca1ec460b847f0e2d0116925833f0ad2011202fc64b06821d24540402b8056008c067805f1ece21ec7b5405f8056017c02d80cf010e3db47b781b11ee1021e34680b9005e021c015805f022e161c00b80ad100621dc33285970aba42a4230845f0a92098c2a384190aae16c425f85db179a372467f8cfb0ac5021e0158117019e3d7c43d8f628057017c02d802b022e008c36c808701163d6a043c6d90046021c6fa8f6507ea2adc72d40878db241f45cb80b90976001c0438f6f104a1332043c0b920fa442c01780ad010b0c3400b405f8142016c02f80b9005e12b40158085024a3dda042c68f12b237f4412836307020e1c34786390b56075c07683d30da209a413e80850a521aaa042c8c514a9017e06784711ee9016e01581170046033c36b805f1ece3d6c02d8f65004641f48a284ad06c616841bb908105c63daa02dc0230172305c832907d172e442c3ee83f51cb6016c04290ee80bf1b5c08b805f010e022e36f8f5c810f045c0678f5f0dae41f48a284ad06c616841bb8c1f210232fc7b1405f817200bc00e86d70c46117c3d48231045e2a94854854b00be02e401786d7182e422483e91450db6045c067868d0b0e098c00b855d01161f4c2218f6d19e233b400384f910f6) (q (ReplayFast.packedGroup 6 0x1c30f893b09f6078a02dc319035600bc0078015006e0ddc18a831b0f523424049822f00b638b484a8009000e015c30f902c80b741f48a286db00fe1e1c52d876d073610ec265401f80320c6400a801f00b614240d5807b8db2407a02dc01500b601b623887ce80b70c6407e802f001e005401b8205004606ac3498051212a0024003805705c20b9c02e8315001e0b3427d8597177a016a02ec6d92059015e011868b00de137468a81c9025a14bc05840518db238b200fc015003d00d67ce81c92051006600a8019006a007e00f808a806b005400c800f006a072436f9028806b005400c8b2a803f15dc064401986320ddc18a831b17da003c0178205002a00d401b801f00a20e3431883b300ba01b43d48d090126188c83e822f0462118422f8b97228a0064149805700ca0b8c39440578f3a1fd43ce878721021db435d85b709f2215200cc1a9001e00546e78e9305c63a6425d80070032266c02b80fe80db0054036807787c60b8c3e7406d863206ac36c8065802a1f6a02ec051005e005400f83190932005c025805d035601b41f5405d801e00543c483ce80a300bc007801517da0c5402e805106620db402f87cf0c3e1164003405180ba0c641c48bed062a007c0e4805110be003c3d587970d9a019422e81cb09161f2421240658f5607242068637001e1a0c34386330df21bd43538545097a13ac07581c3000d017618c838917da0c5400f81c900a2217c007801506ee01740d58797205a1b3436c8a5b0c46168422e80d50a89017600a81c91ea60c641c48bed062a007c028885f005e003c31b80f106620f8c81583ff06de188c0f982b708ba12f41034051805e081403b802f001e005401b80511b9e395c278847c80a31e240074047805e003c00a80370c6e0c6c6848623051e117412b85d4803f00bc00a801f089a00e449c401f805e003c00a8037062a081401181c9003e011c00382e705c2014400784f3002a165c16686011556433c52089f30466048c6f84051805e00dc74983591c4d011e00f8bed062a011c01c80b306da1162025c6df001d011e0178472803f0c641c481c9002a2fb418a800f10be007c01c81ab0f2e406480f86cd0b2e01ec37c80070d0e471c0288458803f0c641c48bed10be0724017800f002a0c5419883ff06da017c3e7801f013e128200fc00f002a001c00f861f2031007e242804a801f0054011800f005e00ec7e8801f00ba0c545f68047202e00e404380b3019e1134116823507fe0db4242809f2046012e08c848900c9011e02e8319062a0c6c007803b005e008c00a801f1d22081405e9023008e0fd402581c909c1011e1bb80150046149c0d58046817b017418c8377062a0c6c007803b005e008c00a8fd1003e08d44898471008d0176007803b0046005402e86d90dd50176007802f0046005401d8fd100ba408c199851a817301d4022859c810f003c01d802f004600547e88039204a044c7a8405d86660d44007803b0046005431b801f1d2200bc7e8902700ba1b64410871106ee2a9404984070aba1ec4861831721be389400385430a8e0c6c0f58549177a16841478087202e027c27040879a9e10646638cb6803f003c0178023002a00ec7e8801f010e0ccc1e3834b062e409c18d86d9088e305c7129065212a02a68778006810f008c007803b002a3d4400f85850b01007e007803b002a007c0178205007202a405c8bed06320e340e480868173003c0178023002a00ec7e88205003e0ccc05c831711fe098418d82a9088e389484a81110eaa185c811822d0d9a0c3a05cc33306ee11c402ec00f0076008c00a902701e60af4410401f801e008c00a803b1ea2008c00a800f007600bc7e885270126389408f884d1f31003e00f805d001e2a2c05c87a304cd003e00f805d001e02960bf909500f1016602c882b062d01e6069801504d9003e007805d003e257406b8078801f007c02e8499014a25743d1800f056603bc1f6848101e202f2052c01f02fe034c05f801f00ba05fc84a80a501a60372079c01500460cba06ec01514be0d3402a882506560c641e58d66814b007c00a845b01ba007a02ec01f14be007c0fc801f00ba0d345f6405d8636007c072805d0932250c00a8023014a00e44ae8017003a03cc11681e9122644240b58109202e0dfc02340f3836a0c9c0708d94814b0054079916b01ee05fc05282b681ef00548b5827104ca45c41e48d9481e703c402e849901ce02f63cc86430c66299435786a911b2060405e84e881cf1e640788a6507fe0cc2072c0bb01bb05fc06980bf8172297c1a68507038236b45f6811a817702e43218271017e2574132824703ae07f46ca879901e20c0491740b9871245c202ec02300ba072475180b91fc2257403cc0790046412c321869b1756412412d904d11461ccc45288f9013a05dc15e90808173008c046829b209a1b6405d405d802a008c05c8f9900ba39ac06e817f1efe0a6c2558fb281bb1a2c011864301ba2574071869b1e5200fc12d8fb11c0e3ebc7d1854d162902e601180b90b1102ee01180150e12408205cc0b900e600745e7864304e2038c1a680252422146205cc08d00e701d40ea81ad00e31a2c03a80e70b39007e0118f45003e008c2008160803f008c0388f45003e02ec34586ff02c1007e0118071201200547fa867104f6007c2e48e84803f) (ReplayFast.packedGroup 6 0x740178bcf0c46117407d81e10066000c002802d065203a41a4899b021e056c12e80608067003401d86370d1618d432780270392008c2ce812f07a604b408384bd016900be34580b8803f003401d86370d1618d432781c9004601bc4b984dd025e169c02c812d009a425414785e31c01006e006803b03921a2c0078e8d1cce14143c3837f000e308c03a80da8033003400d868b0392007c01780331d6639bc00c837f02fe01d406d8a5a8067072406b80a4805f007c00d800d0076003c744804f0e86387200fc01b0392003401d8097001e013c00d800d001e1c24019807300c6001c1e18e3c8037003401d800f0036023c82b804f1c6e007c38480631fcd007e006800f0786134200dc00d0076003c1fa801b1d12013c30f80911c39006e1fa800d001e006c019817f01a600f4027806b05fe02fc00b401b80321e8c15980ef07da0fc40788a650f310066321800f1d62397c07182251ba9003600680450032006c031817e8037007c00c801b017d007e00c8047069a0044211807503aa06b2008d095002a018c1a6879914be2fb41278149056e15c453280e70df6025433a400d802a011c00889432062250c00a8f59005e003c4a18019001a0054106801f036a425402f811f00ba07247d04011802a004401a4047802200540238035008e18dc0178019001e00544a1864f020a18d474c868b0f1240b2023c1f9008b1b640178011001e0054050808f03920622017c00d002200547f981f9001a00540088ff31286407c3c3807b003200bc31f80df036a007483e8aa5228a437c142832b064e03840db402f802a406c3c3901d0a3e1ccc199809d062a157418d83670a850066022802f1286006400680151c46407c02381f92035011e00a87870db6007c007851f0d8a16f419984fb0aba05240034045801e0054017894300321b6c00f804f114638b446e8787008a1394714809b141d01160fc802f80321b6c00f800d0022003c00a80891fe5006600880150032386401786d9006b11c47fd402f801e0054008800d009e3fca00cc019005705fc283807880330034007801512ba407400f804f1c5500360078015007219040068019006e02ec071802b1eae047c7cf402b8072190400c8943001a003c00a803704e2004c01a83990a9200b418d803f003e00bc01540358c9e093434d84810d2a052a017c07d1c5a1444816402b801a003c00a8019006e02ec595400d83be00e400a800d003200fc0158f57023e099c00b402b8072007c5528853003200fc4a1800d001e005436f8e27205a12440fc9028803300e400f8011001e00fc04c400d83be00e400880150532003400c8403089a005c08f834d1e81006601c8011001e02340038027047a023a008c011024e004400a8019003e00e436c802b08e2407a015c659001e00bc102802311d2118c212819d0b42431a00fc01500d90066008802f001e005400c801f0a1223a4033401f803e005400c83cf0022003c01785fd08ba00dc11a83de803f005400c83cf002219640178205001e008c0ce83e311d2068c2844019802219640178205001e005401180390032067401588e9039224e200cc0390022003c0178015093200dc4748235098a2444300908723ca135a008c00f005e0054008833300323f5400f803920361a4c7148035008a3a5438c8009000e015c16690ef119e40a2022c0150072406c0078789008900d600a80110032007c01c901b006a0fd4022d0291eaa07245894035802a00bc00880191faa007c007803920361a4c38c80071eaa187c08f8034803f004400c8015008e40c481786d7066600bc61f8fd50126101c41080070aba1c642a380452052007c1fa80ac808f0d440084019802a011c00c83510f9d006600c8047002a00e4028805f00b6017202fc00f002a1b6474c8789203d016e36c81c900c901460078153045602542ab8cc28033011c017800f002a00dc31b8333040a008c00c909500d2014402f834b12660aa402d86d71c5600e40a9822b0bf2159c68c405b805e003c00a803700a208cc22389110636421c18b805b00ee01fc043850909ce05a405b40878c56003a03fc637001e186426c919f1511016e00785d10455014600780150f9e014401c869300f50066023802f001e005401b8333000e016c03f87cf00a200e4349801880b7011c199835100b501fe0078015059a43bc27d911f04a6053c03b405b8012001c007801500ae0174061814e808f0ccc0078c3f008e0ae460b9089005e005403f8073010e005c08f805a810f008c04386210c22143428b4087801e0334544855d212501fe60b90650151011e007802f002a00dc01f801f859a001c0078093002a011c00f805b8dbe3d4a023c00f002a12ba00fc02f013e06f200cd0ef09f60b344118253172e12ec80f4011805e003c00a8019003e00e432084d90bfa113422e80470ce605a400887cf08420472023c019003e068c01c807f001e00bc00a8fd5205e40a436b80930c3e1c64003401f803201fc007802f002a007c0238fd50f52024c3cd8719000e187c3a19028808f01fc007802f002a18dc01b805b012641f460b8b97008e135c25d80c70c96407a023c00f20fa2e5c0178015006e024c18a8bed01e20c6407e863706361ea4684822d051e011c02686c3010e425471390b309e2157435d87c10451021e0078205002a))) (q (ReplayFast.packedGroup 5 0x3401d8003003a023c007800701b2053c3da800902061d9430f86d91c423a3402980828013003401d808f000a00e4338900280070024006803b0002023c002800f01be0eac8e5832d193a0e7473b8003062e0ddc057800b0146001a005c3c7002a0014109863f019a04341c6813d15e603d2004c00500820014006801d051e209400482a9069200c2004c0050002003401d828f011e003c00a801b05f600240668007100a053a004c08f0052005a000c00d0076001400780150d1607242be80250002002c3f88009099e004c00e8215210e006400d83f90d9e0c141c680a7062e2ef42a1855d08861104276815c8037006415b83a104c100661f6846e80270be48e5400b800a1a2c2be863f0046002426786ab0d961732004c00500aa0f4c2a390cd0c4d0006002868b0c7e008c037897309ba345400086ab0a5a04b403883d2800325cc002800100aa0f4a000c01503920094154868b0c420c4c02b80010012056c4cd400588e20014006803b114e002c03180bb0035002e002800d0076229c1a68026800b007c010800b00c6003c00a8037002600640028aa5184e437c3da802d00963a72016c8e70019002e00f80210032001400680130076005404790031d061c24042800b001a00ec007867105fe001c8e38f8a803f0064006803b005a039400f402d800a004c006803b00360e12012c3ef07ee0e3447f401b94be006c925889c803700541a6802517da177c18c40138042006400a864100360d340128a5f17da0c64013832501ca085c1c680130092266a013c01501ca113200dc6410032003401d8027011e006c009802d07320c6c04085490aa21554019811f005e3e540c983070ce2076449b800680670084320801b002600b41cc90cf0a92003401d808106520c6c0658019011e009c019864100260e642aa8551005a0ca418380e903b204741c485ad0ad500ce006803b0066404c33891c7000d00ce006803b001e144401980ab018900ce006803b001e187c003811f034e00be7ca807d1f21006e00c800d0076023c010800f0c3e001c01780c10816006a017c1c70019008600c800d0076003c0108819005e023c30f871d000d00be3cf817e80430064006803b003e001400c802f000e42540108267014900be007802f0c3e4102017c00d0786003a00cc019007e0014017803303921a2c0bf869b06c9006634580b9001e00642358659000a0034003803302fe010c03180ec80670724006803b01a100660078c17211200bc0808006800b003c1068019000a07e4006803b003f012c047401b9d1a0bfc73340058c6e0034007868b039218d4327804f20fa420c00f801b0e12) (q (ReplayFast.packedGroup 2 0x14000895d000e000c015400781ca0002001c005000210ac00180110369000e002800105ae06d2000c007000a000423880390006003401d808f001e13c4004800b20050026007800d0076000404784f1000e11c40028003003a040c33d800900170e8c24e801705720332004c10b1c41001e011800108e2) (ReplayFast.packedGroup 0 0x8005066a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43018 : (runProg 6 (evenMask 217) (s43018,get4 s43018 0) p43018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h61 h74 h75 h89 h105 h118 h119 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u61 (R u55 (R u49 Z2692 49) 55) 61)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s43018 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z7594,(R u65 Z19 65)⟩,⟨(R Z933 u81 81),Z5006,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1653 96),Z5832,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),Z6780,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z261,Z3670,Z261,Z261⟩,⟨Z1076,Z5230,Z1076,Z1076⟩,⟨Z1854,Z6054,Z1854,Z1854⟩,⟨Z2676,Z6959,Z2676,Z2676⟩⟩,⟨⟨Z377,Z3875,Z377,Z377⟩,⟨(R u96 Z1236 96),Z5410,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2007,(R Z6228 u74 74),Z2007,Z2007⟩,⟨(R Z2995 u121 121),Z7115,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z659,Z4866,Z659,Z659⟩,⟨(R u89 Z1497 89),Z5649,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2254 48),Z6456,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3203,Z7403,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,Z7652,(R u65 Z126 65)⟩,⟨Z982,Z5063,Z982,Z982⟩,⟨Z1752,Z5868,Z1752,Z1752⟩,⟨(R u112 Z2481 112),Z6816,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z287,Z3769,Z287,Z287⟩,⟨Z1127,Z5277,Z1127,Z1127⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6102 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2776 118),Z6998,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u11 11) u25 25) u41 41),Z4748,(R (R (R (R u9 Z429 9) u11 11) u25 25) u41 41),(R (R (R (R u9 Z429 9) u11 11) u25 25) u41 41)⟩,⟨Z1327,Z5487,Z1327,Z1327⟩,⟨(R u48 Z2045 48),Z6317,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3035,Z7170,Z3035,Z3035⟩⟩,⟨⟨Z697,Z4904,Z697,Z697⟩,⟨(R u96 Z1547 96),Z5724,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2295,Z6540,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7432,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z172,Z3531,Z7746,Z172⟩,⟨Z1010,Z5107,Z1010,Z1010⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5962 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6884 u74 74),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z310,Z3827,Z310,Z310⟩,⟨Z1160,Z5322,Z1160,Z1160⟩,⟨Z1931,Z6138,Z1931,Z1931⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z7044 u74 74),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4776,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u89 Z1390 89),Z5543,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6354,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3077,(R Z7215 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R u75 Z761 75),Z4922,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1579 32),Z5757,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),Z6620,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,Z7489,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z190,Z3639,Z190,Z190⟩,⟨Z1035,Z5185,Z1035,Z1035⟩,⟨Z1820,Z6006,Z1820,Z1820⟩,⟨Z2648,(R Z6914 u74 74),Z2648,Z2648⟩⟩,⟨⟨Z341,Z3857,Z341,Z341⟩,⟨(R Z1197 u119 119),Z5372,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1963,(R Z6188 u74 74),Z1963,Z1963⟩,⟨Z2956,Z7085,Z2956,Z2956⟩⟩,⟨⟨Z621,Z4819,Z621,Z621⟩,⟨(R u32 Z1432 32),Z5571,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2206,Z6402,Z2206,Z2206⟩,⟨(R u61 Z3115 61),(R Z7254 u74 74),(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z894,Z4942,Z894,Z894⟩,⟨(R u32 Z1632 32),Z5785,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2407 48),Z6739,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3393,Z7531,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3460,Z7603,(R u65 Z62 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z5016,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1657 96),Z5836,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2467 48),Z6785,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3715,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1091 u81 81),Z5242,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1860,Z6064,Z1860,Z1860⟩,⟨Z2680,Z6965,Z2680,Z2680⟩⟩,⟨⟨Z382,Z3881,Z382,Z382⟩,⟨(R u96 Z1244 96),Z5415,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2018,Z6296,Z2018,Z2018⟩,⟨Z3002,Z7131,Z3002,Z3002⟩⟩,⟨⟨(R Z666 u73 73),Z4876,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u89 Z1504 89),Z5686,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2261 48),Z6461,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u61 Z3223 61),Z7411,(R u61 Z3223 61),(R u61 Z3223 61)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3506,Z7661,(R u65 Z130 65)⟩,⟨(R Z986 u81 81),Z5069,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1756,Z5872,Z1756,Z1756⟩,⟨(R u112 Z2485 112),Z6823,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z291,Z3793,Z291,Z291⟩,⟨Z1133,Z5288,Z1133,Z1133⟩,⟨Z1901,Z6113,Z1901,Z1901⟩,⟨(R u118 Z2782 118),Z7007,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z471,Z4752,Z471,Z471⟩,⟨(R u89 Z1338 89),Z5508,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2058 112),Z6325,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3047 u121 121),(R Z7193 u74 74),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4908,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1557 96),Z5731,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u105 Z2328 105),Z6569,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7450,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z178,Z3579,Z7770,Z178⟩,⟨Z1017,Z5137,Z1017,Z1017⟩,⟨Z1798,Z5976,Z1798,Z1798⟩,⟨(R u113 Z2558 113),Z6892,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3831,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1165,Z5333,Z1165,Z1165⟩,⟨(R Z1948 u54 54),Z6158,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2866 u54 54),(R Z7051 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4785,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5551,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2136,Z6364,Z2136,Z2136⟩,⟨Z3087,(R Z7221 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R u75 Z768 75),Z4927,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1600 96),Z5766,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),Z6704,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3355,Z7495,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3645,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1039,Z5192,Z1039,Z1039⟩,⟨Z1827,Z6029,Z1827,Z1827⟩,⟨Z2660,Z6934,Z2660,Z2660⟩⟩,⟨⟨Z348,Z3861,Z348,Z348⟩,⟨(R u32 Z1203 32),Z5378,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 Z1970 118),(R Z6198 u74 74),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2965,Z7092,Z2965,Z2965⟩⟩,⟨⟨Z628,Z4825,Z628,Z628⟩,⟨(R u96 Z1446 96),Z5577,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z6414,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨(R u61 Z3124 61),(R Z7262 u74 74),(R u61 Z3124 61),(R u61 Z3124 61)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4960,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1639 32),Z5791,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2428 112),Z6746,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3399,Z7543,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3465,Z7620,(R u65 Z68 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5035,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5852,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z6793,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z276,Z3759,Z276,Z276⟩,⟨Z1101,Z5261,Z1101,Z1101⟩,⟨Z1867,Z6068,Z1867,Z1867⟩,⟨(R u118 Z2762 118),Z6973,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z391,Z4736,Z391,Z391⟩,⟨(R u89 Z1281 89),Z5423,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2026 u119 119),Z6302,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3011,Z7139,Z3011,Z3011⟩⟩,⟨⟨Z671,Z4881,Z671,Z671⟩,⟨(R u32 Z1522 32),Z5704,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),Z6472,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3258 u119 119) u125 125),Z7417,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨Z160,Z3515,Z7676,Z160⟩,⟨Z991,Z5078,Z991,Z991⟩,⟨(R Z1761 u97 97),Z5907,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2507 113),Z6840,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z295,Z3818,Z295,Z295⟩,⟨(R u118 Z1139 118),Z5298,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1912,Z6120,Z1912,Z1912⟩,⟨(R u118 Z2786 118),Z7024,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R Z485 u2 2),Z4763,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R Z1359 u74 74),Z5526,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2067 112),Z6338,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3052,(R Z7202 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z723 u74 74),Z4913,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1561 96),Z5745,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2345 u125 125),Z6578,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3324,Z7458,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z182,Z3617,Z7785,Z182⟩,⟨Z1023,Z5148,Z1023,Z1023⟩,⟨Z1810,Z5982,Z1810,Z1810⟩,⟨(R u113 Z2615 113),(R Z6902 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z329,Z3847,Z329,Z329⟩,⟨Z1177,Z5339,Z1177,Z1177⟩,⟨Z1954,(R Z6174 u74 74),Z1954,Z1954⟩,⟨Z2885,Z7072,Z2885,Z2885⟩⟩,⟨⟨(R Z588 u11 11),Z4799,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5558,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u105 Z2164 105),Z6370,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3101,(R Z7229 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4931,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z5773,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),Z6722,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3373,Z7503,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3656,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1044,Z5211,Z1044,Z1044⟩,⟨Z1844,(R Z6036 u74 74),Z1844,Z1844⟩,⟨Z2664,Z6943,Z2664,Z2664⟩⟩,⟨⟨Z352,Z3866,Z352,Z352⟩,⟨(R u32 Z1215 32),Z5389,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u55 Z1989 55),(R Z6203 u74 74),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R Z2971 u50 50),Z7098,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u9 Z637 9),Z4854,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1456 96),Z5582,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z6426,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨(R u61 (R Z3130 u53 53) 61),(R Z7270 u74 74),(R u61 (R Z3130 u53 53) 61),(R u61 (R Z3130 u53 53) 61)⟩⟩,⟨⟨Z923,Z4970,Z923,Z923⟩,⟨(R u96 Z1645 96),Z5801,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),(R Z6752 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3417,Z7564,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3493,Z7644,(R u75 (R u65 Z116 65) 75)⟩,⟨Z971,Z5057,Z971,Z971⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5864,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z6806,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z283,Z3763,Z283,Z283⟩,⟨(R Z1119 u54 54),Z5270,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1871,Z6080,Z1871,Z1871⟩,⟨(R u118 Z2769 118),Z6980,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z403,Z4741,Z403,Z403⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5459,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2032 48),Z6312,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3023 u51 51),Z7149,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z692,Z4897,Z692,Z692⟩,⟨(R u32 Z1533 32),Z5714,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),Z6488,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3264,Z7425,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3524,Z7738,(R (R Z164 u2 2) u3 3)⟩,⟨Z996,Z5093,Z996,Z996⟩,⟨Z1770,Z5954,Z1770,Z1770⟩,⟨(R u113 Z2550 113),Z6861,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z299,Z3823,Z299,Z299⟩,⟨Z1148,Z5306,Z1148,Z1148⟩,⟨(R Z1922 u97 97),Z6130,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u55 Z2807 55),(R Z7039 u74 74),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u75 Z547 75),Z4770,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R (R Z1381 u11 11) u25 25),Z5537,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u112 Z2074 112),Z6349,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3066,(R Z7207 u74 74),Z3066,Z3066⟩⟩,⟨⟨(R Z746 u11 11),Z4918,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1575 32),Z5749,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z6596,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,Z7466,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z186,Z3632,Z7815,Z186⟩,⟨Z1028,Z5171,Z1028,Z1028⟩,⟨(R Z1815 u97 97),Z5994,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2628,(R Z6907 u74 74),Z2628,Z2628⟩⟩,⟨⟨Z334,Z3852,Z334,Z334⟩,⟨Z1188,Z5368,Z1188,Z1188⟩,⟨(R u118 Z1958 118),(R Z6184 u74 74),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u61 (R u49 Z2904 49) 61),Z7079,(R u61 (R u49 Z2904 49) 61),(R u61 (R u49 Z2904 49) 61)⟩⟩,⟨⟨(R u75 Z600 75),Z4812,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1420 32),Z5562,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2170 105),Z6392,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨(R u61 Z3108 61),(R Z7236 u74 74),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4935,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5780,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),Z6733,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3382,Z7510,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3663,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5225,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1848,Z6048,Z1848,Z1848⟩,⟨Z2672,Z6950,Z2672,Z2672⟩⟩,⟨⟨Z357,Z3870,Z357,Z357⟩,⟨(R u32 Z1221 32),Z5399,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u55 Z1994 55),(R Z6224 u74 74),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2988,Z7108,Z2988,Z2988⟩⟩,⟨⟨Z652,Z4860,Z652,Z652⟩,⟨(R u61 Z1475 61),Z5597,(R u61 Z1475 61),(R u61 Z1475 61)⟩,⟨(R u75 Z2235 75),Z6442,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u61 Z3165 61),Z7398,(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨Z927,Z4981,Z927,Z927⟩,⟨(R u96 Z1649 96),Z5816,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),(R Z6758 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3436,Z7575,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z7595,(R u65 Z20 65)⟩,⟨(R Z934 u81 81),Z5007,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1654 96),Z5833,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),Z6781,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z262,Z3672,Z262,Z262⟩,⟨Z1077,Z5231,Z1077,Z1077⟩,⟨Z1856,Z6056,Z1856,Z1856⟩,⟨Z2677,Z6961,Z2677,Z2677⟩⟩,⟨⟨Z378,Z3876,Z378,Z378⟩,⟨(R u96 Z1238 96),Z5412,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2010,Z6293,Z2010,Z2010⟩,⟨(R Z2996 u121 121),Z7116,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z660,Z4867,Z660,Z660⟩,⟨(R u89 Z1498 89),Z5652,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2255 48),Z6457,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3207 u125 125),Z7405,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,Z7654,(R u65 Z127 65)⟩,⟨(R Z983 u81 81),Z5065,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1753,Z5869,Z1753,Z1753⟩,⟨(R u112 Z2482 112),Z6819,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z288,Z3771,Z288,Z288⟩,⟨(R u118 Z1128 118),Z5280,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6104 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2779 118),Z7001,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u9 Z460 9),Z4749,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R Z1329 u25 25),Z5499,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2047 48),Z6318,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3044,(R Z7188 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z705,Z4905,Z705,Z705⟩,⟨(R u96 Z1548 96),Z5727,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u61 Z2309 61),Z6548,(R u61 Z2309 61),(R u61 Z2309 61)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7444,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z173,Z3533,Z7756,Z173⟩,⟨Z1014,Z5110,Z1014,Z1014⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5964 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6886,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z320,Z3828,Z320,Z320⟩,⟨(R u55 Z1161 55),Z5330,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z1942,Z6140,Z1942,Z1942⟩,⟨Z2840,(R Z7045 u74 74),Z2840,Z2840⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4779,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u75 Z1394 75),Z5547,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z6356,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3078,(R Z7217 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z765,Z4923,Z765,Z765⟩,⟨(R u32 Z1580 32),Z5760,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),Z6624,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,Z7491,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z191,Z3641,Z191,Z191⟩,⟨Z1036,Z5186,Z1036,Z1036⟩,⟨Z1821,Z6008,Z1821,Z1821⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6915 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z342,Z3858,Z342,Z342⟩,⟨(R Z1198 u119 119),Z5374,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u118 Z1966 118),(R Z6194 u74 74),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2958,Z7086,Z2958,Z2958⟩⟩,⟨⟨Z622,Z4820,Z622,Z622⟩,⟨(R u96 Z1440 96),Z5573,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2212 u11 11) u41 41),Z6404,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨(R u61 Z3117 61),(R Z7255 u74 74),(R u61 Z3117 61),(R u61 Z3117 61)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4956,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1633 32),Z5786,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),Z6740,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3394,Z7533,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3462,Z7606,(R u65 Z64 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5019,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1658 96),Z5837,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2469 48),Z6787,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3719,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1093 u81 81),Z5253,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1863,Z6065,Z1863,Z1863⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6968,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z383,Z4733,Z383,Z383⟩,⟨(R u96 Z1245 96),Z5416,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2021,Z6298,Z2021,Z2021⟩,⟨Z3005,Z7134,Z3005,Z3005⟩⟩,⟨⟨(R Z667 u73 73),Z4877,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u89 Z1509 89),Z5692,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2269 112),Z6462,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u61 Z3224 61),Z7413,(R u61 Z3224 61),(R u61 Z3224 61)⟩⟩⟩,⟨⟨⟨Z141,Z3510,Z7664,Z141⟩,⟨(R Z988 u81 81),Z5071,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1758,Z5879,Z1758,Z1758⟩,⟨(R u112 Z2487 112),Z6826,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z292,Z3794,Z292,Z292⟩,⟨(R u118 Z1134 118),Z5289,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1905,Z6114,Z1905,Z1905⟩,⟨(R u118 Z2783 118),Z7010,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z472,Z4754,Z472,Z472⟩,⟨(R u89 Z1340 89),Z5511,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2061 112),Z6326,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3048 u121 121),(R Z7194 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4910,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1558 96),Z5742,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u105 Z2332 105),Z6570,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3318,Z7451,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z179,Z3613,Z7773,Z179⟩,⟨Z1018,Z5139,Z1018,Z1018⟩,⟨Z1799,Z5978,Z1799,Z1799⟩,⟨(R u113 Z2603 113),Z6895,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z325 u3 3),Z3832,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u55 Z1166 55),Z5334,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R Z1950 u54 54),Z6160,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2878 118),Z7068,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z565,Z4789,Z565,Z565⟩,⟨(R u89 Z1399 89),Z5555,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2150,Z6365,Z2150,Z2150⟩,⟨Z3092,(R Z7224 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z774,Z4928,Z774,Z774⟩,⟨(R u96 Z1601 96),Z5767,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),(R Z6714 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3357,Z7498,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3647,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1040,Z5193,Z1040,Z1040⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨Z2661,Z6937,Z2661,Z2661⟩⟩,⟨⟨Z349,Z3862,Z349,Z349⟩,⟨(R u32 Z1209 32),Z5379,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1972,(R Z6200 u74 74),Z1972,Z1972⟩,⟨(R Z2967 u50 50),Z7093,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u9 Z630 9),Z4828,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1450 96),Z5579,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2224 75),Z6416,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u61 (R Z3126 u53 53) 61),(R Z7263 u74 74),(R u61 (R Z3126 u53 53) 61),(R u61 (R Z3126 u53 53) 61)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4961,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z5792,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),(R Z6749 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3405,Z7544,Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3488,Z7621,(R u65 Z71 65)⟩,⟨Z967,Z5050,Z967,Z967⟩,⟨(R (R Z1734 u2 2) u33 33),Z5857,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2474 112),Z6794,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z277,Z3760,Z277,Z277⟩,⟨Z1112,Z5263,Z1112,Z1112⟩,⟨Z1868,Z6070,Z1868,Z1868⟩,⟨(R u118 Z2763 118),Z6974,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z392,Z4737,Z392,Z392⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5427,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R Z2027 u119 119),Z6303,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3018,Z7142,Z3018,Z3018⟩⟩,⟨⟨Z676,Z4882,Z676,Z676⟩,⟨(R u32 Z1523 32),Z5706,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),Z6481,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3259 u119 119) u125 125),Z7420,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨Z161,Z3517,Z7685,Z161⟩,⟨Z992,Z5087,Z992,Z992⟩,⟨(R Z1762 u97 97),Z5930,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2511 113),Z6846,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z296,Z3820,Z296,Z296⟩,⟨(R u118 Z1140 118),Z5303,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1918 u97 97),Z6121,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u55 Z2795 55),Z7025,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u75 Z544 75),Z4767,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1360,Z5529,Z1360,Z1360⟩,⟨(R u112 Z2070 112),Z6340,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3054,(R Z7203 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z724,Z4915,Z724,Z724⟩,⟨Z1572,Z5746,Z1572,Z1572⟩,⟨Z2348,Z6580,Z2348,Z2348⟩,⟨Z3326,Z7459,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z183,Z3618,Z7794,Z183⟩,⟨Z1024,Z5156,Z1024,Z1024⟩,⟨(R Z1812 u97 97),Z5984,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2616 113),(R Z6903 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z330,Z3848,Z330,Z330⟩,⟨Z1180,Z5342,Z1180,Z1180⟩,⟨Z1955,(R Z6178 u74 74),Z1955,Z1955⟩,⟨(R Z2891 u119 119),Z7073,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z590 u11 11),Z4803,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u75 Z1403 75),Z5559,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u105 Z2165 105),Z6372,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3103,(R Z7230 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4932,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z5775,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),Z6723,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3375,Z7504,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3658,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5213,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1845,Z6042,Z1845,Z1845⟩,⟨Z2669,Z6944,Z2669,Z2669⟩⟩,⟨⟨Z353,Z3867,Z353,Z353⟩,⟨(R u32 Z1216 32),Z5393,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1990,(R Z6209 u74 74),Z1990,Z1990⟩,⟨Z2984,Z7099,Z2984,Z2984⟩⟩,⟨⟨Z646,Z4857,Z646,Z646⟩,⟨(R u96 Z1457 96),Z5583,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2229 105),Z6428,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R u61 (R Z3131 u53 53) 61),(R Z7280 u74 74),(R u61 (R Z3131 u53 53) 61),(R u61 (R Z3131 u53 53) 61)⟩⟩,⟨⟨Z924,Z4971,Z924,Z924⟩,⟨(R u96 Z1646 96),Z5810,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2433 112),(R Z6754 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3418,Z7568,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3495,Z7646,(R u65 Z117 65)⟩,⟨Z972,Z5058,Z972,Z972⟩,⟨Z1749,Z5865,Z1749,Z1749⟩,⟨(R u112 Z2478 112),Z6810,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z284,Z3764,Z284,Z284⟩,⟨(R Z1121 u54 54),Z5272,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1873,Z6090,Z1873,Z1873⟩,⟨(R u118 Z2770 118),Z6992,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z404,Z4743,Z404,Z404⟩,⟨Z1307,Z5464,Z1307,Z1307⟩,⟨(R u48 Z2038 48),Z6313,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3025 u51 51),Z7150,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z693,Z4900,Z693,Z693⟩,⟨(R u32 Z1534 32),Z5715,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),Z6534,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7426,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3525,Z7739,(R (R Z165 u2 2) u3 3)⟩,⟨Z997,Z5101,Z997,Z997⟩,⟨(R (R Z1786 u33 33) u51 51),Z5956,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2551 113),Z6871,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3824,Z300,Z300⟩,⟨(R u55 Z1152 55),Z5309,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨(R Z1923 u97 97),Z6132,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z7040 u74 74),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u75 Z548 75),Z4773,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1383 u11 11) u25 25),Z5538,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2076 112),Z6350,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3067,(R Z7209 u74 74),Z3067,Z3067⟩⟩,⟨⟨(R Z747 u11 11),Z4919,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1576 32),Z5750,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),Z6606,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,Z7476,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z187,Z3633,Z187,Z187⟩,⟨Z1029,Z5182,Z1029,Z1029⟩,⟨(R Z1817 u97 97),Z5996,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2645,(R Z6908 u74 74),Z2645,Z2645⟩⟩,⟨⟨Z335,Z3854,Z335,Z335⟩,⟨Z1191,Z5369,Z1191,Z1191⟩,⟨Z1959,(R Z6185 u74 74),Z1959,Z1959⟩,⟨Z2946,Z7080,Z2946,Z2946⟩⟩,⟨⟨(R Z617 u74 74),Z4816,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1425 32),Z5563,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2188 u74 74),Z6394,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u61 Z3109 61),(R Z7248 u74 74),(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4936,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1627 32),Z5781,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2401,Z6734,Z2401,Z2401⟩,⟨Z3384,Z7522,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3665,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5226,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1851,Z6050,Z1851,Z1851⟩,⟨Z2673,Z6953,Z2673,Z2673⟩⟩,⟨⟨Z359,Z3871,Z359,Z359⟩,⟨(R u96 Z1229 96),Z5404,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u55 Z1996 55),(R Z6225 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2991,Z7109,Z2991,Z2991⟩⟩,⟨⟨Z653,Z4861,Z653,Z653⟩,⟨(R u61 Z1481 61),Z5624,(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨Z2242,Z6444,Z2242,Z2242⟩,⟨(R Z3184 u54 54),Z7399,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z930 u81 81),Z5001,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1650 96),Z5828,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),(R Z6761 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3437,Z7576,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3455,Z7597,(R u65 Z24 65)⟩,⟨Z936,Z5013,Z936,Z936⟩,⟨(R u96 Z1655 96),Z5834,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2464 48),Z6783,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z263,Z3677,Z263,Z263⟩,⟨Z1082,Z5234,Z1082,Z1082⟩,⟨Z1857,Z6061,Z1857,Z1857⟩,⟨Z2678,Z6962,Z2678,Z2678⟩⟩,⟨⟨Z379,Z3877,Z379,Z379⟩,⟨(R u96 Z1241 96),Z5413,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2014,Z6294,Z2014,Z2014⟩,⟨(R Z2997 u121 121),Z7128,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z664,Z4868,Z664,Z664⟩,⟨Z1500,Z5658,Z1500,Z1500⟩,⟨(R u48 Z2259 48),Z6458,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3211,Z7408,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3503,Z7657,(R u75 (R u65 Z128 65) 75)⟩,⟨(R Z984 u81 81),Z5067,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1754,Z5870,Z1754,Z1754⟩,⟨(R u112 Z2483 112),Z6820,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z289,Z3773,Z289,Z289⟩,⟨(R u118 Z1130 118),Z5286,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6110,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2780 118),Z7003,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u9 Z465 9),Z4750,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u89 Z1335 89),Z5502,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2048 48),Z6319,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3045,(R Z7189 u74 74),Z3045,Z3045⟩⟩,⟨⟨Z706,Z4906,Z706,Z706⟩,⟨(R u96 Z1549 96),Z5728,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u61 Z2315 61),Z6560,(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7445,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z174,Z3564,Z7757,Z174⟩,⟨Z1015,Z5114,Z1015,Z1015⟩,⟨Z1796,Z5970,Z1796,Z1796⟩,⟨(R u113 Z2556 113),Z6888,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3829,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u55 Z1163 55),Z5331,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨(R Z1945 u54 54),Z6146,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u55 Z2846 55),(R Z7047 u74 74),(R u55 Z2846 55),(R u55 Z2846 55)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4780,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u75 Z1396 75),Z5548,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z6361,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3080,(R Z7218 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z766,Z4924,Z766,Z766⟩,⟨(R u32 Z1582 32),Z5764,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),Z6664,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,Z7492,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z192,Z3642,Z192,Z192⟩,⟨Z1037,Z5189,Z1037,Z1037⟩,⟨Z1822,Z6020,Z1822,Z1822⟩,⟨(R (R Z2651 u50 50) u51 51),Z6932,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z346,Z3859,Z346,Z346⟩,⟨(R Z1199 u119 119),Z5376,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1968,(R Z6196 u74 74),Z1968,Z1968⟩,⟨Z2959,Z7087,Z2959,Z2959⟩⟩,⟨⟨(R u9 Z624 9),Z4822,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1444 96),Z5574,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2217 105),Z6410,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R u61 Z3118 61),(R Z7257 u74 74),(R u61 Z3118 61),(R u61 Z3118 61)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4957,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1634 32),Z5787,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2410 48),Z6742,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,Z7537,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3463,Z7609,(R u65 Z65 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5020,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1712,Z5847,Z1712,Z1712⟩,⟨(R u48 Z2471 48),Z6790,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3756,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1094 u81 81),Z5258,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1865,Z6066,Z1865,Z1865⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6969,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z385,Z4734,Z385,Z385⟩,⟨(R u96 Z1247 96),Z5417,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2024 u119 119),Z6300,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3006,Z7135,Z3006,Z3006⟩⟩,⟨⟨(R Z669 u73 73),Z4879,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R Z1516 u125 125),Z5697,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2273 112),Z6464,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u61 (R u55 Z3225 55) 61),Z7414,(R u61 (R u55 Z3225 55) 61),(R u61 (R u55 Z3225 55) 61)⟩⟩⟩,⟨⟨⟨Z158,Z3512,Z7665,Z158⟩,⟨Z989,Z5072,Z989,Z989⟩,⟨(R Z1759 u97 97),(R Z5887 u74 74),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6827,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩⟩,⟨⟨Z293,Z3799,Z293,Z293⟩,⟨(R u118 Z1137 118),Z5291,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1906,Z6116,Z1906,Z1906⟩,⟨(R u118 Z2784 118),Z7013,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z475,Z4758,Z475,Z475⟩,⟨(R u89 Z1342 89),Z5513,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2064 112),Z6327,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3049 u121 121),(R Z7196 u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4911,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1559 96),Z5743,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u105 Z2334 105),Z6572,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3320,Z7453,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z180,Z3615,Z7774,Z180⟩,⟨Z1019,Z5143,Z1019,Z1019⟩,⟨Z1801,Z5980,Z1801,Z1801⟩,⟨(R u113 Z2604 113),Z6898,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3842,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u55 Z1167 55),Z5336,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1951,Z6162,Z1951,Z1951⟩,⟨(R u118 Z2879 118),Z7069,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z579,Z4790,Z579,Z579⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5556,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2156,Z6366,Z2156,Z2156⟩,⟨Z3093,(R Z7225 u74 74),Z3093,Z3093⟩⟩,⟨⟨Z777,Z4929,Z777,Z777⟩,⟨(R u96 Z1602 96),Z5770,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),Z6716,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3359,Z7499,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3649,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1041,Z5198,Z1041,Z1041⟩,⟨Z1834,Z6032,Z1834,Z1834⟩,⟨Z2662,Z6938,Z2662,Z2662⟩⟩,⟨⟨Z350,Z3863,Z350,Z350⟩,⟨(R u32 Z1210 32),Z5380,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1977,(R Z6201 u74 74),Z1977,Z1977⟩,⟨(R Z2968 u50 50),Z7095,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u9 Z631 9),Z4830,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1451 96),Z5580,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2226 105),Z6418,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R u61 (R Z3127 u53 53) 61),(R Z7266 u74 74),(R u61 (R Z3127 u53 53) 61),(R u61 (R Z3127 u53 53) 61)⟩⟩,⟨⟨Z920,Z4968,Z920,Z920⟩,⟨(R u96 Z1643 96),Z5794,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2430 112),(R Z6750 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3413,Z7554,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3489,Z7630,(R Z87 u74 74)⟩,⟨Z968,Z5053,Z968,Z968⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5859,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z6798,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z281,Z3761,Z281,Z281⟩,⟨Z1116,Z5267,Z1116,Z1116⟩,⟨Z1869,Z6072,Z1869,Z1869⟩,⟨(R u118 Z2764 118),Z6976,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z398,Z4738,Z398,Z398⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5430,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2028 u119 119),Z6304,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z3020 u51 51),Z7143,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z677,Z4884,Z677,Z677⟩,⟨(R u32 Z1531 32),Z5707,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),Z6484,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3260 u125 125),Z7421,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3519,Z7733,(R (R Z162 u2 2) u3 3)⟩,⟨Z993,Z5088,Z993,Z993⟩,⟨(R Z1763 u97 97),Z5942,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6854,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨Z297,Z3821,Z297,Z297⟩,⟨(R u118 Z1141 118),Z5304,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1919 u97 97),Z6122,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u55 Z2796 55),Z7034,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u75 Z545 75),Z4768,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1369,Z5531,Z1369,Z1369⟩,⟨(R u112 Z2071 112),Z6342,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3055,(R Z7205 u74 74),Z3055,Z3055⟩⟩,⟨⟨Z738,Z4916,Z738,Z738⟩,⟨(R u32 Z1573 32),Z5747,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),Z6590,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,Z7462,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z184,Z3619,Z7805,Z184⟩,⟨Z1025,Z5160,Z1025,Z1025⟩,⟨(R Z1813 u97 97),Z5990,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2617 113),(R Z6904 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z332,Z3849,Z332,Z332⟩,⟨Z1185,Z5362,Z1185,Z1185⟩,⟨(R u118 Z1956 118),(R Z6180 u74 74),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u49 Z2895 49),Z7074,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z591,Z4804,Z591,Z591⟩,⟨(R u75 Z1406 75),Z5560,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u105 Z2167 105),Z6378,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3104,(R Z7232 u74 74),Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4933,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5776,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),Z6725,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3378,Z7506,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3660,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5217,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1846,Z6044,Z1846,Z1846⟩,⟨Z2670,Z6947,Z2670,Z2670⟩⟩,⟨⟨Z354,Z3868,Z354,Z354⟩,⟨(R u32 Z1218 32),Z5394,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u55 Z1991 55),(R Z6210 u74 74),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2985,Z7104,Z2985,Z2985⟩⟩,⟨⟨Z647,Z4858,Z647,Z647⟩,⟨(R u96 Z1458 96),Z5585,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z6438,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3158,(R Z7281 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z925,Z4972,Z925,Z925⟩,⟨(R u96 Z1647 96),Z5813,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2434 112),(R Z6755 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3433,Z7569,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3496,Z7649,(R u65 Z118 65)⟩,⟨Z979,Z5059,Z979,Z979⟩,⟨Z1750,Z5866,Z1750,Z1750⟩,⟨(R u112 Z2479 112),Z6812,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z285,Z3765,Z285,Z285⟩,⟨Z1122,Z5274,Z1122,Z1122⟩,⟨(R (R Z1892 u33 33) u53 53),Z6092,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u118 Z2774 118),Z6993,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z405,Z4746,Z405,Z405⟩,⟨Z1323,Z5468,Z1323,Z1323⟩,⟨(R u48 Z2039 48),Z6314,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3031,Z7160,Z3031,Z3031⟩⟩,⟨⟨Z694,Z4902,Z694,Z694⟩,⟨(R u32 Z1535 32),Z5716,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),Z6536,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7428,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3528,Z7742,(R Z166 u3 3)⟩,⟨Z999,Z5105,Z999,Z999⟩,⟨(R (R Z1787 u3 3) u33 33),Z5958,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2552 113),Z6872,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z308,Z3825,Z308,Z308⟩,⟨(R u55 Z1155 55),Z5313,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1924,Z6134,Z1924,Z1924⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z7041 u74 74),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u75 Z557 75),Z4774,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u89 Z1388 89),Z5540,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2079,Z6352,Z2079,Z2079⟩,⟨Z3074,(R Z7212 u74 74),Z3074,Z3074⟩⟩,⟨⟨Z748,Z4920,Z748,Z748⟩,⟨(R u32 Z1577 32),Z5751,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),Z6608,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,Z7477,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z188,Z3635,Z188,Z188⟩,⟨Z1031,Z5183,Z1031,Z1031⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨Z2646,(R Z6909 u74 74),Z2646,Z2646⟩⟩,⟨⟨Z336,Z3855,Z336,Z336⟩,⟨Z1195,Z5370,Z1195,Z1195⟩,⟨(R u118 Z1960 118),(R Z6186 u74 74),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2947,Z7082,Z2947,Z2947⟩⟩,⟨⟨Z618,Z4817,Z618,Z618⟩,⟨(R u32 Z1426 32),Z5564,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z6396,Z2189,Z2189⟩,⟨(R u61 Z3111 61),(R Z7249 u74 74),(R u61 Z3111 61),(R u61 Z3111 61)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4937,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1628 32),Z5782,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),Z6736,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3385,Z7523,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z244,Z3666,Z244,Z244⟩,⟨Z1070,Z5227,Z1070,Z1070⟩,⟨Z1852,Z6052,Z1852,Z1852⟩,⟨Z2674,Z6956,Z2674,Z2674⟩⟩,⟨⟨Z374,Z3872,Z374,Z374⟩,⟨(R u96 Z1232 96),Z5405,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u55 Z1997 55),(R Z6226 u74 74),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R Z2993 u121 121),Z7110,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z654,Z4863,Z654,Z654⟩,⟨(R u61 Z1482 61),Z5631,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨(R u48 Z2248 48),Z6453,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u118 Z3201 118),Z7401,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z931 u81 81),Z5002,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1651 96),Z5830,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2456 48),(R Z6762 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3439,Z7588,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3456,Z7602,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z941,Z5014,Z941,Z941⟩,⟨(R u96 Z1656 96),Z5835,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2465 48),Z6784,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z267,Z3710,Z267,Z267⟩,⟨(R Z1089 u81 81),Z5237,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1858,Z6062,Z1858,Z1858⟩,⟨Z2679,Z6963,Z2679,Z2679⟩⟩,⟨⟨Z380,Z3878,Z380,Z380⟩,⟨(R u96 Z1242 96),Z5414,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2016,Z6295,Z2016,Z2016⟩,⟨Z2999,Z7129,Z2999,Z2999⟩⟩,⟨⟨(R Z665 u73 73),Z4875,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u89 Z1503 89),Z5671,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2260 48),Z6460,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u61 (R u55 Z3222 55) 61),Z7409,(R u61 (R u55 Z3222 55) 61),(R u61 (R u55 Z3222 55) 61)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3505,Z7658,(R u75 (R u65 Z129 65) 75)⟩,⟨(R Z985 u81 81),Z5068,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1755,Z5871,Z1755,Z1755⟩,⟨(R u112 Z2484 112),Z6821,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z290,Z3774,Z290,Z290⟩,⟨(R u118 Z1131 118),Z5287,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1899,Z6112,Z1899,Z1899⟩,⟨(R u118 Z2781 118),Z7006,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u9 Z466 9),Z4751,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u89 Z1337 89),Z5505,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2050 48),Z6320,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3046 u121 121),(R Z7190 u74 74),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z707,Z4907,Z707,Z707⟩,⟨(R u96 Z1556 96),Z5730,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u105 Z2326 105),Z6564,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7447,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z177,Z3572,Z7766,Z177⟩,⟨Z1016,Z5117,Z1016,Z1016⟩,⟨Z1797,Z5974,Z1797,Z1797⟩,⟨(R u113 Z2557 113),Z6889,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3830,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u55 Z1164 55),Z5332,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z1946,Z6148,Z1946,Z1946⟩,⟨(R u55 Z2847 55),(R Z7050 u74 74),(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4784,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u89 Z1397 89),Z5550,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z6362,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z3086,(R Z7219 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R u75 Z767 75),Z4926,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1599 96),Z5765,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),Z6668,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3353,Z7493,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z193,Z3644,Z193,Z193⟩,⟨Z1038,Z5191,Z1038,Z1038⟩,⟨Z1825,Z6024,Z1825,Z1825⟩,⟨(R (R Z2652 u50 50) u51 51),Z6933,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z347,Z3860,Z347,Z347⟩,⟨(R Z1200 u119 119),Z5377,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u118 Z1969 118),(R Z6197 u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2962,Z7089,Z2962,Z2962⟩⟩,⟨⟨(R u9 Z625 9),Z4824,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1445 96),Z5576,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2218 105),Z6412,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R u61 Z3121 61),(R Z7259 u74 74),(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4958,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1637 32),Z5788,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2411 48),Z6745,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,Z7540,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3464,Z7610,(R u65 Z67 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5028,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1723,Z5849,Z1723,Z1723⟩,⟨(R u112 Z2472 112),Z6791,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z275,Z3758,Z275,Z275⟩,⟨Z1095,Z5259,Z1095,Z1095⟩,⟨Z1866,Z6067,Z1866,Z1866⟩,⟨(R u113 Z2726 113),Z6972,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z386,Z4735,Z386,Z386⟩,⟨Z1250,Z5422,Z1250,Z1250⟩,⟨Z2025,Z6301,Z2025,Z2025⟩,⟨Z3009,Z7137,Z3009,Z3009⟩⟩,⟨⟨(R Z670 u73 73),Z4880,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1521 32),Z5701,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),Z6469,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u61 (R u55 Z3226 55) 61),Z7415,(R u61 (R u55 Z3226 55) 61),(R u61 (R u55 Z3226 55) 61)⟩⟩⟩,⟨⟨⟨Z159,Z3514,Z7675,Z159⟩,⟨Z990,Z5073,Z990,Z990⟩,⟨(R Z1760 u97 97),Z5895,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2506 113),Z6839,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z294,Z3800,Z294,Z294⟩,⟨Z1138,Z5293,Z1138,Z1138⟩,⟨Z1907,Z6118,Z1907,Z1907⟩,⟨(R u118 Z2785 118),Z7014,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z478,Z4760,Z478,Z478⟩,⟨Z1351,Z5524,Z1351,Z1351⟩,⟨(R u112 Z2065 112),Z6328,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3051 u121 121),(R Z7200 u74 74),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z721,Z4912,Z721,Z721⟩,⟨(R u96 Z1560 96),Z5744,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u105 Z2339 105),Z6577,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3322,Z7455,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z181,Z3616,Z7784,Z181⟩,⟨Z1021,Z5147,Z1021,Z1021⟩,⟨Z1808,Z5981,Z1808,Z1808⟩,⟨(R u113 Z2605 113),Z6899,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z3843,Z328,Z328⟩,⟨Z1175,Z5337,Z1175,Z1175⟩,⟨(R u118 Z1953 118),Z6164,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2882 118),Z7070,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z585,Z4794,Z585,Z585⟩,⟨(R u89 Z1401 89),Z5557,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2159 u41 41),Z6368,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3094,(R Z7228 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4930,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5771,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),Z6719,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3372,Z7502,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3651,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,Z5208,Z1042,Z1042⟩,⟨Z1843,(R Z6034 u74 74),Z1843,Z1843⟩,⟨Z2663,Z6940,Z2663,Z2663⟩⟩,⟨⟨Z351,Z3864,Z351,Z351⟩,⟨(R u32 Z1212 32),Z5381,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1978,(R Z6202 u74 74),Z1978,Z1978⟩,⟨(R Z2970 u50 50),Z7097,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z634,Z4848,Z634,Z634⟩,⟨(R u96 Z1452 96),Z5581,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2227 105),Z6420,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨(R u61 (R Z3129 u53 53) 61),(R Z7269 u74 74),(R u61 (R Z3129 u53 53) 61),(R u61 (R Z3129 u53 53) 61)⟩⟩,⟨⟨Z921,Z4969,Z921,Z921⟩,⟨(R u96 Z1644 96),Z5795,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),(R Z6751 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3415,Z7555,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3491,Z7643,(R u65 Z115 65)⟩,⟨Z969,Z5056,Z969,Z969⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5862,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z6804,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z282,Z3762,Z282,Z282⟩,⟨(R Z1117 u54 54),Z5269,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1870,Z6078,Z1870,Z1870⟩,⟨(R u118 Z2768 118),Z6979,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z401,Z4740,Z401,Z401⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5453,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2029 u119 119),Z6310,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z3021 u51 51),Z7146,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z678,Z4896,Z678,Z678⟩,⟨(R u32 Z1532 32),Z5713,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),Z6485,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3261 u119 119) u125 125),Z7424,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3521,Z7735,(R (R Z163 u2 2) u3 3)⟩,⟨Z995,Z5092,Z995,Z995⟩,⟨Z1765,Z5946,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6857,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z298,Z3822,Z298,Z298⟩,⟨Z1142,Z5305,Z1142,Z1142⟩,⟨(R Z1920 u97 97),Z6124,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u55 Z2797 55),(R Z7038 u74 74),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u75 Z546 75),Z4769,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨Z1378,Z5534,Z1378,Z1378⟩,⟨(R u112 Z2073 112),Z6344,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3056,(R Z7206 u74 74),Z3056,Z3056⟩⟩,⟨⟨(R Z745 u11 11),Z4917,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1574 32),Z5748,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),Z6592,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,Z7465,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z185,Z3620,Z7806,Z185⟩,⟨Z1027,Z5164,Z1027,Z1027⟩,⟨(R Z1814 u97 97),Z5992,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2626 u119 119),(R Z6905 u74 74),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z333,Z3850,Z333,Z333⟩,⟨Z1186,Z5363,Z1186,Z1186⟩,⟨Z1957,(R Z6182 u74 74),Z1957,Z1957⟩,⟨(R u61 (R u49 Z2898 49) 61),Z7076,(R u61 (R u49 Z2898 49) 61),(R u61 (R u49 Z2898 49) 61)⟩⟩,⟨⟨(R u75 Z599 75),Z4805,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1419 32),Z5561,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2168 105),Z6380,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨(R u61 Z3106 61),(R Z7235 u74 74),(R u61 Z3106 61),(R u61 Z3106 61)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4934,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5779,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),(R Z6731 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3380,Z7509,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3661,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5220,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1847,Z6046,Z1847,Z1847⟩,⟨Z2671,Z6949,Z2671,Z2671⟩⟩,⟨⟨Z356,Z3869,Z356,Z356⟩,⟨(R u32 Z1219 32),Z5396,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u55 Z1993 55),(R Z6212 u74 74),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2986,Z7105,Z2986,Z2986⟩⟩,⟨⟨Z648,Z4859,Z648,Z648⟩,⟨Z1466,Z5586,Z1466,Z1466⟩,⟨(R u105 (R u75 Z2231 75) 105),Z6440,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨(R u61 Z3164 61),(R Z7290 u74 74),(R u61 Z3164 61),(R u61 Z3164 61)⟩⟩,⟨⟨Z926,Z4980,Z926,Z926⟩,⟨(R u96 Z1648 96),Z5815,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),(R Z6756 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3434,Z7570,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3498,Z7650,(R u75 (R u65 Z125 65) 75)⟩,⟨Z980,Z5062,Z980,Z980⟩,⟨Z1751,Z5867,Z1751,Z1751⟩,⟨(R u112 Z2480 112),Z6815,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z286,Z3767,Z286,Z286⟩,⟨(R u118 Z1125 118),Z5275,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6096,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 Z2775 118),Z6995,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4747,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1326,Z5484,Z1326,Z1326⟩,⟨(R u48 Z2044 48),Z6316,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3032,Z7161,Z3032,Z3032⟩⟩,⟨⟨Z695,Z4903,Z695,Z695⟩,⟨(R u96 Z1546 96),Z5720,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2292,Z6538,Z2292,Z2292⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7431,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z167 u2 2),Z3530,Z7745,(R Z167 u2 2)⟩,⟨Z1005,Z5106,Z1005,Z1005⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5960,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6881,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z309,Z3826,Z309,Z309⟩,⟨Z1159,Z5318,Z1159,Z1159⟩,⟨Z1929,Z6136,Z1929,Z1929⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z7043 u74 74),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u75 Z558 75),Z4775,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5541,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u105 Z2110 105),Z6353,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3075,(R Z7213 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R Z749 u11 11),Z4921,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1578 32),Z5752,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),Z6617,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,Z7486,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z189,Z3637,Z189,Z189⟩,⟨Z1034,Z5184,Z1034,Z1034⟩,⟨Z1819,Z6000,Z1819,Z1819⟩,⟨Z2647,(R Z6911 u74 74),Z2647,Z2647⟩⟩,⟨⟨Z340,Z3856,Z340,Z340⟩,⟨(R Z1196 u119 119),Z5371,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u118 Z1962 118),(R Z6187 u74 74),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2950,Z7083,Z2950,Z2950⟩⟩,⟨⟨(R u9 Z619 9),Z4818,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1431 32),Z5565,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2197,Z6401,Z2197,Z2197⟩,⟨(R u61 Z3112 61),(R Z7251 u74 74),(R u61 Z3112 61),(R u61 Z3112 61)⟩⟩,⟨⟨Z883,Z4941,Z883,Z883⟩,⟨(R u32 Z1629 32),Z5784,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),Z6738,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3388,Z7529,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z247,Z3668,Z247,Z247⟩,⟨Z1071,Z5228,Z1071,Z1071⟩,⟨Z1853,Z6053,Z1853,Z1853⟩,⟨Z2675,Z6957,Z2675,Z2675⟩⟩,⟨⟨Z375,Z3874,Z375,Z375⟩,⟨(R u96 Z1235 96),Z5409,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2004,(R Z6227 u74 74),Z2004,Z2004⟩,⟨(R Z2994 u121 121),Z7112,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z658,Z4865,Z658,Z658⟩,⟨(R u61 Z1486 61),Z5646,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u48 Z2249 48),Z6454,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u118 Z3202 118),Z7402,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z932 u81 81),Z5004,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1652 96),Z5831,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),Z6779,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3451,Z7589,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43018 ok43018)
