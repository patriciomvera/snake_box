import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s26803 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3285391) (lf 2113540) (lf 2113540)) (node (lf 99517413499013) (lf 8043618184630142189620) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 9126903816) (lf 127008023060679) (lf 127008023060679)) (lf 1925315)) (node (node (lf 7379454317793297612932) (lf 7379517363785671557136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128655344124042) (lf 9298239990318203011150) (lf 128655344124042) (lf 128655344124042)) (node (lf 130306155323595) (lf 15570108428) (lf 130306155323595) (lf 130306155323595)) (lf 9298240007368015970476)) (node (node (lf 10182981059645553156100) (lf 9297996768450533867548) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1482901) (lf 1157507577135939598) (lf 1482901) (lf 1482901)) (node (lf 1744981) (lf 129752439291926) (lf 1744981) (lf 1744981)) (lf 14020102025498287898684)) (node (node (lf 120409073885339) (lf 9372080983420424912926) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 1044925284308811812) (lf 12819292335) (lf 12819292335)) (node (lf 999919527894007962) (lf 129755660517446) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522847))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 127004935774343) (lf 9150666024534118629430) (lf 127004935774343) (lf 127004935774343)) (node (lf 40136939708425) (lf 945847190340026376) (lf 40136939708425) (lf 40136939708425)) (lf 16040911015)) (node (node (lf 9887797121271134789636) (lf 7379400274593406222360) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 34637770711055) (lf 88521021857818) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 108861181181966) (lf 61028197523471) (lf 61028197523471)) (lf 9372026984762366017710)) (node (node (lf 30238650343447) (lf 6715371534432717832222) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639529) (lf 17248141326) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 130852219371546) (lf 1761367) (lf 1761367)) (lf 2105585)) (node (node (lf 85837127663781805736280076) (lf 9371783751342576058408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 891820489163980868) (lf 1564833) (lf 1564833)) (lf 14832803997) (lf 3424565))) (node (node (node (lf 13355901063) (lf 5829855753602429288464) (lf 13355901063) (lf 13355901063)) (node (lf 89464347826477860678565896) (lf 9150566947541339553850) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906181) (lf 9529573388) (lf 128107668906181) (lf 128107668906181)) (lf 9150666052579048063144)) (node (node (lf 113811198828687) (lf 9371846792941266337816) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288703017) (lf 115459526557704) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 7231862348601457147924) (lf 122609439662223) (lf 122609439662223)) (lf 9445818464106941382832)) (node (node (lf 118209782145159) (lf 8855256897381701435422) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685107355) (lf 10805739540) (lf 12685107355) (lf 12685107355)) (node (lf 5973401625) (lf 1044950573277577252) (lf 5973401625) (lf 5973401625)) (lf 3383707)) (node (node (lf 86440483642843358226989070) (lf 9372026945722454507560) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1728707) (lf 17248600134) (lf 1728707) (lf 1728707)) (lf 14967038159) (lf 3211591))) (node (node (node (lf 92919001325703) (lf 6862900443329807499280) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 9372081006510169096264) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 129207314784459) (lf 891803990382395404) (lf 129207314784459) (lf 129207314784459)) (lf 1639378441600868428)) (node (node (lf 82209907429036952849072136) (lf 6862963500321660567580) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12550856885) (lf 141298250317836) (lf 12550856885) (lf 12550856885)) (node (lf 7583965201) (lf 130851816718356) (lf 7583965201) (lf 7583965201)) (lf 13872528070709319761976)) (node (node (lf 101715094446217) (lf 9371864810638310735902) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091067) (lf 909815645750247450) (lf 16980091067) (lf 16980091067)) (node (lf 9150562459341049888920) (lf 127554489745446) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3211543)) (node (node (lf 1319069) (lf 7600959373956556062766) (lf 1319069) (lf 1319069)) (node (lf 125907840311429) (lf 1157554862176436328) (lf 125907840311429) (lf 125907840311429)) (lf 1826977) (lf 3424597)))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (node (lf 1026919682362613892) (lf 8855337975369133785142) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118211393151111) (lf 8707538817509052563464) (lf 118211393151111) (lf 118211393151111)) (lf 15638241477)) (node (node (lf 1171595) (lf 7600959357463881646096) (lf 1171595) (lf 1171595)) (node (lf 59926403915789) (lf 9372081013107238862932) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 81373390077966) (lf 130306155323589) (lf 130306155323589)) (lf 69826572574799)) (node (node (lf 117108257235077) (lf 8043699236229295472668) (lf 117108257235077) (lf 117108257235077)) (node (lf 1396149973103861782) (lf 1157515273717448718) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 119311307530437) (lf 8560027925209495666714) (lf 119311307530437) (lf 119311307530437)) (lf 8523735103)) (node (node (lf 981871590655615114) (lf 9150368779262130241576) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325167) (lf 11007172644) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 14094516298) (lf 6241869853) (lf 6241869853)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583082487942) (lf 8043681238323460374586) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729259970569) (lf 945866981549621256) (lf 57729259970569) (lf 57729259970569)) (lf 66528037642313)) (node (node (lf 43433863553039) (lf 6862900447727854010392) (lf 43433863553039) (lf 43433863553039)) (node (lf 16040468655) (lf 725157614459142152) (lf 16040468655) (lf 16040468655)) (node (lf 131405666967755) (lf 1062964970310696974) (lf 131405666967755) (lf 131405666967755)) (lf 9372022478413690945710)) (node (node (lf 1252030385236410391) (lf 8043537107742221467678) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639129) (lf 1157515274120101908) (lf 12416639129) (lf 12416639129)) (node (lf 119311441649815) (lf 7305793448880598712356) (lf 119311441649815) (lf 119311441649815)) (lf 3227907)) (node (node (lf 990879889489084564) (lf 9298059825442386935848) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1548449) (lf 1157552660737228868) (lf 1548449) (lf 1548449)) (lf 1826911) (lf 3408193))) (node (node (node (lf 13745036271621) (lf 8043465042451602014224) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318121824393) (lf 9372026955618059157562) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 9932275724) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9150666052578913616040)) (node (node (lf 7600842271574581174410) (lf 9372026936926361485336) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7583703081) (lf 1157554855733985288) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 8781388850795878055956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16711852213)) (node (node (lf 963870386017198214) (lf 7822257243650597011486) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094124077) (lf 1157552657650221078) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 8707908128071660404772) (lf 8120901705) (lf 8120901705)) (lf 3244301)) (node (node (lf 122606218043535) (lf 8043618180232095678508) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953868503918762827780) (lf 1157554860163170378) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 14966972575) (lf 3457353))) (node (node (node (lf 92918464454789) (lf 7379454313390888255504) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745468555) (lf 9298122895628379537484) (lf 11745468555) (lf 11745468555)) (node (lf 8634058124478226456770) (lf 891820483057057804) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 139104127639725)) (node (node (lf 114910844559497) (lf 9371720694350722990108) (lf 114910844559497) (lf 114910844559497)) (node (lf 1523892) (lf 108862456250380) (lf 1523892) (lf 1523892)) (node (lf 14027448465) (lf 90170020102166) (lf 14027448465) (lf 14027448465)) (lf 136904835801273)) (node (node (lf 1269787) (lf 9298086841542593069086) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 1157552657918656538) (lf 12684992669) (lf 12684992669)) (node (lf 6107521051) (lf 945866985576153156) (lf 6107521051) (lf 6107521051)) (lf 3424537)) (node (node (lf 29140078370853) (lf 8043699246124900122670) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 17248878696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1810593) (lf 3440993)))) (node (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (node (lf 1324087980348211239) (lf 8855364996966898057270) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 7896134315035445444742) (lf 7231862342004387381256) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906676901)) (node (node (lf 1663115) (lf 9371864802941729341456) (lf 1663115) (lf 1663115)) (node (lf 15906250925) (lf 9372081014206750490710) (lf 15906250925) (lf 15906250925)) (node (lf 1062970472298815690) (lf 7453223274187839537166) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1648386740367253582)) (node (node (lf 117110136348821) (lf 9371873816738053865500) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819292311) (lf 909815644944941070) (lf 12819292311) (lf 12819292311)) (node (lf 121510330785941) (lf 107762474844186) (lf 121510330785941) (lf 121510330785941)) (lf 2105473)) (node (node (lf 1286173) (lf 7896026211044618059816) (lf 1286173) (lf 1286173)) (node (lf 499769) (lf 891803996489564198) (lf 499769) (lf 499769)) (node (lf 6241755165) (lf 129755928952906) (lf 6241755165) (lf 6241755165)) (lf 3309863))) (node (node (node (lf 9597689991) (lf 878304192388087836) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663461) (lf 8043699252721969889338) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 1071972169162801160) (lf 128106595147973) (lf 128106595147973)) (lf 1621357445551554600)) (node (node (lf 1216014783430656015) (lf 7895963151853741735960) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11745419407) (lf 725164211529007112) (lf 11745419407) (lf 11745419407)) (node (lf 131405666967695) (lf 127552879132686) (lf 131405666967695) (lf 131405666967695)) (lf 111225898279995991730552880)) (node (node (lf 87421443301511) (lf 6715398556030482104350) (lf 87421443301511) (lf 87421443301511)) (node (lf 16711622837) (lf 1157532866306408468) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 107763145932836) (lf 122609976533143) (lf 122609976533143)) (lf 3318163)) (node (node (lf 1302559) (lf 7896134297435675148328) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 17248583748) (lf 2105529) (lf 2105529)) (lf 6376054863) (lf 3522881))) (node (node (node (lf 40133852209157) (lf 6420169578360718196752) (lf 40133852209157) (lf 40133852209157)) (node (lf 128104447402121) (lf 8855365006862502707272) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 747687700647411724) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943819)) (node (node (lf 9346855575561) (lf 6420178592157042720796) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702673) (lf 88520215609356) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092016033906830) (lf 7305793440084505690132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 138555109966004)) (node (node (lf 31337759285257) (lf 9297996769550045495326) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074909) (lf 738678859909857306) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 130852890460196) (lf 14564384969) (lf 14564384969)) (lf 3293455)) (node (node (lf 8191210140627843104910) (lf 9298077842039919706156) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 17248632906) (lf 117111747322053) (lf 117111747322053)) (lf 761945) (lf 3260747))) (node (node (node (lf 110512261111941) (lf 9371702673355143708688) (lf 110512261111941) (lf 110512261111941)) (node (lf 12550791307) (lf 9372026965513663807564) (lf 12550791307) (lf 12550791307)) (node (lf 8634058124478159274122) (lf 115462009045004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139104396091597)) (node (node (lf 936845490254913672) (lf 6862999529118679597084) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 33538661720085) (lf 141302814277644) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948553) (lf 107762206408726) (lf 16174948553) (lf 16174948553)) (lf 8523849787)) (node (node (lf 50031738740763) (lf 8855401012569777553438) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 1157555956453589018) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066907) (lf 8707908145663846449220) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 1315079681179164676) (lf 9150512897748741242926) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 47834058006599) (lf 17248927854) (lf 47834058006599) (lf 47834058006599)) (lf 2105553) (lf 3539297)))) (node (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 8855401025763917086774) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 8560027915313891016712) (lf 1646665) (lf 1646665)) (lf 16040927463)) (node (node (lf 42334217805837) (lf 9372080975723843518480) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884133) (lf 9372063014101892137072) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 90169483231246) (lf 44535523106831) (lf 44535523106831)) (lf 140203907735759)) (node (node (lf 954862087519273109) (lf 9371927859933582409756) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8120639543) (lf 1157552657113350158) (lf 8120639543) (lf 8120639543)) (node (lf 14564368581) (lf 14094123034) (lf 14564368581) (lf 14564368581)) (lf 1056881)) (node (node (lf 33537051025421) (lf 7379535391378320605224) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 1157552658723962918) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 15570976872) (lf 16980353243) (lf 16980353243)) (lf 3506473))) (node (node (node (lf 10134610055) (lf 1144026468625399884) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 8855364999165921312826) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906183) (lf 129751499767816) (lf 128107668906183) (lf 128107668906183)) (lf 136905372803273)) (node (node (lf 96216999387271) (lf 8855256894083166552088) (lf 96216999387271) (lf 96216999387271)) (node (lf 16040452239) (lf 882794046778015752) (lf 16040452239) (lf 16040452239)) (node (lf 131406606491851) (lf 7231799298206673846292) (lf 131406606491851) (lf 131406606491851)) (lf 132507057856721)) (node (node (lf 118207768879239) (lf 8855220868584682405918) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228341787) (lf 1044923634168954900) (lf 4228341787) (lf 4228341787)) (node (lf 972895731106496662) (lf 945866983428669476) (lf 972895731106496662) (lf 972895731106496662)) (lf 3449251)) (node (node (lf 52228882915343) (lf 9371909852132142661672) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445588753034933305504) (lf 1157554859894734918) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 14967070935) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 7600761199080276983824) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289417) (lf 9150566955237920948296) (lf 128104984289417) (lf 128104984289417)) (node (lf 181425459003467) (lf 1044925280483049484) (lf 181425459003467) (lf 181425459003467)) (lf 68727060930637)) (node (node (lf 44531361898505) (lf 6862945485923151052828) (lf 44531361898505) (lf 44531361898505)) (node (lf 16174686381) (lf 141297310679052) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 111060607123476) (lf 7583965261) (lf 7583965261)) (lf 1135043460841767092)) (node (node (lf 84628054252200188107194376) (lf 8043681222930297585694) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107741) (lf 882794047985975322) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 8707755006783841157158) (lf 16711885013) (lf 16711885013)) (lf 3490065)) (node (node (lf 270365) (lf 9372080991117006307372) (lf 270365) (lf 270365)) (node (lf 117111478853765) (lf 130855977885806) (lf 117111478853765) (lf 117111478853765)) (lf 1827037) (lf 3457357))) (node (node (node (lf 110512261243017) (lf 7379481334988652527632) (lf 110512261243017) (lf 110512261243017)) (node (lf 102266259734666) (lf 8855419053356566134862) (lf 102266259734666) (lf 102266259734666)) (node (lf 59928551710733) (lf 127557442535436) (lf 59928551710733) (lf 59928551710733)) (lf 139104127393965)) (node (node (lf 46732801155093) (lf 7822257242551085383708) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058213) (lf 2105356) (lf 12685058213) (lf 12685058213)) (node (lf 981902380739748034) (lf 1062964970847567894) (lf 981902380739748034) (lf 981902380739748034)) (lf 1040475)) (node (node (lf 1270064576834289691) (lf 9298140884738121613342) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325111) (lf 882795697723179044) (lf 12819325111) (lf 12819325111)) (node (lf 8191345281055680184474) (lf 111063962566726) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391773)) (node (node (lf 125905692598437) (lf 9372026949020989390894) (lf 125905692598437) (lf 125905692598437)) (node (lf 179226167328839) (lf 891787497707765768) (lf 179226167328839) (lf 179226167328839)) (lf 1925349) (lf 3244397))))) (node (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 810742502202318980) (lf 9371864822732938641460) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 118210990497927) (lf 78074452492296) (lf 118210990497927) (lf 118210990497927)) (lf 128658297356482)) (node (node (lf 7379454317793767399558) (lf 9371765723749927010320) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417261) (lf 9372026966613175435342) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 15838576652) (lf 121509793849541) (lf 121509793849541)) (lf 9298226494919463764140)) (node (node (lf 99516339658901) (lf 9371783744745506291740) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058213) (lf 725164211931660302) (lf 12685058213) (lf 12685058213)) (node (lf 51132995510293) (lf 130851950936086) (lf 51132995510293) (lf 51132995510293)) (lf 16980484317)) (node (node (lf 120407194820747) (lf 7379481348182792060968) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819292319) (lf 1157552658589745188) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 130855172161606) (lf 6241869909) (lf 6241869909)) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 9372026953419035902006) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 8781397851398063046664) (lf 44535120453641) (lf 44535120453641)) (lf 15503777959)) (node (node (lf 1171471) (lf 8043483061248158040088) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 141303082745889) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330831) (lf 945866981952274446) (lf 61029271330831) (lf 61029271330831)) (lf 8855513644349823500462)) (node (node (lf 47830836387863) (lf 6862945487022662680606) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639513) (lf 725164212334313492) (lf 8120639513) (lf 8120639513)) (node (lf 52232641372183) (lf 7231871364596804927524) (lf 52232641372183) (lf 52232641372183)) (lf 3162371)) (node (node (lf 85837127663781805736230924) (lf 7600959370658021179432) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 1157533969039278148) (lf 2105535) (lf 2105535)) (lf 16980353229) (lf 3522871))) (node (node (node (lf 13356032135) (lf 6198790635077291409424) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824421) (lf 9298140900131284402234) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 747678904554258444) (lf 128106595131529) (lf 128106595131529)) (lf 8855486620552901755048)) (node (node (lf 6420178585566483398790) (lf 9371864807339775852568) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288702993) (lf 141301338144776) (lf 3288702993) (lf 3288702993)) (node (lf 131405532684431) (lf 7305649324896429572116) (lf 131405532684431) (lf 131405532684431)) (lf 9445818463007429755056)) (node (node (lf 819742003801809030) (lf 9371765731446508404766) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1564859) (lf 17248190484) (lf 1564859) (lf 1564859)) (node (lf 5973385289) (lf 1062964971787092004) (lf 5973385289) (lf 5973385289)) (lf 3178761)) (node (node (lf 86441664369572614550798350) (lf 9372062974519473537064) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 115462278225994) (lf 1613893) (lf 1613893)) (lf 17114587351) (lf 3227975))) (node (node (node (lf 110511187370119) (lf 7379409277394614468624) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034123400) (lf 8043708269816829296716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120410282221707) (lf 1044926379994693644) (lf 120410282221707) (lf 120410282221707)) (lf 1639371844329504812)) (node (node (lf 82209907429036952849055752) (lf 7379472334386467536924) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12483739828) (lf 91270269943820) (lf 12483739828) (lf 12483739828)) (node (lf 14027448525) (lf 7231862349700968775702) (lf 14027448525) (lf 14027448525)) (lf 16712016089)) (node (node (lf 7969822190145161576596) (lf 7896134291938117009438) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685058221) (lf 115459526705178) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 129753513033766) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 1319065) (lf 8855337970971087274030) (lf 1319065) (lf 1319065)) (node (lf 125908377182341) (lf 1071984265468428392) (lf 125908377182341) (lf 125908377182341)) (lf 1810649) (lf 3539285)))) (node (node (node (node (lf 106661890015364) (lf 3441009) (lf 106661890015364) (lf 106661890015364)) (node (lf 1026919682631049348) (lf 9150485880549023481910) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127007486173319) (lf 8781325793804024987656) (lf 127007486173319) (lf 127007486173319)) (lf 15638241445)) (node (node (lf 13624270987) (lf 7896107262643771342864) (lf 13624270987) (lf 13624270987)) (node (lf 11068532865974057410572) (lf 9150666042126304673878) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8707854109071898132676) (lf 82472901722126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826572574767)) (node (node (lf 117110136316053) (lf 8855355975473992138780) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639143) (lf 747686058359308302) (lf 12416639143) (lf 12416639143)) (node (lf 14564368595) (lf 90170288537626) (lf 14564368595) (lf 14564368595)) (lf 140754603065566)) (node (node (lf 981886983952629915) (lf 9371729708147047514152) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 17248321572) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 8707908148962381332554) (lf 8389369941) (lf 8389369941)) (lf 3326245))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981128999046) (lf 8855337977568157040698) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99135754527527676485861384) (lf 111059801817096) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 66528037642281)) (node (node (lf 43433863667727) (lf 8043492068447412797464) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 1157503178686709768) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 1071972169565454350) (lf 114912858300559) (lf 114912858300559)) (lf 62129856946281)) (node (node (lf 1252047977422454807) (lf 8855193846986918133790) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622839) (lf 747686058761961492) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631495) (lf 7453367401470543560740) (lf 122609976631495) (lf 122609976631495)) (lf 3260675)) (node (node (lf 8117414157133615939732) (lf 9371846801737359360040) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105533) (lf 1157554859760517188) (lf 2105533) (lf 2105533)) (lf 6376087639) (lf 3440961))) (node (node (node (lf 22541129293829) (lf 9371630615761105649680) (lf 22541129293829) (lf 22541129293829)) (node (lf 128104984289447) (lf 9372062984415078187066) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560226109437932765320) (lf 1044917583901540364) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040960235)) (node (node (lf 7600842271574581174406) (lf 9372062965723380514840) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7583703057) (lf 1071945231127920648) (lf 7583703057) (lf 7583703057)) (node (lf 8781587041621250719886) (lf 90169885884436) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16980287669)) (node (node (lf 963870386419851398) (lf 8043618172535514284062) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094124061) (lf 1157554856673509398) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 8781695104366632828964) (lf 5973286937) (lf 5973286937)) (lf 3326221)) (node (node (lf 7010483411371519295630) (lf 7527172396562072010796) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459208065542299652) (lf 1157555959674814538) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 17114587295) (lf 3162443))) (node (node (node (lf 110510650499205) (lf 7822176171160722800656) (lf 110510650499205) (lf 110510650499205)) (node (lf 12550774923) (lf 8855419052257054507084) (lf 12550774923) (lf 12550774923)) (node (lf 8043708269824413548682) (lf 115461874810892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 130307900154029)) (node (node (lf 936836693155233928) (lf 6862972507520915324956) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1523894) (lf 14094180364) (lf 1523894) (lf 1523894)) (node (lf 14027432137) (lf 91269531746326) (lf 14027432137) (lf 14027432137)) (lf 1153058409375531192)) (node (node (lf 32437673631771) (lf 9371873817837565493278) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091053) (lf 1062938033081122842) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439179) (lf 8781560013969997512772) (lf 121510733439179) (lf 121510733439179)) (lf 3490073)) (node (node (lf 10773132750418941878276) (lf 9298077843139431333934) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8412670170696942895236) (lf 1157555961956515948) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1777873) (lf 3473761)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 161631296618535) (lf 9150512902146787754038) (lf 161631296618535) (lf 161631296618535)) (node (lf 8486430125394151096454) (lf 7305649318299359805448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1876165)) (node (node (lf 24740957921293) (lf 8043708236831480463376) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218149) (lf 9150666044325327929434) (lf 15906218149) (lf 15906218149)) (node (lf 1062970472097464516) (lf 945846091231035406) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1648379043718479918)) (node (node (lf 117110136283269) (lf 8855419025868775440412) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282290327) (lf 1157536164438687758) (lf 12282290327) (lf 12282290327)) (node (lf 14295916741) (lf 945864783734292506) (lf 14295916741) (lf 14295916741)) (lf 1056895)) (node (node (lf 15944730714125) (lf 8855256902879259574312) (lf 15944730714125) (lf 15944730714125)) (node (lf 499761) (lf 909818394999078950) (lf 499761) (lf 499761)) (node (lf 8389369885) (lf 130855440597066) (lf 8389369885) (lf 8389369885)) (lf 3326247))) (node (node (node (lf 10134560903) (lf 878304192522305566) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 9298077849736501100602) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 14093975560) (lf 110514274869385) (lf 110514274869385)) (lf 136904835915977)) (node (node (lf 1216014783430770703) (lf 8043537104443686584344) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16040452263) (lf 1157509775756574728) (lf 16040452263) (lf 16040452263)) (node (lf 122609439695047) (lf 129751902421006) (lf 122609439695047) (lf 122609439695047)) (lf 111225898279994892218925104)) (node (node (lf 100615985504407) (lf 7379481342685233922078) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416524441) (lf 891801246838079508) (lf 12416524441) (lf 12416524441)) (node (lf 999917878962176198) (lf 7453376408669798318116) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326211)) (node (node (lf 17044242358287) (lf 8855364989270316662824) (lf 17044242358287) (lf 17044242358287)) (node (lf 1450145) (lf 1157536168196784198) (lf 1450145) (lf 1450145)) (lf 8523604055) (lf 3547567))) (node (node (node (lf 40134925950981) (lf 6641530507245635469328) (lf 40134925950981) (lf 40134925950981)) (node (lf 128104984289445) (lf 9150512912042392404040) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 882795691481792524) (lf 1663051) (lf 1663051)) (lf 1958123)) (node (node (lf 26939175854093) (lf 6862900449926877265948) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686383) (lf 141296773742604) (lf 16174686383) (lf 16174686383)) (node (lf 5436465229) (lf 7453367392674450538516) (lf 5436465229) (lf 5436465229)) (lf 138555109834932)) (node (node (lf 48929945329673) (lf 9371783745845017919518) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107765) (lf 1157515274522755098) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 7305793449980110340134) (lf 16711885015) (lf 16711885015)) (lf 3408145)) (node (node (lf 8191210140627843072142) (lf 9371864818334892130348) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840344261) (lf 127557443002472) (lf 125907840344261) (lf 125907840344261)) (lf 761937) (lf 3293515))) (node (node (node (lf 92919001391241) (lf 7379472327789397770256) (lf 92919001391241) (lf 92919001391241)) (node (lf 15772115119) (lf 9298276018015710412876) (lf 15772115119) (lf 15772115119)) (node (lf 1679437) (lf 1044943972181000204) (lf 1679437) (lf 1679437)) (lf 139104396091565)) (node (node (lf 1220629) (lf 9371765730346996776988) (lf 1220629) (lf 1220629)) (node (lf 11363464596172608667668) (lf 141303082745868) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027399313) (lf 945864783465857046) (lf 14027399313) (lf 14027399313)) (lf 1024091)) (node (node (lf 1270046982769180699) (lf 9371909846634584522782) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228309023) (lf 10805788698) (lf 4228309023) (lf 4228309023)) (node (lf 122610245001371) (lf 127556503011396) (lf 122610245001371) (lf 122610245001371)) (lf 3244315)) (node (node (lf 1315079681447600132) (lf 9298086850338686091310) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1468220762757857351) (lf 666607512983797768) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1712289) (lf 3309929)))) (node (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 96218610196615) (lf 9150548930943806783542) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453701) (lf 8781388844198808289288) (lf 44535120453701) (lf 44535120453701)) (lf 15638257863)) (node (node (lf 9887652997286160605188) (lf 5829873772398985314328) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1062952877965025444) (lf 9372081028500401651824) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 61028197556295) (lf 91268994875406) (lf 61028197556295) (lf 61028197556295)) (lf 140203907735727)) (node (node (lf 954862087250813060) (lf 9372026939125384740892) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825639449) (lf 1157554856136638478) (lf 3825639449) (lf 3825639449)) (node (lf 14832804037) (lf 8707908122574102265882) (lf 14832804037) (lf 14832804037)) (lf 2105599)) (node (node (lf 51129237069837) (lf 8043618178033072422952) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564861) (lf 1157554857747251238) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 15839412332) (lf 14832853149) (lf 14832853149)) (lf 3391789))) (node (node (node (lf 11208351879) (lf 1144046259834699888) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 8043735281518988918842) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 738668406630367244) (lf 119310502125705) (lf 119310502125705)) (lf 136905372803241)) (node (node (lf 113809185431687) (lf 9150404799263056248856) (lf 113809185431687) (lf 113809185431687)) (node (lf 8781505959783715618958) (lf 1157532865501102088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 82473304375316) (lf 122609439694991) (lf 122609439694991)) (lf 132507057856689)) (node (node (lf 118209782161559) (lf 6862999530218191224862) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371881811994) (lf 1157552657516003348) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 999917878962077846) (lf 8560199067492894195748) (lf 999917878962077846) (lf 999917878962077846)) (lf 3482023)) (node (node (lf 52231030431771) (lf 8855419032465845207080) (lf 52231030431771) (lf 52231030431771)) (node (lf 1614019) (lf 1071965573770756166) (lf 1614019) (lf 1614019)) (lf 14967070927) (lf 3293509))) (node (node (node (lf 40134926082057) (lf 8043483056850111528976) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 9298239987019668127816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181425459019851) (lf 1071946878649925644) (lf 181425459019851) (lf 181425459019851)) (lf 68727060930605)) (node (node (lf 44531361882121) (lf 7379454319987958022172) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879653521) (lf 88521021014028) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 14094073876) (lf 5436448785) (lf 5436448785)) (lf 1693423836756508728)) (node (node (lf 84122774184073) (lf 9150485867354883948574) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107381) (lf 1157532866709061658) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 111061815083046) (lf 14564368537) (lf 14564368537)) (lf 3522833)) (node (node (lf 270361) (lf 7379517380278345973806) (lf 270361) (lf 270361)) (node (lf 125907571875973) (lf 141303217799278) (lf 125907571875973) (lf 125907571875973)) (lf 1827033) (lf 3490125))) (node (node (node (lf 6198790635083801870468) (lf 7600842263873569800208) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128655344124076) (lf 9298140911126400680014) (lf 128655344124076) (lf 128655344124076)) (node (lf 59928551661581) (lf 130855977467916) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007368016167116)) (node (node (lf 46732801187861) (lf 8043618171436002656284) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548469) (lf 725160913396727822) (lf 1548469) (lf 1548469)) (node (lf 117661972979906) (lf 14094090262) (lf 117661972979906) (lf 117661972979906)) (lf 1040443)) (node (node (lf 102815008792731) (lf 9371927861033094037534) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 891802896977936420) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867162) (lf 14094483526) (lf 999920078253867162) (lf 999920078253867162)) (lf 3440925)) (node (node (lf 99517145063557) (lf 9372062977818008420398) (lf 99517145063557) (lf 99517145063557)) (node (lf 118211393167559) (lf 115457847820296) (lf 118211393167559) (lf 118211393167559)) (lf 1876163) (lf 3309933))))) (node (node (node (node (node (lf 1138821) (lf 3342703) (lf 1138821) (lf 1138821)) (node (lf 1026919682631073957) (lf 9372026952319524274228) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127007083520135) (lf 81372987424776) (lf 127007083520135) (lf 127007083520135)) (lf 15906709733)) (node (node (lf 7379454317793767399556) (lf 8043618164838932889616) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055082509) (lf 9372081009808703979598) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 15972810764) (lf 130305886871749) (lf 130305886871749)) (lf 9298240007367613317292)) (node (node (lf 117108525703317) (lf 7527172387765978988572) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148056213) (lf 1157509776159227918) (lf 12148056213) (lf 12148056213)) (node (lf 1531274456747122708) (lf 7231862351899992031258) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 1153060608667254972)) (node (node (lf 120409073901723) (lf 7600842277067709333544) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325175) (lf 1157554857613033508) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 1044950575827714122) (lf 6241869901) (lf 6241869901)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 819750800968704134) (lf 9372062982216054931510) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 48933166964745) (lf 945864782526332936) (lf 48933166964745) (lf 48933166964745)) (lf 1071984270166769830)) (node (node (lf 25840603766799) (lf 9371648634557661675544) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702695) (lf 88519812939784) (lf 11879702695) (lf 11879702695)) (node (lf 100948774286038799349235726) (lf 111060204470286) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9372026984762365821102)) (node (node (lf 47832447000599) (lf 7379454321087469649950) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 1157509776561881108) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 7305658340891777351716) (lf 119311441748167) (lf 119311441748167)) (lf 3187075)) (node (node (lf 121508719730843) (lf 8043681228427855724584) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548473) (lf 909834887673495620) (lf 1548473) (lf 1548473)) (lf 14832738461) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 6715299469142098378768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 9371927876426256826426) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 882786895388639244) (lf 128107132035209) (lf 128107132035209)) (lf 9150634525732254580904)) (node (node (lf 7600770206283894702214) (lf 8855401009271242670104) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583703085) (lf 1044923633363648520) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491791) (lf 945846091633688596) (lf 131406606491791) (lf 131406606491791)) (lf 16980582613)) (node (node (lf 963857191877664902) (lf 7379535385880762466334) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819325083) (lf 1157515274254319638) (lf 12819325083) (lf 12819325083)) (node (lf 8120901717) (lf 1071972171041849380) (lf 8120901717) (lf 8120901717)) (lf 3211529)) (node (node (lf 86441664369572614550765582) (lf 9372080988917983051816) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 46734412161093) (lf 141301338685514) (lf 46734412161093) (lf 46734412161093)) (lf 14967038111) (lf 3293511))) (node (node (node (lf 110512261111943) (lf 8043492064049366286352) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118009301034107016) (lf 8855365009061525962828) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 129207314800843) (lf 1071947978161569804) (lf 129207314800843) (lf 129207314800843)) (lf 132507057873101)) (node (node (lf 97316511015049) (lf 8043555121041219354652) (lf 97316511015049) (lf 97316511015049)) (node (lf 12483739828) (lf 107762944606220) (lf 12483739828) (lf 12483739828)) (node (lf 14027448521) (lf 945846091767906326) (lf 14027448521) (lf 14027448521)) (lf 16712016057)) (node (node (lf 7969822190145161576584) (lf 8043708244528061857822) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685058205) (lf 141301338292250) (lf 12685058205) (lf 12685058205)) (node (lf 6241869899) (lf 8560181070686570725444) (lf 6241869899) (lf 6241869899)) (lf 3326231)) (node (node (lf 1319057) (lf 9150485876150976970798) (lf 1319057) (lf 1319057)) (node (lf 8412670172896167502018) (lf 1157555961688080488) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1810641) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 9371846809433940754486) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 82472499068936) (lf 127008023044231) (lf 127008023044231)) (lf 1941733)) (node (node (lf 1269899) (lf 9150485859658302554128) (lf 1269899) (lf 1269899)) (node (lf 90673421238059478307602444) (lf 9372026971011221946454) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990906280989769924) (lf 84671925010446) (lf 990906280989769924) (lf 990906280989769924)) (lf 62129856700463)) (node (node (lf 99516339626117) (lf 9371864809538799108124) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639127) (lf 882794047180668942) (lf 12416639127) (lf 12416639127)) (node (lf 121510330785989) (lf 91269800181786) (lf 121510330785989) (lf 121510330785989)) (lf 140754602934462)) (node (node (lf 981886983818403978) (lf 7379517376979811090472) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 516153) (lf 882796797234806822) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 8781695125257353756746) (lf 6241820701) (lf 6241820701)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 9150485882748046737466) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614661) (lf 1044950571398529032) (lf 114912455614661) (lf 114912455614661)) (lf 62129453998121)) (node (node (lf 1215997190170869775) (lf 8855148807692109463576) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 131403519221927) (lf 725160912994074632) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967751) (lf 14094024718) (lf 131405666967751) (lf 131405666967751)) (lf 62129856946257)) (node (node (lf 1252047979033067543) (lf 6862963501421172195358) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416622761) (lf 1157516373631746068) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631447) (lf 945863684893736996) (lf 122609976631447) (lf 122609976631447)) (lf 3285391)) (node (node (lf 990895282853224602) (lf 9298077839840896450600) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515697) (lf 1157555959272161348) (lf 1515697) (lf 1515697)) (lf 8523604059) (lf 3473729))) (node (node (node (lf 40133315338245) (lf 5829873768000938803216) (lf 40133315338245) (lf 40133315338245)) (node (lf 101716168335497) (lf 9372080998813587701818) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262138234951729288) (lf 1062931982679457804) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726091)) (node (node (lf 7600842271574514024582) (lf 9372080980121890029592) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702701) (lf 10805641224) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297806) (lf 7231871355800711905300) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 15369674933)) (node (node (lf 1253401) (lf 8855274911780210950174) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 10805755926) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 127554355527716) (lf 8120901657) (lf 8120901657)) (lf 3211535)) (node (node (lf 8191075032088930599054) (lf 7600977387255553949740) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1459212463588810756) (lf 13556596769) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 778333) (lf 3195211))) (node (node (node (lf 92919001325701) (lf 7895963147455695224848) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772115117) (lf 9298140910026889052236) (lf 15772115117) (lf 15772115117)) (node (lf 8634004080183119200394) (lf 1071964470836232204) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507057823949)) (node (node (lf 936845490254913678) (lf 7600842270470639566876) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1482805) (lf 17248698380) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 945863683954212886) (lf 16174948557) (lf 16174948557)) (lf 1040509)) (node (node (lf 50029859676187) (lf 8043735266125826129950) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091037) (lf 1157554856941944858) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439131) (lf 111063828348996) (lf 121510733439131) (lf 121510733439131)) (lf 3522841)) (node (node (lf 1315079681447624741) (lf 8043708253324154880046) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412670172895966150788) (lf 17248911468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2105561) (lf 3490145)))) (node (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 161631833489447) (lf 9371873831031705026614) (lf 161631833489447) (lf 161631833489447)) (node (lf 8486466154191170060422) (lf 7453223270889304653832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1876133)) (node (node (lf 42333143965709) (lf 9372026932528314974224) (lf 42333143965709) (lf 42333143965709)) (node (lf 15906349229) (lf 9372026973210245202010) (lf 15906349229) (lf 15906349229)) (node (lf 1062970472298815684) (lf 8560027918612425900046) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1648386740299874350)) (node (node (lf 810733705035423876) (lf 9150566931048665137180) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 855785096552431766) (lf 115459526606862) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 117112149942421) (lf 108861986488346) (lf 117112149942421) (lf 117112149942421)) (lf 1056893)) (node (node (lf 33537051025429) (lf 9150404808059149271080) (lf 33537051025429) (lf 33537051025429)) (node (lf 466993) (lf 115459862306854) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 1062977069502005352) (lf 14832853205) (lf 14832853205)) (lf 3424553))) (node (node (node (lf 11208302727) (lf 1144021519950659638) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 9371864826031473524794) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 8707908112678497615880) (lf 128107132035271) (lf 128107132035271)) (lf 128108608430249)) (node (node (lf 96216999387275) (lf 8855193843688383250456) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819226767) (lf 738678858701897736) (lf 12819226767) (lf 12819226767)) (node (lf 131405532717255) (lf 130851414065166) (lf 131405532717255) (lf 131405532717255)) (lf 132507192107241)) (node (node (lf 118208171548823) (lf 7600842271570151194654) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622809) (lf 909815645347594260) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 8781541981979301953572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3350935)) (node (node (lf 34636696870935) (lf 9150512894450206359592) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105521) (lf 1044943976006484038) (lf 2105521) (lf 2105521)) (lf 6376054815) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 6862891436130552741904) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160357) (lf 9298122893429356281928) (lf 128105521160357) (lf 128105521160357)) (node (lf 1486237360290627659) (lf 909817289648668684) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1925323)) (node (node (lf 44531361898509) (lf 9150296715071022415900) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879686313) (lf 88520618311692) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 107762072190996) (lf 7583965263) (lf 7583965263)) (lf 136354744402100)) (node (node (lf 84628054252200188107210772) (lf 7600959365160463040542) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094009373) (lf 747686059164614682) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 8781532975879558823974) (lf 14564384921) (lf 14564384921)) (lf 3440913)) (node (node (lf 1318945) (lf 8043708252224643252268) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 141302815146088) (lf 112713432342661) (lf 112713432342661)) (lf 729169) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 8043555114444149587984) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772016779) (lf 9372062994310682837068) (lf 15772016779) (lf 15772016779)) (node (lf 59928551710789) (lf 13288128524) (lf 59928551710789) (lf 59928551710789)) (lf 132507057627309)) (node (node (lf 29139004497941) (lf 7379535384781250838556) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622757) (lf 141303216979980) (lf 12416622757) (lf 12416622757)) (node (lf 16174948497) (lf 108861718052886) (lf 16174948497) (lf 16174948497)) (lf 1024059)) (node (node (lf 1270064574955225115) (lf 8855419026968287068190) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341879) (lf 17248239642) (lf 8523341879) (lf 8523341879)) (node (lf 120410684874907) (lf 129755526299716) (lf 120410684874907) (lf 120410684874907)) (lf 3277083)) (node (node (lf 99517413531813) (lf 9371873826633658515502) (lf 99517413531813) (lf 99517413531813)) (node (lf 179225630408775) (lf 738665108095467528) (lf 179225630408775) (lf 179225630408775)) (lf 9445732885817342951584) (lf 3342697)))) (node (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 127005338443943) (lf 9371909859828724056118) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964805) (lf 90169080578056) (lf 48933166964805) (lf 48933166964805)) (lf 15638257831)) (node (node (lf 9887797112474236461060) (lf 6198808653873847435288) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1433647) (lf 9372081032898448162936) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 945863683417341966) (lf 43435743043599) (lf 43435743043599)) (lf 131407143362735)) (node (node (lf 954862087519248516) (lf 9372062967922403770396) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120639541) (lf 1157555955648282638) (lf 8120639541) (lf 8120639541)) (node (lf 14295802005) (lf 127553684439066) (lf 14295802005) (lf 14295802005)) (lf 2105597)) (node (node (lf 51129237020685) (lf 8855274917277769089064) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564857) (lf 11141390374) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 15973630062) (lf 14832804045) (lf 14832804045)) (lf 3457325))) (node (node (node (lf 13355835527) (lf 1144052856904466556) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 9371909862027747311674) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 882783596853706764) (lf 128106595147913) (lf 128106595147913)) (lf 132506789159081)) (node (node (lf 113811198713999) (lf 9371765728147973521432) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288719377) (lf 891801246032773128) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717199) (lf 6051225691885624573972) (lf 131405532717199) (lf 131405532717199)) (lf 9445818464107210014928)) (node (node (lf 100615985488007) (lf 8043591150937750011934) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548475) (lf 1157554856539291668) (lf 1548475) (lf 1548475)) (node (lf 999917328870719638) (lf 8781559996377811468324) (lf 999917328870719638) (lf 999917328870719638)) (lf 3514795)) (node (node (lf 34636696838159) (lf 9150566937645734903848) (lf 34636696838159) (lf 34636696838159)) (node (lf 1630403) (lf 1157555959406379078) (lf 1630403) (lf 1630403)) (lf 17114587355) (lf 3342661))) (node (node (node (lf 9740205152083120300036) (lf 9371648630159615164432) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8560118009301034123428) (lf 9372026963314640552008) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 120410416455883) (lf 11006148620) (lf 120410416455883) (lf 120410416455883)) (lf 62129722466349)) (node (node (lf 44533509398537) (lf 8043537106642709839900) (lf 44533509398537) (lf 44533509398537)) (node (lf 16174686377) (lf 141297579147276) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 8707908119275567382548) (lf 7583965257) (lf 7583965257)) (lf 1693423836756377656)) (node (node (lf 101715094462601) (lf 8043699237328807100446) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107373) (lf 891801247240732698) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 14094221350) (lf 14564270233) (lf 14564270233)) (lf 3178773)) (node (node (lf 270353) (lf 7896026214343152943150) (lf 270353) (lf 270353)) (node (lf 125908377247941) (lf 1720481) (lf 125908377247941) (lf 125908377247941)) (lf 1827025) (lf 3359055))) (node (node (node (lf 7379382255801213173892) (lf 8043564121643404345360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128654538801290) (lf 9371927887421373104206) (lf 128654538801290) (lf 128654538801290)) (node (lf 100344827939109294114897932) (lf 1720332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9298240007368016167084)) (node (node (lf 10182981046451145187332) (lf 8855274910680699322396) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12148056213) (lf 1157506477624295438) (lf 12148056213) (lf 12148056213)) (node (lf 119860996235458) (lf 8707908120375079010326) (lf 119860996235458) (lf 119860996235458)) (lf 8523571259)) (node (node (lf 102814874558603) (lf 9298239963929923944478) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325087) (lf 909817295487451172) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253801626) (lf 8707908146763358076998) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490077)) (node (node (lf 125906229469349) (lf 9372080992216517935150) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007486189767) (lf 1044909887320064008) (lf 127007486189767) (lf 127007486189767)) (lf 1925351) (lf 3342701))))) (node (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 1026915284316102788) (lf 9372080995515052818484) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023109831) (lf 8559964864919107715080) (lf 127008023109831) (lf 127008023109831)) (lf 1908965)) (node (node (lf 10403045515) (lf 7527172381168909221904) (lf 10403045515) (lf 10403045515)) (node (lf 33538124849165) (lf 9372026969911710318676) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629963) (lf 6051198666989325418510) (lf 130306960629963) (lf 130306960629963)) (lf 1957999)) (node (node (lf 99516071190661) (lf 9371846795140289593372) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 738678859104550926) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429617172) (lf 945846092036341786) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 8523735135)) (node (node (lf 837756402579759242) (lf 8855220874082240544808) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819226783) (lf 1157555957124677668) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 1071972173591986250) (lf 8389369947) (lf 8389369947)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531660455) (lf 9372080996614564446262) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259986953) (lf 108860778528776) (lf 57729259986953) (lf 57729259986953)) (lf 1908841)) (node (node (lf 43432789811215) (lf 6198817661073102192664) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702671) (lf 141296371073032) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300615) (lf 1044950571801182222) (lf 114912858300615) (lf 114912858300615)) (lf 9372026984762097385646)) (node (node (lf 47832447049751) (lf 7895963155152276619294) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 738678859507204116) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748119) (lf 91270471270436) (lf 119311441748119) (lf 119311441748119)) (lf 3195139)) (node (node (lf 846764701413228692) (lf 8855337967672552390696) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1548465) (lf 115461875572804) (lf 1548465) (lf 1548465)) (lf 16980353181) (lf 3350935))) (node (node (node (lf 1122313) (lf 6862873421732043227152) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 9150666026733141884986) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 115458653192204) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9150666052579047833768)) (node (node (lf 7600842263877932630150) (lf 9371909843336049639448) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288670225) (lf 1157552656710696968) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297862) (lf 8560027921910960783380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16980582581)) (node (node (lf 963870386419859607) (lf 7527109338470707314718) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1532059) (lf 882794047717539862) (lf 1532059) (lf 1532059)) (node (lf 5973385241) (lf 14094204964) (lf 5973385241) (lf 5973385241)) (lf 3178765)) (node (node (lf 87421577519247) (lf 9371765739143089799212) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459212463857270853) (lf 1157552661139882058) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 17114587343) (lf 3342663))) (node (node (node (lf 84122371432581) (lf 9371657637358869921808) (lf 84122371432581) (lf 84122371432581)) (node (lf 12550791341) (lf 9298086866831360507980) (lf 12550791341) (lf 12550791341)) (node (lf 120410416439435) (lf 11140382732) (lf 120410416439435) (lf 120410416439435)) (lf 132507057873069)) (node (node (lf 114908697059465) (lf 9297933718055750565916) (lf 114908697059465) (lf 114908697059465)) (node (lf 1491124) (lf 141300398063628) (lf 1491124) (lf 1491124)) (node (lf 16174948559) (lf 8560027923010472411158) (lf 16174948559) (lf 16174948559)) (lf 16711884985)) (node (node (lf 7969822190145161560200) (lf 8855364983772758523934) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16980091061) (lf 1044923634571608090) (lf 16980091061) (lf 16980091061)) (node (lf 6241869851) (lf 108864805060676) (lf 6241869851) (lf 6241869851)) (lf 3408153)) (node (node (lf 1351717) (lf 7600977388355065577518) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 15570575464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2105565) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 9371864823832450269238) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489772093634) (lf 84671522357256) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 15906676933)) (node (node (lf 13624369291) (lf 8043699229632225706000) (lf 13624369291) (lf 13624369291)) (node (lf 11879686309) (lf 9372062999808240975958) (lf 11879686309) (lf 11879686309)) (node (lf 1062963875027697860) (lf 7231862345302922264590) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 69826438094895)) (node (node (lf 117108525670533) (lf 8043708243428550230044) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819292327) (lf 891801246435426318) (lf 12819292327) (lf 12819292327)) (node (lf 14832804051) (lf 945863684222648346) (lf 14832804051) (lf 14832804051)) (lf 1153061708313116862)) (node (node (lf 981886983952621706) (lf 7600878305864728363048) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 516145) (lf 1157532867514368038) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 127556905664586) (lf 8389369933) (lf 8389369933)) (lf 3211559))) (node (node (node (lf 882795696851320965) (lf 3539325) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1384489) (lf 7600977394952135344186) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 1062964969908043784) (lf 119310502125765) (lf 119310502125765)) (lf 66527500509225)) (node (node (lf 1216014782356914191) (lf 6715371531134182948888) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12819226791) (lf 1157506477221642248) (lf 12819226791) (lf 12819226791)) (node (lf 114912858267791) (lf 8707908115977032499214) (lf 114912858267791) (lf 114912858267791)) (lf 111225898279995991998988336)) (node (node (lf 1252047979033116695) (lf 8043555122140730982430) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622745) (lf 882794047583322132) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 8781532974780047196196) (lf 118211661586583) (lf 118211661586583)) (lf 3293443)) (node (node (lf 990895282853224596) (lf 9371864816135868874792) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1515681) (lf 13154656324) (lf 1515681) (lf 1515681)) (lf 6376087583) (lf 3506497))) (node (node (node (lf 22541666164741) (lf 6198808649475800924176) (lf 22541666164741) (lf 22541666164741)) (node (lf 128105521160359) (lf 9371864833728054919240) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 10334978060) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1941739)) (node (node (lf 1187857) (lf 6346391615862070296604) (lf 1187857) (lf 1187857)) (node (lf 11879702697) (lf 17248092168) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125265038) (lf 91269397528596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 138555109966036)) (node (node (lf 13745439023113) (lf 9150422816960100646942) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 17248206870) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 129753378816036) (lf 14564384981) (lf 14564384981)) (lf 3244303)) (node (node (lf 8191210140627843104918) (lf 8043699245025388494892) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459212463857246212) (lf 13557047370) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 778329) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 8043537100045640073232) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772000395) (lf 9298239989218691383372) (lf 15772000395) (lf 15772000395)) (node (lf 8634058123378647646346) (lf 13153894412) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132507057823917)) (node (node (lf 7674638256168252850312) (lf 9371729701549977747484) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 31339638464533) (lf 127554154201100) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432081) (lf 8560172038198548529174) (lf 14027432081) (lf 14027432081)) (lf 8523849819)) (node (node (lf 50031738724379) (lf 8043744273325080887326) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 1071945232335880218) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 14094467140) (lf 122610245066955) (lf 122610245066955)) (lf 3162395)) (node (node (lf 1315075283132653572) (lf 8855364992568851546158) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1630279) (lf 15973228654) (lf 1630279) (lf 1630279)) (lf 1777825) (lf 3514795)))) (node (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 161631833538599) (lf 9371900852629469298742) (lf 161631833538599) (lf 161631833538599)) (node (lf 8486466157489704943750) (lf 945846090828382216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15369543845)) (node (node (lf 42334217707533) (lf 9372062961325334003728) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577765) (lf 9298276037806919712880) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 8781388847497343172622) (lf 1695823) (lf 1695823)) (lf 132507192058063)) (node (node (lf 954848893111279748) (lf 9298140883638609985564) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1515577) (lf 1044923633766301710) (lf 1515577) (lf 1515577)) (node (lf 14295916693) (lf 111061009776666) (lf 14295916693) (lf 14295916693)) (lf 1056889)) (node (node (lf 51129237069845) (lf 9371765736944066543656) (lf 51129237069845) (lf 51129237069845)) (node (lf 1056825) (lf 1044926383820439590) (lf 1056825) (lf 1056825)) (node (lf 14832853197) (lf 1071984268756762728) (lf 14832853197) (lf 14832853197)) (lf 3457321))) (node (node (node (lf 13355786375) (lf 981891933633462330) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 8043708259921224646714) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 8781713103371979554824) (lf 114912455614601) (lf 114912455614601)) (lf 128108474212521)) (node (node (lf 113809185431691) (lf 7600842268271616311320) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040583343) (lf 747686057956655112) (lf 16040583343) (lf 16040583343)) (node (lf 113813078204559) (lf 6051207677487115059220) (lf 113813078204559) (lf 113813078204559)) (lf 132507192074417)) (node (node (lf 100615582834823) (lf 8043564129339985739806) (lf 100615582834823) (lf 100615582834823)) (node (lf 1531963) (lf 115459526656020) (lf 1531963) (lf 1531963)) (node (lf 999917878962176150) (lf 108862657576996) (lf 999917878962176150) (lf 999917878962176150)) (lf 3416479)) (node (node (lf 52228882915351) (lf 9298122875837170237480) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105505) (lf 1157552660871446598) (lf 2105505) (lf 2105505)) (lf 8523603999) (lf 3195205))) (node (node (node (lf 40133852274697) (lf 7379400270195359711248) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447385737) (lf 8855419050058031251528) (lf 128104447385737) (lf 128104447385737)) (node (lf 181424653697099) (lf 115459727065100) (lf 181424653697099) (lf 181424653697099)) (lf 1941613)) (node (node (lf 26939175854089) (lf 9371657643955939688476) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686289) (lf 141297176444940) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 108861583835156) (lf 5436465169) (lf 5436465169)) (lf 138553767657652)) (node (node (lf 84628054252200188107210760) (lf 7896107270340352737310) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107757) (lf 1157516374034399258) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 107763280150566) (lf 14564368585) (lf 14564368585)) (lf 3457297)) (node (node (lf 270367) (lf 9372026947921477763116) (lf 270367) (lf 270367)) (node (lf 125908377215173) (lf 141303083581548) (lf 125908377215173) (lf 125908377215173)) (lf 106390194915959185433296928) (lf 3391821))) (node (node (node (lf 110512261177481) (lf 9371720687753653223440) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772115083) (lf 9372081008709192351820) (lf 15772115083) (lf 15772115083)) (node (lf 42336231399437) (lf 13556596748) (lf 42336231399437) (lf 42336231399437)) (lf 130307497500845)) (node (node (lf 46731190542357) (lf 7527109337371195686940) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515701) (lf 1318924) (lf 1515701) (lf 1515701)) (node (lf 120410953392339) (lf 111060741341206) (lf 120410953392339) (lf 120410953392339)) (lf 8389353531)) (node (node (lf 1270064576834273307) (lf 9150566932148176764958) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8523341855) (lf 747687708901818404) (lf 8523341855) (lf 8523341855)) (node (lf 999920078253867210) (lf 130855037943876) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326235)) (node (node (lf 95119098552453) (lf 9150666020136072118318) (lf 95119098552453) (lf 95119098552453)) (node (lf 179226167279687) (lf 882780298318807048) (lf 179226167279687) (lf 179226167279687)) (lf 1892581) (lf 3195245)))) (node (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 127005875314855) (lf 9371927874227233570870) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 7231871349203642138632) (lf 57729259987013) (lf 57729259987013)) (lf 16040911047)) (node (node (lf 9887797121270329483268) (lf 6862891440528599253016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189316623) (lf 10805583884) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197556239) (lf 107761669537806) (lf 61028197556239) (lf 61028197556239)) (lf 9372026984762366017742)) (node (node (lf 1237015) (lf 9372080982320913285148) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 10805690382) (lf 3825541145) (lf 3825541145)) (node (lf 8117540287063797563540) (lf 129752707727386) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2105593)) (node (node (lf 85837127663781805736280084) (lf 9150422822457658785832) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 17248337958) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 130857453863016) (lf 16980353237) (lf 16980353237)) (lf 3506477))) (node (node (node (lf 11208417415) (lf 5756068777307456864272) (lf 11208417415) (lf 11208417415)) (node (lf 89464347826477860678582280) (lf 8855419042361449857082) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 115458250489868) (lf 128107132035269) (lf 128107132035269)) (lf 9150666052579048063176)) (node (node (lf 113811198697607) (lf 8043618169236979400728) (lf 113811198697607) (lf 113811198697607)) (node (lf 7583703087) (lf 1157533965012746248) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491847) (lf 84672327663636) (lf 131406606491847) (lf 131406606491847)) (lf 9445818464107209818288)) (node (node (lf 118209782210711) (lf 7379517371482252951582) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107355) (lf 1071945231933227028) (lf 12685107355) (lf 12685107355)) (node (lf 8120901719) (lf 111061680865316) (lf 8120901719) (lf 8120901719)) (lf 3547567)) (node (node (lf 52228882882575) (lf 9298239969427482083368) (lf 52228882882575) (lf 52228882882575)) (node (lf 1663171) (lf 13288874054) (lf 1663171) (lf 1663171)) (lf 14967070879) (lf 3162439))) (node (node (node (lf 9740205152083657170948) (lf 6198817656675055681552) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8560081976655523119240) (lf 9372062992111659581512) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 113813212455051) (lf 882796790993436684) (lf 113813212455051) (lf 113813212455051)) (lf 68726792233005)) (node (node (lf 82209907429036952849072140) (lf 9371702679952213475356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 90170758299660) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 127553281785876) (lf 5436416017) (lf 5436416017)) (lf 13872528070709319761976)) (node (node (lf 119307280507017) (lf 9298077834343338311710) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685107357) (lf 1157533966220705818) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 8707908129171172032550) (lf 16711884953) (lf 16711884953)) (lf 3277077)) (node (node (lf 1319071) (lf 9371765740242601426990) (lf 1319071) (lf 1319071)) (node (lf 117111747289221) (lf 2105554) (lf 117111747289221) (lf 117111747289221)) (lf 2105567) (lf 3391829))) (node (node (node (lf 7379454313395251101828) (lf 8855220860888101011472) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128655344107658) (lf 9150666037728258162766) (lf 128655344107658) (lf 128655344107658)) (node (lf 114912724082885) (lf 1062977062656868364) (lf 114912724082885) (lf 114912724082885)) (lf 8855504637150434525356)) (node (node (lf 10182981059645284720644) (lf 9150422815860589019164) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1482917) (lf 725162012908371982) (lf 1482917) (lf 1482917)) (node (lf 119861130453186) (lf 127553416003606) (lf 119861130453186) (lf 119861130453186)) (lf 745531)) (node (node (lf 120407060603019) (lf 9372026940224896368670) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325179) (lf 115459728089124) (lf 17114325179) (lf 17114325179)) (node (lf 990912328639266970) (lf 127556637229126) (lf 990912328639266970) (lf 990912328639266970)) (lf 3408159)) (node (node (lf 125905424130181) (lf 9371765743541136310324) (lf 125905424130181) (lf 125905424130181)) (node (lf 113812943986823) (lf 1071931485486940168) (lf 113812943986823) (lf 113812943986823)) (lf 1892547) (lf 3211631))))))
set_option maxRecDepth 524288 in
private def p26803 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8c18e88bd020627fa727c71b0bce0edc1d58eaf1d62195c38d871f144a1c84511871d144e1c442f683b70762164c1ac87010e4a209c1ca832106461cdc4cb88bd1012059c359807909ba2832392c3590b261b8438088150bab20a441345d38e421c7475886570e361c7c5128a23144e1c442f383b707561c944cb8321059217540798e4f0dc2205440b87370e72209c40586b30ba61c041ac8eae9c9f175407987210e3a193c33e871b0e3e289441a85ed076e0ec42a4854d141a22f40b38ea500de002c13582ea8bab1c6c38f8a250e4a265c190871d1d62289c3888eb71c9e3ae42ea86e09d7b042c0b34ebb8be20edc1da80f08bab1c4438e871b144e1c7c5128eb10e4a265c1908eb71c9e285c3908a230592193c33d8657106a17c42f685d50a7e15243598a1d141a202c1e887390c061e542008241008e112275cc71b0e42288c164871f144a0c8475886570e2217c41db83b5102e206c39c873b10161e5c359824109c2011c07888829d6f15142c586e10a0a1fb440a4e4f8e4a1c8438e864f0cf619f41418eb10e36285c72785171675393e38d8a170e3e11cc38e87210c9210641e88e4f1d6b0bb43684e4f878e375c59843c7878e00845c7c7bd0e6b37dc0f947258e421c74327867b08e619f41418eb10e3620d438f83b507620eac1d1822f0d9e1b443018dd70a02144c17681f50e6a18745c587251c9e07b4398ce1b04291c9600e81eb0f061e2439287310f1a1eec1e78215171d1cd65c18ba91676007439a81ea9d671e243c5c7e50f751cd63c58735079d3ac6327871b0e3e28943908a23106a1c742f885ed0c4e18ac3148997141a183433e867b0d9e3ab41e884468edb1cfc3b64eaf835e23ca756c71f0e3a0ed41d886030da2188c0fa825c9d5701c40054ea98c522f52353c51d0d9d1a9635385fd0d493a9e1a382ea9d4b17b41db83b102c600cc0b34ea3811a002a750c6151b953a7e043818e9d3b187c748474390421d0a3c9c7931c17382c1fb4e9b8a5e3a4274cc0411d213a5e3068e958e421c74327867a9d270b540fa8e7291cf0b540fa825a86933a4c1a6834911cd3a4e4708357120116ae38b853f0b56175a748c3bd082d39ee2758e7a9d1f0e8c2ef81d09d1b05f40054e8b864e3a2619682e69d0f0cbc1734e8583c206b2741c32f06520b9a73dc3d1089127861dd84e50b7639ec4f085f508ba155c1f646c38e4213c43614e8195ca2b9c1dc4e7f87a2167424646358c6a18dc3014e7d8e421b0a73dc5950b2e0fb2594cb29164e0ee273cc45d099139de32986a09ceb1ea41cc4e6d86f60e0417546938d561a4a4f0c4e51cda17d2499c9e10152029c49949e192aa02944f04e7384b6099430e822c9ce30eec1f54e6f83ea0992736c42f099139ae1de83ff001539a639f87f08f3720a43cd4e678ca2180a732c1e10b4a06b23f6c8290fbd1f6e39e87ed0bad1e7e0f085a103591dc62c7865f051a11f43cf87ef0fb51d863b888230ec1398e1318043089d1dce40987729cc318241f54e5f855e0a0272ec6230c05396e28e811695c32b8456f83b89cb3078c72085ed0771395e1b086d69cab18743014e5386c60b541dc4e518aae13ac1e884509c9f2cac59683b89c9b077c0f188a69c970f0428984fc85cb0bfc1724e4986020ba2723c3d30c05391617e81149c870bfc173416583c615740b24e4183c605920e5c1df06fa072a71fc0b31c721f0a71ec61f0c0538ee32986029c73204c3a74e37864a0c5271ac3bf0caa11c2719c51709f91f461e087d0881f0ef42074e27860e389a718c8290ef138be1cc880d101e1eb23e8c51509f91cb60bc87750e5a1f4422d4e2d90522022715c3bb0862103a714c3050415389e19b82ea8ec720043b14e258be2179c019800b004e12524cfc3b5075600b414d499d8be20edc1da80ec93331c8438f899f133218a44ce4e039c060fd2711c7e50f8938866e9845a8e531ca40004e1f968637bc57c4e1d8062031270dcdd90f19386600b8e179bde38560008e139ba21dca545c7210e3e2a2a39ac7350f793846000872f8e621cba6e0cdc107e9383e39a87929c1b1e4c1fc8e0b8e6a1f1a704c1b302f202cc3b8874d90461d32703c52f0082052a702c22f047608d45678b8b004a081a701c7c50fca1e42700c419083e109c5d88acf004e0fa26ffc027001537f60138dac9bf706c40a54a218e421c7c316862f14412a2e316862f15151f3e40987ce9bf300840f94df78e6a1e2a6fac6130c0537ce0c980170141379e390871d1bcd37c61418db1800236c40f9475d90421d726f7c19302ed37b6089800a9bd700cc0054de98066098a6f3c2930cf9379615182169bc7107c1fa4de18326005c0804ddf8bee1c8438f85f10bda186c22486489bbb002c135820a9bb7144c3674dd990421e0a3b7c76f0e8f20843a34dd78e3e1c7428b86ce9bab11646e9c0010f9e374640987289b9f1e3c1094dcd804207ba6e5c71f0e3a0bfc3684dc988ea008422c8dc79b7a0f2a3e9c7e50fa5371624d8dc388b60fe46e0cda50f9936fe22c83cf1b7b1f2c6ddc8210f6936e601c800a9b6f08cc6dac1f11b6700046d8c78310421c8a6d7c01d051211e40c980a09b5b00c40054dab88ea0f3a6d4c71f0e3a1b426d3c2e10da1369641187c08c0318046d1c52f09fd1e3e411878e9b431c8438d82b30d41) (q (ReplayFast.packedGroup 6 0x98a45ec5f1076e0ed403b80f0906b182c390871f0c3a091c320482987963acc0f7480d8e3e1c7430686d08f931de441487668d0b1cec40646818d0a17e43404649876a0eac3248201053519262f883b7076a002c32381f500fe02240764647876a0eac14d45d38cb6024c57945878c9217dc323442b8e421c742fe867d17d90f1655f8abb083e2b1a1a9c6e10856206c40787c882ff0ed41d8825d04c600946d640b9878a1c6c3908a230e3e289405c8a0d0c52152426e83530e3a289c41a87110bda179c1db83b10756174c30386d1132e271c162865b06ae1acc404880b0e6e1ce441388170e021b842c985870b1e0c8c4798a1f141e22f408881ab02ce058c0bf8e24932f174c303871f0e3a1c8405c86d10c920d4c441c3b507563b023ebcea50015174e38d872114461c7c51280b9141a18a41a9871d144e17c42f38be10cb2283c24a83c50a3a1c6c3908a230e3e289405c8a0d0c522cec38e8a2706a62f8432c8a0f0cb6271c41a85f10bda179c1db83b507620eac14d8491035e024447985d3117a3b240b345d383ce1c6c3908a230e3e289405c8a0d0c521524388832301ea1b844ff881b03ea1cec4cb87970592016c12043c58e361c84511871f144a02e4506862906a61c745138835078a174c4cf89c71c9e196c5f045d38c260faa1e2c71b142e179c2f883530e361c745138721144602e45068eb10cb20f145d540b98e3e1c742f885ed0ba6011c05c86d91d7e114236cc71f0e3a184c36740b98e361c8451186d9141e136438e8a270cb2163c2e980470e2217c42f685e7076e0eac75b83c31d5e113c3138ecf0172220c16586b310121cdc3eb847d012a23cc28e81ae81731c6c3908a230e3a289c36c8a0f0cb2174c02383530be20edc1da80ef017202ec4ef8a150d4a1a345f54ecf9d6e0f647674eaf9d6e0f647578ecf8e361b6450785d3008e17c41db83b501e23b3c4414eb78e361c84511871d144e1b6450786590ba6011c1a985f10bda0edc1da84491d5e3adc0788af311060254767810f11e53ade2e980470bda17c42248eaf0e361c84511871d144e1b64507865906a6179c1db83b1167a059c28f88bd029e2d2c29781489d5f1c6c3908a230e3a289c36c8a0f0cb2174c02383530bbe0edc1da83b107560e8c01e80410806074c72c8b4b143a250c09188bc8db3174c02387210e3e17c42f686d91d5e0f442288ddf0c0e1902757c71b0e42288c38f8a250db2265c31583210ba6011c1a9871d144e1c442f885ed0bce0edc1d88a170a8a162c37088150e6e1f7c75d888300aa22f40b380f30a0e0f0c24a4e4f8c0e3ada36cc5d3008e0d4c38d871f0e3a17c42f685e7076e0ed41d883ab1c9e3b44313845104ca0f441e98a170db20c147578b3c9da3393c1a985f10bce2f8431b8eb71d8f0f4424a4eb78e3e1c743674e4f86a617c42f384950e361c745138ec70ba6011c38f8a250e2217b42f383b707620eac1e183d1142e15142c58e4f0c4e1b8440a87370fbe141c0798eaf82ce22f407b8eae9c9f1c7438d8a2707a21c7c1e987211446174c023865b138e0ed41d88eb704c9174e1a9871b0e3e28943908a230e3a289c2f885ed076a0ec42e986270c56265c7278ac908a2099432d86590c2e271c50781f507a21b62727c71b0e42288c38f8a250ba618ac4cb806500ee01c44418e4f141e3b3e38d872114461c74513865906a620d42f383b707562bcc04a88f31d973a8c0d64e4f8e361c84511871f144a174c315899700ee220c038806506a620d42f885e7076e0eac24a849107a20f4c7278ecb138e024c4798ecd835a023c0054ecb8e361c84511871f144a18ac4cb83530e3a0ed41d5829b1d6f07d436c4e4f8e3a1c6c513871f06a61c8451183b507562bcc32d86d91d82271a2e9c3530e361c84511871d144e17c42f38eb70cb2283c7638e4f0ba61252764ce2502c53b1e38d872114461c74513865b138e0d4c38f8a25076a0eac190831d132e27fc760c1f50535393e38f871d1c9e2b1c75fc6070d9d393e38d871f144a285c2a2871d144e1c44370881b0e761e5c3908a231d6e1964507865b138e0d4c2f885e7076a0eac727849505360f4c0f382410db207d44cb4eb786a61c6c38f8a250e42288c3888ac917c2110c7278eb710161ce440b8ec11d7e285c2a286e09d7f1c6c38f8a2506a62b247608be1087a110c3908a231c9e3adc40587390f2a2eac5dc84190a023afc29f854d117a01e44cb824100420fdc762c3cd1d8736ec3df4ec186420c8c4cb807911793afe1a98ac917c2110c38d87211446393c75b880b0e72205c38f8a250e221b8275bc3530e361c8451187110be2179c35984d91d6312545074e4f85920b2c4cb80771105174e1a9871b0e42288c38e8a2707a2283c32c8ac908862f821a9c60d0c9e1c6c38f8a250e421c742f685e70cf6174c1a985450a92153450b8a0d117a0f4428f810b0da12f162b48bc486a73ac432b871b0e3e28943908a230e3a289c38885f1076e0ed41a988f30b260d643928701072a0c841918827132e22f439b88090d6613742708a0d110601e407843539c9e03cc3908eb10cae1c6c38f8a2514461c4475b86e1102a205c40e87370e721cf4413880b0ed60d4c45e81db02b2011c75d88831d730b2c27086b286a71c7438d8a270e2204140818a1713fe162c1a987009d6f) (ReplayFast.packedGroup 6 0x2a6c2c981d90e2204d41b9838d06420c644e080b9027204cc0ad897f0b6a175c0e280d901aa2a9a1b9c8150e361c8438f8a9901ae2a3429f81c18e221b720c1c2e1149104e61db83b10bda059c0238ea50e361c7c3908a990a7e1f9c3a9871d1536164c0ec883b0e2201e40368a5d09be175c2d580e10b6a2a54051897f1d1e060c00541358e421c6c41d85ed076e0ec41ca82c705860af44e089d713f209a409a816700da1f5a09ac71b0e3e1c8454c871102b6070437040d78e361c840698a05102a1ea438e8a9b06b2076438f8a990e2217c41db83b5026a04ec09c897f01720c641b9839901ae056c08580f1150e22542a282c705861b844e089d70383189c5a540d78e361c843bf81d90e3e2a642f885ed076e0ed41d8816701ae0e3c44a807301da3b4c2c380a316762bc40c981c0871f1c8438d883b058e0b0c15e89c113ae27e403682690015035e390871b00ea01e444a82c71381034e3d4877f0ece1c7438d872115360d640ec871f15321c442f883b7076a0c7476588c91da2173c29f85450a922a345438a5d071e04d409d897f01720dcc1cc81c5014603b444a80d301ad0e3e390871b107617b41db83b507620eac1d181631cb20424323851d00c6393c00540d38e421c6c2f683b1071e0b1c06989c1038a01e44bf81351c81035e38d87210e3e2a64768854914ba14fc54685cf0ece3b2c464831d0f521dfc38e8a9b06b207643888ad9026a04ec4bf80b906e60e640e282c701ae270403c8aa69da701cc03a81049da31c6c38f872115320c743888ecf902a1b72766c51d144a1252765c31d03b2153407a81548b171c7438d87211536164c2c5891b02222a1a764c3591b59376e38f871d1bb53b0640c87688f571eac1cc4eaf8c1218fa73bc7210e36187c73b4e6b8c4e1b8210dc7210e360ed41d1821b0576194c34f4795800e000c390871b0e3e177c1db83b507620e8c020803d0086074c131825b12fe186c3058eaf0c7e2a3473581231506029c580423f858e015438d871f0e422a64191854d03b617c42f687690f2a055c08f8ebf089e189c11f820d1d653afe00380030e421c6c2ef83b7074639ac01e8a831556074c053897e9d6f076c0ac80e30ed220643aa4eb38e421c6c2f685df07620e8c29d8315151a049405c4eb18be2179c3238dd70c1a184c2454eaf8e421c6c2f883b7076a102401b8403150603bc52e889500ae029c5554e638cae1c02727c7210e3617c42f383b7076a0eac24684630116023c22f8a9501da06b47478a83112a246c4bf80a702da2c126d6c7110be2179c41387010cae12526d0c3230dba05645f2c81d17af1fbc3b54ba3857e1aca507c62d141d2e6e5db8bc709362f9255dc13b1c81197e1ac81a2878b197c1e28ba3084e2ea250bc71f15750416390871b020a18a450b41058e421c6c0828a5c96970ed41d88e6e941b18ac5064ac98e421c74306867c958f1c8438f871d0c0a18fc2fe867c817717c41db83b5017603b255fc5e7076e0eac76681168eaf175c3b488190fd11cee39d8756826317b42ef83b707620e8c0988e410062074a55dc71d0c1a1b3a551c02b07d9191e323871d0e3e29d618086d2901b09144ff46478a2e01c47508301101a191c538c65d17ad293e2668e909123191c32e465f878a10a4448465d8e421c7438d865f0cba2a6a51ac71f0e3a0c043684a2586022032511c02103d63acc1e64a1f81e2225250bc62f138128565d8847517a1041631589aa82071c7c38e810502061b4a507c059158d274e38e871b0e3e2a743908a9b0be217b42288a610c52015c563465d8cba27624d7c9fd0d1a2a12182c003060a185408a80610411258630a86d0921b0c54173465f8e421c6c32f489188422eda41cc7210e3e161c38d8a991192270452e862f00b62b1a32fc6590cbe275a403c7210e3e17c42f683b50762096c224861d0c7d1b6628e86d88f4b181c36845d388860fa21abc3cf06773acc0f8417b8e421c7c30e82510c8101c60bd80710c4e3a8474b871b10721c7453b872114e21c442f385df076e0ed41d583a30536274c162865b06ae2a8c50788910ba6138448686b3035a201c4088169011a002c3a0873d0f4a1d644d78047006600c40708b4b03a60d1c4b08a35037a0cea4d7c17b1d423a5c390871b14e21c7453b83ab076a0a6c4e9865b0bce0edc50788910ba624340d6808d1072002c5798b8507622b240688b1b0076096c5cd8233135d283e38d83b502f620e42f883b701e203b4501c0891b5905ee0388ea11d2e1c6c38e8a770e4229c438f85e7076e0ed41d5817b0536274c32d8af31592008c0d7890d01262244461c06900d6161a3adc73f0eb505ee02383b1076a3a8438d88c3135e096c00280031d2e1c7453b872114e217c42f383b707560a6c07889d31122196c579809301a2243458d81ad056209e40bd80c29187011c7508e970e361c7453b872114e217c42f683b7076a0ec41d5829b01e2274c448865b00aa2e1457988c303d2024c0b38a03021a2432038cea11d2e0ed41d5829b00e1283602a8ac680e33a8474b871b10721c7c53a871d14ee1c8453885e7076e0ed41d883ab13a6196c5f086290c56293c4d7806504ca01dc03888910ba63b2c48649ff8c2a08224efc1f503f236a24e3c03901dd265e3298da080cb17c42f683b50762019473148f38086))) (q (ReplayFast.packedGroup 6 0x17b42f385df076e0ec41d18169039e25fc0b68a950af20c144648eb102c502ee03080d3023e1c6c39085e70bbe0edc1d180bb02d2073c4bf816d0afa2a5205dc71b0e3e1c8454c85450e3a2a6c03080d3023e0d642c981d90be217b42f383b707620364464816301e6067c3bd87390fc2141c1e1848d0c8d0186069811f0e3a1c6c3908a9b06b2164c38f8a990bda0edc1d880bb02d203540238113150e0364464806102c503662a281d9064603dc0ac87c9033d018638d871f0e422a640898a870a8a1c7454d80d50176023c0b483590b2607640c8883b0e2203cc011819f0016045c3bc806100c61cdc4e08105102a0362089c0d501761c8438d8183152a15d4047816901a61c7454d83590b26076438885f10bda179c089851f01e6191c0cf84950efa195c39e882d0e01044e08f87210e3620ec2f685df076e0ec41d18027001600c401b81d30a6a25fc5468123119214740b140d58e421c6c05d816901aa044c54340d58e361c7c3908a99076a0e8c1d583b101a6047c72c88c9064615342f883b701e2225438e8a9b06b2164c0ec87110bda03dc06a819f0e6e1dec3b388150e72056437087e100ae189c2838a5d07861142089c71b0e420ed41d183ab0762034c08f8e59119217c41db80f1112a02ec0c18a950aea023c41d85ed0bbe044c005831906e201544e087950a6a04c4546812312fd0dc638d87210be20ed41db80f1112a034c08f85ed154e3afc04a8e7b00e10c6638d8721076a0e8c1d583b1023e396446485f1076e03c418c889482271c6c39083b507460eac1d880d3023e396446485f1076e03c444a80bb03062a542ba81130633297402b8ac2847f17b42ef853682271c7c38e85f10bda179c1ec84510a3e044c3d241838e3a1c6c3908a9b03061bdc5244183868e02ea098c5df023e0e8c1db81d30e421c6c098803d007608fa06bc31906e20e6205dc0d3023e1c8438d85df076e0e8c0e7897f01762a540b685af15ba035c464812101720e3407a8a050e3a1c6c3908a9b0dee060a1c6c71b0e3e1c8454c83230a9a1c7454d83590b26076438885f1076e0ed40cf87790e6e1d9c3f381590bae011c06d8a1e81af1c6c39083a30bbe034c08f83b7039e25fc0b6871d15360d642c981d90e2217c42f685e70762058c079819f0efa191c39e882d0e02195c36c84948177034c08f871d0e361c8454d83590b26076438885f10bda179c1db83b10176035c464816301e6067c3be86470e7a20b41c6870081af1c6c390871f01761c741828a8701ee29d459240bb8e361c8441d86550122035c05d800a860b1c6c39083a30bbe034c08f83b7039e25fc2f68123151a037627b853681af1c6c39083a30bbe034c08f83b7039e25fc0b58a49036e06d438e871f0bda0ec406b8a8701ba058c464812101720b8436940dd8e361c7c3908a990a8a034c08f871d15360d642c981d90e2217c41db83b507620eac1d180f3004603c472c80d5112a232439b83230ece1ea43f38159073203742eb40d78e3e1c742f885e701ae044c01586470da204d6306849481af1c6c39083a30bbe047c1db81cf12fe17b42f383b102c623240918a8d09ee15ea05dc71b0e420e8c2ef80d3023e0edc0e7897f036620ec1da83b107560c1406b807108da02ec44a809515a600c401d8e59154e096c09a88c881af114c390871b08ba035c541430581a606cc08f81910bda0ec41c78ad303262bf41ca83051c810e5606981b315a6064c57e8003032239121c7c11f0e421c6c1da83b107560e8c018803d0076396411fceb31191035e38d87210746177c069811f076e073c4bf81b7036617c41da83b10756035c412882710561d0439b87390fba1f9c1c78031007603c472c825b112a23244e0823f10710e3e38e871b0e422a6c2c981d90e3e2a6438885f1076e0ed40768ad31612225400c84d70002175c25287330a7e152470540d78be2179c06b838d8cae12542f385df0c26376c2bd40d78e3a1c6c390838e81a71c7438d872115360d642c9871101a61cdc4138e63071a034c39b87790e421c6c41d85f10bce1254248839515b2024471280d501ae2a1c1e88a5c872b0e5438d872107560ed4750829b13ae179c2f8838d092220ec1db8093051222545a280f1012238921cac71b0e42034c39b88270e3a0e3e54d83590b261c44380438d9d421c8438d83b5075601c474b829b13ae197404c8af286e70244005431d8112002a179c61707d50716248865d00e104e618e82f2826b01544e040d58e361c842f883b5076e03c444a88270fbe1de438e8a9b06b2164c0ec871f15321c442f385450e02195c06a865f0a0e02541e1849500e10356390871b0bda0edc1d880f301ee035206bc71b0e4217c41da83b701e2225438e8a9b06b2164c0ec85ed0762068c55380f300ae03560b388c881a71c7438d872115360d640ec871f15321c442f885ed076e0ed43b3881501a6281406a88c90a9a0c8c0ab8155008e03dc0788a87112a015402b89c114ba035c0f381f513ae024c09a8e6b08a104d616183c307a201c426d877081af1c441da83b11cd6099206ac71b0e42034c50285ed076e0ec406a830102c5035640a871b0e3e1c8454c87110be20edc1da80d7151a14fc06a889501e23b4c03989c101b30c8436f40d58e361c7c3908a9901ae2a3429f80d3140a20543f3877f0e3a) (q (ReplayFast.packedGroup 6 0x42408386d284df018438f871d0e361c440ed82bf033e2a7444c826f14c10afe030871f0e361c4448e890710ba09be191862904de3ae20cfc59306b21c040cf8287905a1fbc3be426f83b61c7c38e871b1012202c39b87390ed205542e8854d153a3b2448e423f80c21c7438d87111096229446684e10596164c1ac86b31c5a36b2098c1311c6a15d411f83bd0be217b420b8411038b186c22841318bbe0edc1d184b708ba074c0c440bb8172060c75080ba821704945a740d78caa180a05dc3ab0bce0edc0d781c1077a0ed409c829b0cd639741de83b507620e8c1a38603030e0bac140861f062a071c15d40b983060ef438f871d0e36179c1db83b507620eac0d680bb038a3a8408585f70c46186c36886cf146a097417682e10a0202e40058131050604e4133829b08e60f7c32b80d704de2e642a2820f11dd035e030871f0e3a1c6c38889c311be27144c581d90b260d6415f80d70e0217543d4426f80c21c7c38d862b0c5a24744fd83c70326083c59641318be2179c13781310cba01c409ac3df092904c62f383ab076e06b4030871f0e360c1418c8be08217179c1d583b7035a0184390871f0e3a1c6c3888131026a1a04038864709b219741828af3170a247448f88e902160a1c2c782c510ba0ce4380434d8be2179c56486030c26125219cc8270e6e2024359862b0c52237c45e8906838b3a840e2807102723a5c32e8b6c838b2b7405d8ea116a600640c183bd0e3e1c7423981350bee188c30d86d10d9e2d5c5b482ed0a0208d400583df06ae2d6a09ac5f10bce04c41378491092a19546fa4131838209b4301410382062464481817111ad040e0d0895302da291205dc1350bce0eac1db81ad0e3617c405d864f0caa12440388647020619745b68305179215a448c41038176193c1d583b5026102ee09a8183077a1c7c38e83b5074609fc14081c10d9e180c311861b0c3e0aec75683951d42179c1d583b7035a17c41da8139091a39fc1ef851d0fae020407880bb020604142a241c1876a0eac30a860d053504d60c185f10bce177c2be865504fe0a0425281c10c2604d20e0c5e70bbe15f432a81830af609fc14084a508ba11cc14183ab076e06b41de80610e3e1c7438d87110be217b41da83b10da21b3c6ed8dd70c060bb428084f7092a188c30d84110016195c149825d0832114403781c10b16247448f891111be22941a684d5059218ac0ed8b69067207122c5c3c70a8a162c5a98b5716b608d451143c7876a0ec41d583a315ce0f1c570458b876a0ec41d583a303262ca41e38b308a8b2bc45b481931675070638f871d0e361c445268a4b120628f40e089a10a7e0c8439244a5877a0ed41d1813908da185425b84b50c06188c15d43eb80d603c21cac3bd0e3e1c742f885e7096e11ac23885f90bfa19342098ec70d9d0e3e1de8da2830702240c1438d8bce177c2be43718e7e1e020c1c08d030602442f883b5076e03b42f383ab035a1c6c137849100e2191c32e830515e6042c42e430596da2bcc0c98b3c84df1c8438e860d0c9e19f20e2c62b0642064671786b2830702341db85f1076a03b42f383ab035a0014030871f0e36177c1d8809104d209ac73b84cd03223a8414d81390c1a12340c18ddb04ba09bc5ea8305038a0c6648e862b11bd0c16030871f0e36225c315887084df10cc03f41c58bce177c2bc83b71d1e1c6c5ea81c103422b7458280d115650706030871f0e36292c31589a0834305bc0b5897a83070ef4390871f0c361904209843103050646048826904de0ef431182291bea060e2f885e7091a277c09cc3b507563a5c14d41138c3e1a7a087c10b10ba026443b410b812a025c474410380c21c7c38d8a5f112e283c4e140bb80c21c7c38d891d11be217450688a480c31c6c38f872115320eac2f383b700c2246c0d780f3020623240ed80bb008e1c442a68da0817702ec38d872100c2246c1d585e7076e06bc38e871f0be2042c76686d282171c6c390806112360eac2f383b7035e034c08180bb107617c4088810b021e2afc50b8490821f1c6c39088c90be20ed41db80f1112a1e5402089c11072015475f410b8e421c6c1d585e7076e018448d81af02222a1c2c580d30e3e2a6408188c90646153405d80f310761c442f885ed144a12541e186130a0e0fac3ef844f0e6e189c40a86e081a71c7c38e810d021e1b4a05dc71b0e420edc2f383ab00c2246c32381ae80c31c6c39085f1076e0ed41d883ab0746034c08f80bb01e2396444a88c900c201c404a8aa7029e191c56b40d98d02197457940d5876a0eac5a581f50c6e3a5414d40618be201842f384910cae1c6c38f872115320ed41d183ab0762034c08f80bb1cb22324191854d0e3a2a6c1ac85930e22042a05dc0610e3a1c6c3908a9b06b2164c38f8a990e2217c42f3804701762a1c06c88c90a9a0c8c06a80710922195c085c701104e1cdc76740d583b21c7438d87211536164c1ac804701762a1c06a810b03420ed41d5809913ae044c098cea10535044e2398e9682171de439b88150e361c8402380bb150e0364464871f1532153419181c081b3035403080d3023e1c7438d872115360d642c981d90e3e2a6438885f10bda179c1db83b507620eac0b1810b01e628140cf877b0efa1ce439e87a1105a04e438081e70cae0a6c0e240d580c2034c08f87210e36) (ReplayFast.packedGroup 6 0x3a94466832300ca189c2a686e1102e206440584e10d621a1c2f885df076a0e8c05c80d3008200fc26782bb135d034e06980d115fa053c58040d395ae053c56c40b98e361c740398075113201e403084e1075604c42f383b7035e247c38f8a9d1d4a233419180650c4e1c442a686e1103a1fbc3b5881710321fa40ed85df07462aac5538aaf02ae067408f85d703a606fc4c0407980c20b2c388871d0e361c7c54e813100e63a94466832300ca189c2a686e1102e206440584e10d621a1c3aa81db076e17c42ef83b50746011c01b8035006600c407081d3099e0aec4c08a85015627f203ac3b70be20ed4078803101d901ce0328627021604c438e871b0e3e2a7438883b70bda179c2ef83b107560e8c05c804702f601cc21e81af123e076403a88cd06461534370881d0fde1dac0ab811f0a760c540c140758e3a1c6c1d581310bce0edc0d7891f03b2019405c80730886034c023862702161c7c54e883d0be201d403c8899138a1b3c190800b01aa025453b80911cfd035603084e105961c442f885e7076a0eac07187590fde1e6440882411d72079c32b829b092a0362039c3ab0262019405c87210e3e161c085871d0c7e186430d80d30e3620f403083b70be2179c2ef83a3035e247c06a88cd0fae01cc44c81c101220224046826b04d2131c0e88a4d071a27f454281a10d1a2dc20e0c71d0e3617c42f389d9158e024c06c80910921035605c871d0e36034c41e83b70be20ed40a6807d063a03b2069c0b9008e0194313810b02621c7438d871f153a20f403087210e220edc2f383ab1b5206bc48f81d901a629842c384dd0a9201b403488cd11320c8c16586e1102e20643aa880b01c63ae404986570c922762069c71d0e360eac09885e7076e06bc48f81d9004a011c03286270e3e2a740308711076a01bc03588cd11320c8c2a682cb09c21b8440b88190eaa202c0718eb90126195c14d89d8817317c42f681c101a602e422440d38e3a1c6c38f8a9d076e0ec409885ed02ce23342a6832300ca189c38886e1103a1fbc3b581db01a6047c0ab81c10be2179c1da83ab04de0f4453b81af01e2247c44c8ecb00aa025450389c501aa0362137c71d0e361c440328627076e0ec409885ed02ce233438f8a9d01a6047c15f85e707562a2407b81af123d034e05c81c10e3a1c6c38f8a9d076e0ec409885ed02ce233419180650c4e1c442a686e1102e2064405810b00c21c842f885df0746112408385351b961b3c1e88a7709b2034c51383150c3a190410c89fd1746195c44841c18e3e0ec4032810b0e420ed42c3863f0c3a01de6e5825a80cb04c41db85e7075606bc098871d0e361c7c54e8061076e17c41da81c11d4a233403b826f14c203c40328899141a271203bc71d0e361c7c54e813103823a944668007123e01841db85df074600dc019803103a6260403b8a610c522cec5a48b1901ee048c0d98bd515122a445b484f7031101de2f885ed00ee111a137c71b0e3a04c475288cd050e0f0c38f8a9d0646018438883b70be20ed4314826f1676015c0a78899138e2d22143c71d0e360edc2f885ed076a11444e98a6111320f1401e80ee83831c6c38e85f10bda0a1c0e0845114c202e41e241c1850e1c6c38e871f153a01842f885ed038218a41628a6083831c7438d871f153a07042a68323008e247c0ec87110dc220743f7876b02ae047c40b88190fd204c41438ba9167617c42f685df01722bc42238bb7033a298420d85d70a4614ec54841c1850e17c42f681c1058b02e422341c182621c6c38e80470382281c48f871f153a20f4030871114c213743148549058a271416483210dc2205c40d8819101e202c3cb86b30482195c32489d905122bc2162c71b0e3a233441e806d001602342a242878e361c7438f8a9d00c2041c1438ea914c10a1e38d871d123e17c42f680770172113a03bc71d0e361c7c54e807706420c8c4e28079119901de023871d0e361c7c54e80610e220a1c466854d058a18ac4e2807711321b7403084e105961c7438d871f153a15340ec8817103a20643f787550ed6038c0ac809501ee29dc1e88a88858b041c5ea4287820e1c7438d871f153a018403c89c50c562f52137c4dd0c5215241a941c182161c7c38e8eb48217184c098871d0e360edc2f383ab0382042c0d789d914ee036404c891e82631c7438d883d0c8e04c451a85f70bf20d320c1c0d3144d04c60e08a34821f185471440bb8b26197c143870081731c7c38e80bb0172191c08586130d4d02e605d80b903060ef4390871d0e3617c42f383b7076a0eac0d7813104de01c434080d9021e03b407881c700161c6c087806714e208fe297814481b31c8438e80d900e104c62f380bb07560edc0d78131047e0ef40c1826f8216184c38f871d0d9e0f7c005423f8e421c74038868114e1067e1de802708660fa2098c0bb0172060c390871d0bbe0edc1d18107021601c4340865d15e62eac23b8bc90aea06241ca81d2821717c42f3848d092a193456441078c26376a069c71d0e36042c54840bb817205a40c183bd0e3e1c7438d87110be217b42f383b7076a0eac05d80f30c8e002c01480d3004600ac14d80f1091a195c098811f020e09bc2288627047e076c15f8a9d033e247215fc1db064615340aa8be50dc109be030871f0e3609bc11f88cb0c522302083c71f0e3a)))) (q (q (ReplayFast.packedGroup 6 0x161a3a7c5f70bfa1c8438e867d035a17fc1d883a3001600343a78781062a0b9c6f6877e826b17c42f381348eff38543bf47818bfe06b400585fd0f020514060846c8e9f0edc2f683b10e9e04243bec06d02cd1dee3b8829d0bfe0e3427f87790c4a13ec28081ad0bfa17dc390871d07620e8c13f82eb060e0c5401c800b0ef619ec239877d042e2e7a3bec7910fca1eec006877c8ee317fc1c684ff0ef218940d685fd05020d1c3c981ad0bfa09f42ff85f700161dc474a877a8f2717fc1c684ff035a17f413e87790c4a0ec41d1803900620c5417388e7020e377a3bfce1f16e91de60d685fd0e421c6c2f385df05721a9414084bd068e15f21c6c38d17811d6606780c4871b177c2f6853b0eb218942908779173e0d1c01c85ff035a002c2fe85f70e421c743bf82670cfa1e043c9846d089a2f4424d8af9071a2fb2226c5e70bbe15f4390871d17d62f2c134844d07291e4e14e85ff035a00e4005849701820fe43e287e50f22085c1098307045e1d3c0a14781835a17fc390871f0be2179c1da83b11c4a12541ea802d04b6161a3bfc5ff035a002c00685fd0bee1c8438e85f10bce09f43bd867b08e61dc427e850107be123471a849707f21efc41087b50efb0f3c2d547718bce177c2be845d0ee11dee1da83ab133e0a6c0fb80251bbd1de601c85ff035a002c29085fd05020bac14e8307027e2e7c0d687210e3e085c3c887e50f8a0fe41fb8497083203142c380691d751dc60d687210e3e031c4618eba8eb317fc0d685df0bda14ec01c800b0a421c8438d82b90d4a125c3ac8bc08ed72da45e387698ad2116a3acc00d0d65019e1db85f1076a019a3aac7210e3e295c549862f13751cde390871f0e6d1cbe000872f0f211d4e3158a2c8e9f1c8438f83b70bda0ec42c3806f02ce00ac6ef473d8bfe06b400585f70e3e1c742f685e7076a0ec4173822503f61cf23a0c31302951cfe2ff803b035a002c1db85df076a0ec41d180cd018e073c18982e7044a07ec0348e728dbf17fc01e81ad0016186c1db85f10bda177c1d180cd018e073c29784fb082201ac1ec84508c8f0414390871f0a921bc44cc8a470c5e28aa2a4c7210e3e1c742a441058e3e1c6c03081050c8e18b452f46378dbe1bb431b473d9ce6008c013851f0d9d1ce6315862d13c91cde4fb89870c5e278a36fc71f0e360184547862b13710fae0d685ff0bfa0edc2f885e70bbe0ed41d184b7007a11c406380cd0af6073c297800b07d6104236cc5210d670fe4358c0010f82208c393406780ce03c2335c7210e3e19ac5108a090c56282a353cb8b004a2b3a335c7210e3e264c4ca86291319197e30f86190cbb06b42ff85f10bda111c22780271bd5196e4d989b50c52268a323c71f0e3604144e146378e3a26dc5458a548ba700e40e380cc8b9f208c3ff45b59c1a085a2d5cbdf020e2ec22c5c1ad0bfe0edc2f383b107560e8c17482eb062a00e40e3858b0015163e012800a8b17061c0d7c10d035d152654b89bf0c5e296a2a2c1ad0bfe17c42f684471bfa113a29ac1ad07620e8c175818f038e0c52291c6ed1485137638e807114661bbc51844d98d1221fc053893889ab107c1e544a5848a081a226caf508f22faa1e2c68f0d1a0182134c56916e106b61db8089011a0ed42f880ed012217f42fb87210e3a1c6c2f385df0afa0f1430f84c90d4a09a4138867d092211342528bd10bce0eac1db81ad15f213542b48875111e026442d44a58112023404883c50e421c6c2f885df0c3e132435282690bee17f438e867d089a179c24882710afa0edc7478bd10bce0eac1db81ad15f213542b484a513aa243c04c8a6289ab2d7c5b6849d08f201c453186fd145d129624e80a7177211e44ae444d8be2179c24885df0afa1c8438e8ad316262c1458d856908f20e521e2c09117a202442f3808d0bbe15f41db80891d1e0ed42f880ed07460f14590849f093a2dc45de85690c460aec225c41710ca02ac43e4417814e02a449b43c58122177c04485f1099a179c046857d076e3a3c1d581ad076a03b438e871b078a2dc457a8b1d0ad229ec4878a7d112625943788093014a28dc4ea826713d90f1604885e7011a177c2be83c4871b11e41c643c78e421c6c4b589670d1624d21e2c091011a0f142b48b65020e15a456e871d0be2179c2468b5b08ee01c43778a66878b1c8438e871b14f229ec53e868b0de227b41388a36872b29b4535865b139d0e3603887210e3a299434489cd0cb6299a1a9c933111102160d980b3000237443a74083810a000c041434d85ae03b219cc44b0bd6113218cc36d0e090c162718e78859313ac2cb85f4858b13cc07642bf83c206ba143c14b028e00cc197816684df009c30485d281b304ec19480d88483183c1f441c18c1e0fb20d1c5510b8213942fa41a18072030a0cec3a90bd20edc382418383b20d5404981a282630004709817282170f0471940d98aaa058a06ac7930429034e158828081731c8438f861b08623aba03cc6111bcd01d63f7875880e70b2c27080de80cb1c7438d871f153a04c40398ea5119a0c8c03286270e221534370881710321d540ed8061076e17b42f383b1075606bc48f807511320b2c27080790172028c01e803b01be0384049809500ae01544ec8a7714c227144738e7b0da502e6030871b0e3a01cc03a889905961c4438f8a9d0262) (q (ReplayFast.packedGroup 6 0x1c745f88be917a22fb424d86ab00c228e43788a8084eb2f7c1e083ea83572f7c1e080670bda179c2ef86030caa15f427f84fd0a4214ec21582eb05d20c1c0a0813f03fa2f042f385df0caa15f4106871b076e0ed41d583a30b160a7413a82bb042e16d46f6817f0f222e6c0d587e50f8a0fdc5ba84190206191c3448bf08b17177c2f881fd098e14d426c8bf08a6b0224066442b80ce2f7c1e0860304da09cc13b865503fa193c0d7842b09b3179c2ef857d0be2131c5ba8b2117a201dc151856913d910ae2f385df0afa0834390817f16ea2fa47028bd117da15a435589ba835f07f45f8413d811a0edc2f383b107560e8c1a382eb05d2063c0c68315027a06bc00543eb80ce180a1ebc0331d550f4e1df83c78c0e180a1bac7e50ea107f603385f10e361c84329869f0bbe1a8415c84c9077e180c30381fc8643008c6f541fd83fa019c2f8871b0e42194c34f85df0d420ae426483bf01220a7424b8997173e2f045f487391762107c1fa87c50fca1e44109823504761a9c6f58ace844317c42f68deb089e0f9a0fec0670be21c6c39086530d3e177c35082b909920efc5ef8603132e17b40f6c3b1074614ec18a84fb0d9a0b9a0d6c3b5076207f412e41398be217b41eb8446826b098c0ff8dea80db17c42f683d3088d019e38f85f70e3a0ec40f685ff035a0dd4110800b043e0b9c0fd83b50c3a09943678501004e01b4176800d05d60c842ef85f100ce028c31184cf043a08bc2fe83b704fa0d1c09c8e8f08e6050c09a858b076e028c74783c716ea06cc5a7437583da06b42ff83b507620dd430d858e86eb019c1ba83eb0b1619aa1f5c1ad00ce028c19083b50bfa17fc2ef85f1099e0dd403b846d03da0ec412e873900f10dd61ba806701460c841d183b50576177c2f884cf0e3a1c6c4fa86ed13e50dd60338321173e0a8c5f8432183da17dc1da83b10c3218846e5825c83db07b431185df0be2019c0518621099e18741908be917822fc425083088643188c30e81ad0bfe17c42f68447089e0c1601a8dfe83db2e7c5ef85fd00ce028c1d183b503da0aec30f8bc10c322fa434e81ad0bfe1c7c38e83b7060a0414184849d17a21cf4747837504ce2674323842b06420fac31586f1135110ae20f85aa86eb04142fb871d1c0a1bb42d5841f13510c161d883a30cbe0c1418a8ea68643256c053888c86131c8429a83090c5e18ac52843098e421c7c53f862d14a50c165ef861f0c3206b42ff85fd0be217b42f385df088e197c29d84ff09f615f41e8846c83db2f7c03380a3035a17fc2fe87210e3e1c6c1db81ed0c3e186c5cf8be917e20a8c21583fd0cb6127c5e8873d133a3a3c26c864883db2e7c2fe806703da06b414080a30e421c7c38d8711076e17c42ef83471d1e0c1426786250c4e161c3358bc116ea106425089f513e2261449a80bf06ea0c840d983090f461ecc40f86da8e73041c5ef43058e421c6c2f685df0c321a945f48739060907b65cf8067054607b4335c61917e107b60d685fd050217dc38f871d1b4e07b232ec23b042907b631282e705da17f40d6827d05061c8438d85ed0bbe1a945f48bc1092e0c14290853b07f219743df866b1042083c3c18ea103da2e2a182cbc1092e2f7c03380a30bfe17dc2ef84ff09f60c142808e0107ea1efc41087b50b56145c75083cd168600745c5473d8aea11c239cc53b0cbe10aa03cc5f10bce01e424a473780420f3a36fc00b0212051232dc7210e3e26144f8862b13dd192603089fb0c56262a2c7c25d04c600dc2c74629806a002a2c5c4a117811516036826488571c7c21545358e421c7c32d43eb8e3e1d4c4cc43578e3e0faa03bc35700ee2ef2215c7370e722624314898287d71d544de862913490d5e24f84a1176501de24e8bca80cf2c8403386230c4218740d685fd0bee1c7c38e85f10bbe0ac401d854504fa0a041a3873f098e01dc22e8e951b4e17fc1d882e7044a192474940778be2019c31085df0c460ac40d685fd05020d1c39f84c70bfe01dc01d800b001a09f42f683b109fe13f4237853b0a020f7c239831305ce08941768e93045e011c3538357176104d65c38357175901de5908067035a17f42fb871f0e3a0ac401d82811b4e1cf2033c42b0bce177c03b85350afa1de42c5861b035a17fc2fe85f70e421c7c38e85f10bda0ec41d18b2117d22e7c01e817f096e0fac005846d00ce0c5429784fb082214041ef841908a22ec409a80470cfa1a9c14182351d6a288a033c5ff035a00f4005861b17d217f42fb87210e3a0edc2ef83a305d60b9c133867d1c0a2fb436f86ab039e2d3c4c9892b018a048403388b48a6b187c0d685fd076a0e8c29a46df835a17fc1db85ed076214bc0a48e251d7a13ea2c5c61f035a17f42f385df076a0e8c2bd8535868e0a042c582ba885701dc30d861f035a17fc1d883a30a6a2f7c27f840d0a5e002c18a82eb05ce1dec03b85ff09fe10043bc85fd035a101c238861b0bee2c845f48b7517a21b7c2b482670eaa1aac215477b876a0ec40fd825c8ef301dc30f8bf08a6b06b42fe83b507460d1c140853505751dc65e28b648e9f18b452c407780ee2c821c6c6f90dda29ea05fce03042d01de5ef85ff0bce177c1c684fb09fe158c3bc87710ef60cdc1a382670afa17dc2fe87210c4a06b42ff871f0bda0ed41d8874f006202fc2368e7b00ee) (ReplayFast.packedGroup 6 0x104a3d4c41907ed1e9e14e82168f4b182421883e88f4714043afc75f079d144628884688e4b106439247a18ac61484226479d8c260fa23ccc51308dd1e5e3af83ca8f2b00440d547938c3a0ab43c1c24b04511e0602187748eff371c22b477d885a104a3bdc61b0862104a39fc2330e7d1de601384d08eeb186c3ba4777802638423bac43108291dc61dd86090c051dae0ad802301011d966de84568ebf36ec00044fd802e3842181c4fd048a0c0c114822b07020ee23aac14f00221d4e096876303551d463ea84568e9f00442c7474b8abe046a1b6c5a706da0afa3a4c24304511d161c181d2813f034404f47258e4a104a3a0c23d0e7f004c0f74701866e1c0239ec0d1001e1ca4323809e8e670c4c175472b82b6045a393c617005a0fb2392c49708ad1c8e016820a8e1f15246d283f68e1b10cc385c03700f91c1623c84568e030bb4174462f893a0fe20ecc6850c5d041604781048177076405d46eb8e2a1c92370c08f0e79086e033821a8dbb0cb472941dd8e2e1b820edc7170db9038e0ee80e281bf077406f415983b605620aac1db02a9055e0ed81568db71c5438046af8e321aba2c7c7a70b1d1b063d387768d7f1e9c3b246bd8f4e1d2a353c80f0fb119ae407879c8cbf20043ba465b90021d7a324c8130ff1191e40987488c6f208c3a245d78fe2175a317c7eb0bad18b63f385d687331ebc1cc45d38f5a0e62000c7230001163e39980008a931c9c00045458e42019c38d869e8387075c0e140e183ba038218cc71d06310d360f2834c858b079416242f3805a0bca120c3bb048107061dd81c0821f00a4087407383ba01ca27fc7191d7113f6012880c89f70eec55144f980823a6a26cc5571cf513461dd8e6081e3079407840eb83ca03aa077c1e501dd0fa61dd83e881db079407641a983c206a20d3c1e1034d11b61df846c83a7077c0e941cf83be073a265c7210d81131e39086be88e31c8435e43e787760f9a1f6c3bb07d911be1e084fa88d70f0427c43e587760f9220ac3bd082910461de841088270ef42094469878213f2226c3c109fd10ae1df846887e30efc238416783c6059a0b1c1e302c50f6e1df846a87b30efc23743d78e3e1baa0e6c1df039907460ef81d0876f1c6c387438d8e361c321abc71b0e1509de38e870484df0eec13740d983c60362110c0911c6907fe310899683fb0e642eb8e690f6107e61cc87b30f6106b601e8e9082f7071c74f413d810e174a083c4d10bba132a036c06d027a20d45ef80670e421c7c0d685f90c8205ec0838806827b2f0409e8655035904f6033871f00da1c840d685f90c82193c0fe85e70bbe0ed41d181f9057604f42be808d068e0ba44418278827b06b45ef80670e3e01b439085f90c8208bc31f8419078213fc290813d060e03545cf413d835a07e42ef83a303fa2f7c1e0813d0bda13fc29d84fd076a0aec033871f00da1c842fc86410c7e193c175827704da0f5c73d844d09b22e7a0fccbdf00ce1c7c03687210bf2190431f83c10bce177c1da83b1074602240fc857d068e0ba4175831500720f5c00581fb04b507e604480670e3e01b439085f90c8218fc5ef83c10be217b42ef84ff09fa14ec01c83d700160f6422441ad97be0f040d641af9b4a1e120d6c06d00ce0f1a036c06d178104e6015800a81a702240694105877e11c40c280cc80ef009c227406d835e01dc082865501222f7c1e081fd00ce0edc2f885ed0bbe0ed41d883a30c0606b4267846d0e7a0744036853b007e0c4c005822b028607fc2a2406d8bbe0e8c1db81d100da0f0427d83dd027207b601f874082732fa409c85df07460edc0e88b2116ea2d3c5d881b3083e25520d6c067056200ec1408229068e07e203bc07717be17c40fe85df098e2e7c1e083b70bda179c1d583a3035a0ba417583130a7613fc27d857d011a07b40e9818702220afa0fcc067076e177c1da83b107460ac401d813504fa002c18981f9039e099403480c283db019c1db85f1076a0ac401d80c70452002c03480f0835b0f0403383b70bda179c2ef83b107460d1c2be84fd09fe14ec01f8313026a08ac11682e703a209c46f681430efa002a0d5c72b000104e62508b20826b0ac401d822c820b2e7c03bcbc103da2fa410681ab00ee024409a8bdf035a07f409c84f704422fc408286ed0a9218343558bec844317ec2f885ed088e01b41ed8220827308340d58077012204d45ef85fb0e4213ec09c81050c6e06bc1ab84a107e21a2459089a7007208d411d86a700150d5e28085fb03fa17c42ef8309099e00e4005800d07c62ec420f82759d8a0fd209ac5fb076a0ec409a825c83db2f7c0d585fb041a17b42ef81ec84d300841e641ad80ee02440d585fb0bf207f42f885ed0bbe38d423784fd09fe125c26784730a020f74290853b07f200e43df800b104200343da83cf176105fe76183ca80ef2f040d580770c1a10aa03bc5f103fa177c26381ab0bf608342f383470afa09d427e84ff027214840d680771736163c2f385df0afa1c7c5e58269163a02240bf83570eaa18ac3a741ad841a0fe43e087c510461f943e687910ed60c2411781ad042a0c1c17342758bce177c2be8771071a09d42c7c49b17a10e362ef85f103fa131c38e871b071a29f22c5c3bf01ad09d60fe8bda835709d432a864f178206ac1a3842b8be207f42ef84c70e42))) (q (q (ReplayFast.packedGroup 6 0x188c20945ed8bfa17dc341867d09da132a2f3c4f108e1177e35f87c68b57153c2b2c5c106e1017e001800d1b4a18dc3c783f700be0854290814d060e052229fc37d0b7e06140e744dd81e203ac16889108917154c1eb40dd8a9e037222ac619078d0a2e3cd828a8813170c1c2c3850719100e32a828104fa0d741ffc2d705350fce242882a87d70dac33c8276812f025c04a809910e5025e471809710ad0d9e1b38276878b186435a86a28773166c2d08468876b165c2ce846887631ad433f406180c21f7a181c06106050b2603082c8834701840d143a380c227821cac0610db90dc603085f4867701841dc4309899611c4169821b852209f20ffc52107e5035e239849708d9019e26e897880cb05b4480406180c20efc032806701ad070e01080ef86760f3205cc4b707e101e62db837703f901c6484895d02d628c2036c8cf125e05bc49640618e7201b418480b9142a01c40ff806d061202e4032872100ce1c7c31f84190c8208bc5e8806117622e7c10d87b70f721e3c3e78213078a1152030c07103fe17c42f383eb00da0c2405c848b00c21c24383868700ca1c84033871f0c7e2f4438e8711076a0e8c2b285690dde29bc539868b0d5a1a244f58a67057603041fd80a312be29a40eb81c30a7e0dc2038c309106a01e45c5406180c201c203cc871061207fc2f885e707d601b405c848b01de2854390807100f20e5453582670d1627a2077c5e700da0c2405c80650e42019c38f863f0832190411783bd01de177c2be808d001628545d8800d0cb21ef46fb81f105da0ffa0ffc06d0612019439080670e3e18fc320843d076a0ec4750825b03fe2fc21ffc0651b510c2639c806d17d20fac0328bd1077a019c390871d0be2179c2d583c308ea180c24580710ca62fc435586ed14dd086e1e5801b15f103be03680ef00862e7a077cbd100ca0fac03387210e3e1c6c2f885e701de190431f806d007a02e41ff821b09161a945908bed17e22854151849f13cd03be036820d17a217c42ef83b507620e8c0208037007a074c077826306120ffc2018be908122c822a2c9211322048c45744098812151411d8ace8a8b249c4d880a710d910261d883a3041a0c542f68e4108122d3c0938125159e08ec45344098e421c7c2048a11131e18ac5094409893e2fc43298544861300f40048bd100ca019c3b0840917d20c243018b210ca6127c5f84761807a177c004806500ce17c42078e3b09991376521816b122d0eae046818e80cb019445c43958e3a01c453686f109b901e6390871d0729019603286130ec1019603283eb0be2179c248807107560ed430a829b0e3a01e43038be117062bc414486ed13a101e61f5861500ca17c42f3849111de246c31383b5076201e40ff825c923701941f585f10bce12443768070923317ec0054911811209f2477cbf111de1ce4355860717d123be2f880650e3a1c84477873907d6179c309848b142a29ba477c73911de2fc245cc06517a11d8639c83b507620eac1d1847508f23a0232cc021079501e6390871f0e3a29bc4d6862b14e5019603c8bde80c3018432c806487c71d8409743dd8466035203cc0790e710dd61ba80b280f322e40368079096e2c841f18b4f07ba2dd40d985df0746074c390871d0c0e24445f486ab12f90f762fc83dd121d244645c88ef8c0e2fa435588ee917317e403688b917e1243e047857507b10f762f885e707d601e422e846907ba125245ac6ef12a501e62fc83eb076a0eac048846d116a0a6c2fc861700f122d603685f90a8a17ec1f585f10bce09f445a800b07c21252483c09104fd119e048828087c70f8c03384f900d90f8e48385fb089a11bc233890f00160f8c2fd844d08ce019c487800b0aea17c42f685df0746181c03684b7082a0744228806f0289243e020806c920f14bc0364457893a370422b48f380861052184c62711e60c22481c035004a091404044a5804a1292479c067076a0ec4209803711e50dc61b885d691df1bb4030473997da0fae39c83ea91d308d410948e78626050a414c02110510fae32783eb0e421c742f885e70c1a123433d48df892e16d246bce0f0fe9233618388cb85da0b9a464c64f0c0520e63278838918701ac06248c1971e0f2a45ec22f1b9922e603387210e3612d434f48b5876a0e8c01e80430575229611a821491330a8c1094897806e105244ac0371123008c005488f8c9e223630686028403080417445d58baa18b2444c8b902462502441c347050121fe06184cc90fb1cbc10a4877848a20ea438c6f30df2019241ec021083e20a241dc03504510fae30683bf0c9a0faa41cc6110c0520ae326846c904f20b436d482586560f5a411c2d101d920862ca857c9037022c0054819805a0fa240bc0430459204e1c381d09023155c2a7840e8d631ac41fa480f85a203c2406c49b08ad202e35e87d4901311d41e78459100f14042b184689003064c3ffc0a10c8e1ca23fcc2fd05d11fc629087ef8a0211ba3f5c60b0fd31864301446b8a0211aa3f3c0170e5d1f960d5865f02e91f860e780cc8fbf0d8c16683b88fbb187c20947d995da2bac1dc47d796ca2d8c1dc47cd89da39f23e2c61d0f891f2627384128f8b091c11447c18c16095c21e86428f7717dc20947b58c36104a3bcc4430ef11ece00a87288f6312b43be47af9b6607ba3d6c4ad086a) (ReplayFast.packedGroup 6 0x1b143638119129224ec2a380f70636036a282c69d10ea227c0f281df03aa07840f1885511a627fc2d781030e261bbc36286c7023223e447885830a8e0c6c07c80db8a0a1f8c3f68ad50eda18b406d815890eb1a740ef81e113fe1bf4081483d83be0784489816b12e918ee2f783af07ae079444281e3117e18ec31c899b0106015456647ab8c96223237bc69d0dee2902033c69d03be078403346f783be078448a46f583be078c00181448de707940f08875012a239235ac6190ee11a760ef81e103162dca2e7c1e503be259444980a513d9152e32586b50c321a82291c64b13310f3e25e89cc85cb0b2c35741bb84ae081a0cec1df03c2062c29181bb079e0b940ce86f50de628c20cec19d0a46077c0f0818b05ca06ec1e78a330dfe29b2172c1bb0be617a424841bb83be07840c585230442024432a83d903762dac5b784730e720a0c32a8467053a125c1df85e10be60b945aa82b1099e188c301860716ce1aac34985cf0cc50b962f983b30caa119c14e84970e7202441d783a90bd20e8410682bb13722d744fe895b05ca106417985130fad0b9605f830705c906ee32a809107b211cc39c828308ce08841df81df03c2062c291869d096a0acc5ae8b550c061854309860716a22d645b38235107906de0db86f70de225ea0dbc8b5129505563ed881d03b501d63b6875b140d01ce0db84e1059607f41cc8197033601d45eb8073036605520dbc2cb037606e40db839900ea2f5c4bb436f83be252c0f0837714150c7e5eb80750a962822163c1df03c20dba071c31f058e01541cc87ab00ea038a1b7c36f141727fc0814a0980ae137c503c15901c7064c07147ab80aa0b1c3d58158940b1a1c1db49ff8bc20e841c645238bc20e841c6852291ff07940ef886105962532454c1df03c2253c0b688fe80cb077c0f08064913f077c0f081e3113e05b4454497780e6064c0aa4915922a05ac4bb48ab82d6164c4bc48a383be07840f188ab02d6228a291c1df03c2040c2f483a904ee2544377852292a3077c0f086fd0de2019a377c1df03c21bbc032c06512a127f61d483b305350f3e5b08adb08f22daa07dc01f01f60f3a4cec99d196d27ee19f82e893f30cf417449f7856208a24fac6530d4527ce00c802108f927c62cd8e8493df04fc2e281ce920f195448349eb85ae03c228dc5190a360dc24f4c48507b1279e32982b90501279674e88730fb9278e20a84e51d2127861ec84e307e11a5e34b84e70995225e219889693bf127c71049d9868e1ce22e5c5cb0719275e0128a0293ab15d422649d3856a0a9c19d49d18d9e0cc436b49cf85d20c9417541c58bb6177474881c508211f7e1bc820b0fbe27fa2d5c4e3076a11342d58468939b19441f842f387760bca4b9c3f30b760f624b8c2ff13fd23160ef81e3143225c409088c4918f077c0f18a1d12e6048446349c78a4205124e2c143028e010429949c3807203124e0c5f30bd21dc43018605092926fe0f281df1c3926f6560842717a526ee2f781e50be6078c03d8083004e111a4dcc1e503be26de01e84b7018926d620c807c9367386c0f749b196ba108455849af887a097211fc1df03c608fa460c02111811eae76087aa81eb029458340ef81ee03d407749ad860e390a31bc6370a9126a6214841f1579257e274895e81970cb4192822a8193032400380ca934f0cfc19d49a5810e071c0bd89a3830e26862cd82be933f10f401b8412933b321c0d98cbc933318143f44997810201ec2a884f306e126562508de28a7b1a6c1db45398a7a176c29c4993864e0b3c10c826283b70c8c0ed498f8066052a4c6c98f05d6072e0e5837d03a214b44c6498f87061d840e8898d8b7e11324c5c5fd131308b411582e705d60dec167832d05f60cea4c3c5570a9e10524c2c623008615fc2be85bb0a563a4214cc5d90bca133214bc299052e0cea4c1c08b096e11b23e4ce9108121a92361c6c30f9239f2321c61d0c85260632884bd08d925fe2dd84ce88e3139c238437586ea200a481c07b058a240a4bec59904ed07ee00181fb0451259e13e8005000e08a42fb82068fef09dc36b45cf8b9e1fda4afc2d1017a03b24adc293092925562de838c92a719541c0837908cd0e162e3838492830dfc1c649398d3e1aa41698e7c926b1954483822108263a44439c5b910e524be355866290271714409492d853a09f2495c65304f9248623b8765079d247e32a873904fa0dec167833a8b4b169415f47fd8b420afa35ec6bd0ff924762a7853a923717140e846c18d821f522f8c0430be1245e27884ca922316741b8490980863a42483c09108d9124e27184cc891f124c2f2848e920300d41268224902f188c40b48ef8b76239e2e0844c91c70a041ae827c919f0a9416e82d90452001c13e48b984a220ea27ac6530c421aa216fc4f505be03b2439c551059121c624f845a90db188c02182290fe60a0241ac483085e0dc2415c0910caa188c021846704521fce13e83790fbf0c9c390479b85021c8413e4761870604fc2e281d28e731954483472185aa0d7419d471f845208942fe837905011afe01d86be8e3b2d540c98b2a8e37064c556471183be078c473470983be07841a381868e0f07940ef86be8dbb00a40f081e31c891afe15880c28d5b106404146898056045a320c1e103c6045a2fac41f0c620fd471187f28be3)) (q (ReplayFast.packedGroup 6 0xdbe30f87c886d718543ef43598122247a1aac42d10690d460488402869721b440b407189c601c205dc68701750d262428972813f003c04f4323855e1c7a18fc9eb09b90c6e4158816863300ec4fb42e58c9a27a2130c61300561474738425f84c20eb412f42cb811626da163c64b078903762dc80dc8587022438342bd81121afa146c2b309e90a2e1a383aa847f0234441421d8c361f020fac61f0f5907761e086e081c3195407041db870627ba0ecc08913cd06e6020823e836f022c4dc419d8c4624220cdc61b133d06661c585ca8323188c4794183811a1c220b8c37f12a905be2d183ea82b3195423341578c2e20620aac5a70631040e239846c81df193c149820504160014012827d13260b9a071c4e901d9038604883d881bf0dac06dc59f04ed01d61de8e5c80e7107c32c407189ca1e72036c4a1054616d2033c33d13a501962c085d90afd01260ef81e10d3a282c03386fd00e61c5c033869d033a195c0f281df03aa078444f854d064601c40b6858910c227fc08185ad0092015c26f80df00ea1f6c1c982c3105a1b6c036867300c9012603381df03c21a74038816d13fe040c2d681e510c21624039889f0a9a1c5c0ea804909b60552024c0670d3a01c40b681df128a07840ce860d106627fc08185ad0b1201cc44f83230a9a1c5c32b85ef0be60ecc4a3804901b60f0c03a86650ce201943758627088e38f4265407583be079443081d5129a23fc270807481b7077c0f0869d033a019c038816d13fe040c0f288610b1201cc44f83230a9a0ebc1d483b30742036c4a483d10dde19e403680931d01036e07b81590a0e1fb43b3404983be251c4a281e510c2153438b85ef0be6011c02a804912461e5c06d80e108a220541e887ed129203dc28340718d3a019c2b380670d3a077c0f088d303ca215444f819d13fe040c1bb85af00e60c8c2a6871703aa01c4070881d103e1f6c0fc84db09c223dc47e86750ce20d22070c54d03b501c60f081e510aa1a74033889f00e2015c47a805511b2077c469819d05960b0c15e88fd11c223ac31e866701c101c60ef81e10d3a06744ff810300ce234c2d781e510aa01cc44f83230a9a1c5c32b81d501c603bc47e807107260b0c47086750ce623dc2c1806480e307840ea889f03ca21540ef88d30b5e03bc47e807109b613fc47b40ef8596138403840e38d3a159c03340e183c2019c34e816d106206741d783b3008e09941318611043a180a038c0710bae1d6c07040db83be079443081d50c4e18f406d40df80ae137c03ac0750bad036e0ec894c80e7019c34e807302da077c0b7894f03c227fc06d86ef020501ce033869d0a0a01ca05dc20d03be07841d983a101460a8c15d88d0812b006c3af407383be0784454817111a901c60d981b90eae055a033c1e100ce23ec34e81df13fe1bec08140678d3a01cc0338095058e01c204ac1e503be1a74039816b10ca067438c8715107a25e4338895d012a2a7a033c1e503be1a74039816b10ca17841d082bd059624dc41e853d03ca077c34e807302d62194165883d033a0784161806d0ce606dc033407183be1a74039816b1146078403885470a9a25b437b89ff02061b144a8407183be1a74039816b11460784038832306361bdc49e89ff02061b1c4a8407183ca077c34e807302d621941a588a3033a195c2f781d503c217cc2e98e75073219ac35386851c622f5c18f89590176038c06f80ef03fa22ac2c881970b1a01c40ac896d0ce2011c1e8883d08a2189c0c840ef8d3a01cc0b581df125225640f28865033a195c2f983b30b9a0664357883d0c7a132c0778067036e1a6434d841712c903be0f281df0d3a01cc0b588650696228c0ce865703c219cc338806d12ba024c146818308fa27cc07741998146077c34e807302d617840f085f307421a1c2518965099e0fec4b785b3076e040a06fc1d500e60d2c73a80bb0ba61a1439d81e503be1a740b58865033a195c2f081e10742037c049809500da01c433c867500ce20f41728a05036d02ee0f281df0d3a01cc0b588650696067432b81e109b61384038883d0cea01b4049828a80e71a740ce81e503be07540f085f30766078c41b894b117e22140cc80bb03ea1bdc38b854d0c1a27fc081837700e628fc0ee86270996192c0cd8a370d2e180a0cdc1d50d3a077c4a581e5110a078c45f81f50dee1c5c2a680bb033207840ce89ff02060ddc0398a3f0b6e195c26b80a703360b0c4e4867300ce164c3ed88268337174c0fe873b0336037a0eec7170cae1bac0ee8a43103e19cc0fc82c3139107d634e836f017606640f2888503c622fc0ef894b033a195c0ea81e113fe040c389863b147e0b2c03981f90ba2151c4178a3b0db61b1452140bb8332079444281e3117e077c4a5869d033a195c0ea81e1072e0c8c18d86f7140227fc08185b70d8e1b240338a3b0b26151c07b86db017620b404980950fb6272403884e10cea28fa0ccc69d033a0e441c9835503320d440ca8359139228045218673147e07d40f2888509c2078c45f8eb70a8e153451d86c90ded07d64e4819d0cd228040f2888503c622fc41b83af0766011c02a8057133628a40fa863504c9160e36d84db0ba9064616584e1032113fe33886ee83b313840ec84fe81b7077c0f0869d10ea14140b689ff020616b438981e510c2162444f81d503c6) (ReplayFast.packedGroup 6 0x21e600a801f15590d4e499835310f202ac431435383ca077c1a9494b8ac60cdc024481b8062206a17ac2f505cd25262e08536843f087c173494785fe185436a494588ee36fa470c37d11c124f648f8162927716f4226493787ae122c2ac846e845708ac167822c86df010c156822905ba0dba494c97d0bfe09da491c6a1097e0e3248fc5550ab611ba48ac2db01e106ee30581ba8b3f153c2cf8370839b0e0c0a481cc922700cc0a1491186520c52308c611040d242e1bc831485a30b4413e436b85fe0daa3fec35f13e1062e170844d08d204440c5818d010e1d821b2c365057d1e7e1b287fc8bff143c2344137826e002a15bc329056d00262ff800913111d2615587488e97181c28b846908de16e43a5853a822b04543cf811a9213186c30142b78aaa2aea12cc0e904b2111404142a9856e0aa2481cd0f0ad235a247fc30f0626073a47ec65501220d0c72f48fb807e050a455c447115523e62cb845d0af923de048865504f923d62cb857c840b0bfc10248ef91de0192478c30b007e23c417342058c2a08120fdc2a503f523ce1758e3705d10b1604682c5030d23c6186832f028514e629c85370aa2104a477c57b0b2e241a475c6a90d4a186473e48e5830e23861c182ea91b30be417441fb848607ea335c0c30cd6031a468c29b0c9e0a022d3c5a71d0907ee14788d10bfa17e40fd48d5807e0c4c11248d3868e023413c48d1851e0a944b348bf80060bfc173836b86d60ba245ac46f0006184c44a40ff829e004407f43ab8bfa0eac1ec48ab8a9e1412454c4270d61228e2ca854f0b720dc244ac8951ce11d2e3a586d4913f11dc22c4899864a0cac368489587da21cc23448938b760dc2446ce7107d2153c48848858c360f1a441c2330e7e0fac109421185da09f4173829d060e08421eec42107b9091601a8244859b185416648198c462062082c6510209164631085908c93006c32444d78ca6135a1a4c64d06911c36013870c903f023440f44678c36119a1cbc61b072d0b0e01d82c28e2300fc3884877877e00f440d4387870e0aea43ac43905910dce1df837290db0acc310822885530aa419d406980d20992432c49507b5218625a8e9c83f708140fd82068b6700ec16185b289ff187412884fe90ab36cc39f483d877a225240cc043103120de044827e8b6702242d94391811612dc01e83909033066c21e8251004620620d6c4b7035920d620f85d19056388c3c585d083af0bb40eb483383660a8c31e48318c8a0b74263482f8036163a416c307025d20ae3c487910b69209e3c88898903f193c14a834104fd20766e78548903308a44af807e902f170c1ab45ed8bfa09f415385ec86071404181472f8e5e379240ace0f1bc904b60a7812c8fff15e402447f3836605e23f6c47718991f8e41286d48a9b15340f747df846a21f22dac2350b6904be0d9812f03550e4620983911d211f6e0d987178e2e06aa3e4c01b1c2104be3b1812e86970acc329834a872306dc25b839113051f062b4845881bf1b5406f86d08f5b032c030479d8dae1b3c252c3310915128e32884a286070bb436b42cd894a21dc16683028e7708d439d47878036315a214c01508521e5a3b6c4190a020f323b3c4190c591d963068607195d1d6e3b286588e4b11d439240ad8506024c13e829d01591d5e0c9890a8ea30cdc09846938c1a1a4a39dc72f11311cd626084af06e11c963c587d30e4a196238fc791042d1c661f58dcc8d27181c6be437585460dd2331c2890cc50dd61ba86928e2f197c0bc47158a7e14d2384c23b04251c1e23c8daf1016116237ec49d1c411bee1be81ce8def08d43d746ef893a370a2e5c6130b951a5e30686968dd7183437546e18c1a1b8234bc6150d2d1bae3038cfc8dc3181c6af46db8c1a181c6ca46c58c1a181c66e46bf8c0e18346c546af8b1e12743a846a78042006c62a469d8b1e1f1c4ca469b8036107c3cb46998c92314a34bc6071a911a1614487348cd717240e74669851236c2333c6070c1a346a050c47b05120282332c19308f60a243ff46498032005c6604369846a26cc47441a7834e0d7c162c36904fd038e16d80e2810301ec1628080820b076415c84bd020918f671f83f48c770a7424b80848c6b128415180848c5b11cc3cb45d5803e332a2e9c41f0f8e1ef42e8c3f501ae01ca2e6c4a10d65172e303860d1ae116d60f783eb11d116ce2fc85f7056204d418c87f301a516be20f8c1884cb08a4116832704c915362a686628b5b10841fa45ab870e073a2c9c30b04591646159822c8b1b16ec41045898ec2061a2c1c5f906860bac1c082808b030cf41b1827e8aff0fc423685b90b2e15ea2b2c46d0b7615ea0ebc22f03e101e60eb80788a9b19243c341af835e0fd22a3c5eb0a7514f61bc853c8a0f17dc283453d86f6205a283c525130e11ba282c3f113c2159227fc035045513d6194816289c30e1c0e944dd83c6078408a44db8a4a10e40c844d78566238a264c8ef0991128e25a83f113ca11b223ec31305cd119e02084390a521052223c5950b3a0f6220bc56f0a75100e20f83f687d70a0c49643c5892e066a0b8c17108990eae2d583f0873316541b84397806e10f420a4393868e0ba20e1c4210466070a1c8c87307e10e2e72081650aaa103a03cc71300f10916122890286ff0de44d34303806a0c0a077c61101dd))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae36e868916f101b60ef81e300960c1c46d814680971c443e1804b00da2cac36e8b770026236c0258711172a01b459580a98a2e11ba036c71100962e543e181df03c60044036858f0e1e1f1c3de852107ea0514237849710f2001c280865508da11cc1e48799171901b63e1801103be078c01c808912b2051424b86d880971f0c0c185e103be17a40f1804b0a421bd40a38145007201b458a844d08de14040548afb002215243c7865d042e085458b829d045e08cc583857d0c16082417081588153137417681c280db078c0ef804b0a42051401c80070f86011c3f5871107de17bc2f983b3074201b43e383f5092e127425080d5015202ac15d888111da249422788bd047621a2055c3ef030617bc2f085f30bd20d4c2278627117a15ec5ec89cd178502a624c85b103c6077c2f081e503aa0e840088e110f22085c10a829d053e0a8405580a904721d54420838d032e06542a088670e2607f206ac7c30e22012c290806d0f8e0fd424e84970f7a078c0ef81450072001c0a386f5008e0fbc2f785f307660e842248353053a0aec10b86530f1e040c06a80110a91035659b87ef01a9040e24b80470e220ebc1d986dd09ba096c170886904fe08cc5be8b79047a11b206ac5cf165e2cd408183c880db078c0ef81470dea060c2f085e91c1e1d3c10b8215053a08bc11984c9089a15f40ac82e109ba25c4593404b8f86011c1f785ef0be60fdc06a87c7047608cc707821700960504036874f07ba112445e84c996fe1b7459b43dd83ca077c44580a512ad050641481411629012e3e183f70f8e20a41f785ef0bc214cc025814187ba1d3c57d404b8bde0fbc2f0853307ee1f1c7078217053a1f0c06a823b1052011c2f9806d009605043a788bd08920d4c2648373001a163a45ec689167e220459c404b8f86012c2c748818ca61ad23e1c3ef0e2217bc0ef85f303c622f446f87c3028e244c2908ab707ee01b43e38acb1c1e194c10b829d1102113c4b7c6b50891237e1f788bd0e22077c0f188df15522adc4aac039138e20a246fc3c103be078c01981450a42237c006870e91bf078c0ef8033028a14843888a0312aa2c2a45ec5ef0bc2077c0f1853311be2b023e1c1df03c61f0c290814508de00cc45e8517155922f63888ab70fd62a9427e801703261e44358821701520a743aa47c38fd61c441fb87c30f8e1dcc70788bd000e000c0198141156e113403682170ac62b2c14e865305020cdc17084dd155a37bc55248bd8e1e22f44a7caa50036005c55c8689155922f6006871112aa2b8c00d8017171a1c4445e868916551fae38883ef0306077c0f18b5516c60f043f58ab10066244c0a283070a4222f406a83f7105225545ac822f0f7e2c0c00689bb1b7601b456d83cb16de11ec2918b6a8fd7060c5b183c103be078c4a7896f0a42051c0a2846f060e00e42808b030fd61e44711878b07ea125c24e8b61120e11cc1e4851316b11fae388818316aa197410a8de50fd525be4b781830e222d544148b0307ee1f1c7078b630782035432e806d0fd708cc5b38b6f16a2194c3f5496f83061c445aa882916060fdc3df8743129e077c0f183070286000c56d80d100ba08bc119897116a120a60ef81e30072022441483070285253e0c1800f15b50fae0018e7083ff125c0ff40b181620fac04d4203875e0ecc10582030c16098a49fcb3303262ba2492c3af076600fc6f44905920a253c5cb4905846608ec5c043dd8dba1a2458383dd1619070e36e8689160e070c586488183ca077c44089db014a24fa38fc4fd0e3d20a601c81e503be068441480c49143007c2c74887804207c2434c1e503be21a4053892490f322845c945cf90f22cba04bc1e503c6173a049c1e503c2025c48288870126272a4b6c5e10bd202341b9857c8d1307840f185150d110906242824092cf0f7c234495d8c3a1dc2476cb1515822e541f785ef075e07942f983b317a626f42278263047621a40688aea90a3004c6db40bb97222eec2f081e503c217cc1d983a1161e133c15d82a30176214405388ec89a310c4268485383ca0784068819310a5256e047818692ab07940f1807b00fa08bc20c80d4917b07940f1802700f601f422188bc91bf00cc0a248db8a421c3a422c0050bc2077c0f085e90092061c2bc475583ca077c0f0885101562132027caff15521d5457d404b83ca078c027804b1089228624e8b0a80ab17bc1d781e503c217cc1d981e304c6113c55e88571142015446d48bd875e07941d981e3045e098c4da80d490ab0e844794829853a237a3ffc7990af1173e019807c889707940ef844b0b9d19de2f085e904d602343ff423d847a0a0c23986770f7300840f281e30f2e000420c8dd9117a020a39ec4a107f119de1e185f30bd2256c5c4430383ca077c15e85e10be6232403a8621099d08f64aa8655077e0f0c2f985e912b60a0c23981e503be0ea41d9829b0cee0c0c42a82bd0e7a07940ef82bd119201d430e89331052196411e87b90c8e257239ec3af07520ecc1d0873d15c121565c48b9d002a0a0c42a495d95de027c58b495983ca077c4e14303878617cc2f4895b07520ecc14d86770cf211cc55a8283004236c4181875e8e7b1cf45834955878625462f985e90919253e11e823b16ed0d4e0f281df06a5206e1df881a929b007c00d8ad4926726a456284211769) (q (ReplayFast.packedGroup 6 0x60c07e82c30185051e2f085e90af603820a0c08b1301030e07e8907092e013c02b8b73036e006c394877301c2158c0bb882f0f8e030c38e8b9107ea108455b80231035030e48384970282015c3e48791042a015c00d87290ee61f243c8882f0f8e03f4070804f02821e9c04581e503be030c01881b70ac605dc0a383f502a310845664147927e2af436e823316f5050602b801b01461ca43b980fd036e013c18382e701c2158c0bb8179024e1acc180893e81fb03f45b941038ac61f6a07ec057009e03842b180a300361f6c58f4057809e17842f4818315ca03f408180e1120e158c2bd849703062d6407e8057036e2e843598e170a4202a4597410396b217840f281df0bd22e942be85690092015c2c787290faa1dcc22d845902ee125c04c80c904ce1bca07ec01700322cbc36e8b7881eb007c0108ad50dba2b7a03ac64b1c79013e19b8049009e0014003896c809f0cdc17483010bc217a419b804903be078407a81870afa011c1d0890711e61ce4141815903be07840c3804705d60c1c17482ed0782012405185e103ca17cc0f182bd04460864159800b099e003410080750a420fec041804f025e36c45a840758086188c2378e910d9a119403a40f783661f9207ac0490bc2077c0f085e90af6256c2bb40d5804618a205dc2ff0e4502ae159892a8147011c5a64097803a163a049c3bd0ca638f202ac02d00a901ee30288c880f300646d8406d9176048c50d4057808e2d6458687db168d0156149861080a70ebc0f283b303c6098c12e8037004a01f2028c3bd11090136708882a809714542374047808e012c0198acc80970134023804b083207940ef81e302860c1c56680970106008c1178af716821f9c10a404d8e222e72023c04d00961c440c181e503c2078c02a8b55008e016402d807b107e014402b4047809a01543888047172a0146025871103721a24029404780960ecc38883af008e014412d80930306013402a80578e3a2b8a029cb9108422e32028c7110306013402a80470096106436e8ae316561c740498079172210840008b8d0e8e1d740ab82f308e6140404e805701f90136023804b0e220ebc0f283b303c6003c0288011009a014c4218ad50dba096a02ac0550146011c0258711030617840f285f307660e840f181b916ba26c4213806d16b22d9c581888116de133c15d84a1054622dc02b887a814701540c18b62812707940f081e3109e015c44e407983be078c020814303720ef402584190e22060c2f083af03ca17cc2f483b304b6098c30d860b082615ec02482e11bba162c301800504e6194c43f405580aa06e403d81df03c6010403c407b8096060c2f081e503be07842f481e300b2016c41f884102da15ec42440558096060c2f081e503be07842f481e300aa01ec02c823900b608dc41f884102da05ac42488470af6250442585b706ee024c5bd86dd127d024e389804b03aa10842128423012602ac5a04093832e06540fe407b87661c441d7804700f6096c7088791135a085203dc05500f638443c88b890bc217a40c181e503be217c0f0884f02da21bc2bd81e31086012c20c86dd127e108410a8307028e13dc43582f301ee2cba03dc04b03be07840f18057113a229c03d86dd127e207403680a515a2064c57d407b96f6207403680f480ab012c11983b30e220ebc02381e704b6060c2f081e503be07842f4807b00ae213c42f8e1102da0154437407b830617840ef81e10bd2078c44e88a71c2205b445980558afa1954048805480db077c0f1895480ab1e243c8821504260c1c14e827d0506232c0f5404b8e2201b402a86dd009601ec0518ae9172203545bd80d10125028e03680550dba1c440ef81e30082050c18380a315c62b7c119801310f9028e03d806d00aa1b74388800f01a22e745c480938466017631b805c80f71c4402a804b0bde17840f281df03c6024c01c8089034205140a1829d060e01ec5748b910a661a2410b8ba10f921e42049c0550dba01b4025871103be078c5878ad116162c1c020800f046601e6049814280ab01540dc8079162a015403dc041077a022403d800a80f301540dc818316c601540dc8b3700aa06e41d783a907660e843ec806d0022077c0f18041028605140dc81830bc207940f085e901a2064c426883f10ae00040a8815307f61d0c3a3885900ba026c04e84d3058211cc48385790092216c4a082e10b0a2174429834f00f101560258ae916661c44025818316ba064c5c881e503be078c02a8b0f007202240d08143053a0c1c38f40558e2201b4023804b00aa17bc0f281e10be6028c06880bb10ae194c4b74093860e21f2036c06d00962efa036c04b00da07940f181b9159a1c340c185e10bd215ec5d38aeb0f2e11cc23b80e1178501ee00281df03c601040a281b9077a07942f985e912b206841fd840715ee06dc422826704e6024c30183e1091901b6006806d01aa01ec552801915690356574801916f501ee0208711075e07941d981e3012e26bc03d406d801a1c440c185e103be17a40f186dd129a01b41de81b9008205140a18373001615e4044867700920b84138820b0406185c04b8b0d12060fec225406d95d2005c599404b8bde17840ef81e300960c1c48989c501aa253c03640d583be078c0258307028e14841fb87c70bde17844e2858f001e004c008801515aa) (ReplayFast.packedGroup 6 0xeaa0efc04710e90756023834a8387011c16641c1808e1cd20dfc047094506f6023851a80cf011c03341bb808e0dfa0dcc047052d06de02389968347011c4e94197808e21ca0cac0471315060e023879a82f3011c1ac4177808e1c820b6c04706a9055e023893482a3011c18d4061808e01820a3c0470591049e02381a2824b011c1434123808e0e8a090c0470729043e023837081fb011c19d40fb808e17dc74885bb13c611bc283839881f311fc07c80f5800a11b205dc047017603e423683f107a2228c207404f808e02ec07c877b009e001c07a40f9885a11fc23683e9000e1eea07ac8a307e1037602384850c1e07041f28005000610c4217842d0692128c17283710b3219ec34182d9122d02ee00283df08d902b604583ce814703b41a682d080ab0514029c32902cd01260238027086614bc20884150bee0124738838f076a138c2848892809f186c71540498bee0ff41f440478306013c0f28af716e62f743448b410326012402a80530e521dcc2f780470bc214ec1d781df07420af418a844d05d601e62b1833702ed01b6013881a80ab014c57b8b1f1682064c03c4049809e0eec2f085e90146185c02a860300da0124056872708c215f2056c04f014601b402483af0742011c30b805505d60c541dd86030bc217a406e819d08ca1ffa036c04f0776028c30b80550c0609b405d4055808e188c42a804f0146185c01683af03c6079438686230766186c1318207077617cc2f4806d00aa09ac248800b080a055a036c04f014600b41d781e303ca1c3431183b30c36098c2f9861f09960e840238315015a06dc15d8373081a01b407a40ad860e390c051c1e3009e079438680470bde17841d783b3074202b429b810f062a096c07d80fd01f2028a087c5e1008e17bc056853703c6013c0f2870d0776077c2f983b3057a188c0218191033a1e0413282b3099a1954723814681f7178402385ef0a6e078c02781e50e1a0ebc1d983a1062a096c07d80fd81fa182430d84310eea191400184d10d920b9a07ec905158a2ad411a8ab681f7028c0ef81e30a8903e607c8127024a393207cc0a303be078c4588121124d01b62f783af07ae0e842f083b7014601b446389dd14362644345862b17c501b61d085e1076e077c036893112861a2c5f7406d8bde0ebc1eb80a303c6048c03688af0c562f9a07ac0a303be078c07a8889118903d605181df03c623140938125115902b6056804f0bc217a432a857d1c9502b602783bb0bde17841d783a90bd202b41eb86130f32144c30184690d9e101c2be897d01220fca056c61b0ee10266003807c80b7126c3b4405380a62bdc36e80171681014e0298019003a2b541d083af07520ecc02786890fb1014e006804f075e07841d483b30742078c57080171cb62c9a027c18301ea0efc027810f02a21934029861b1381014e07c80f5021e06dc5d7809915de2c5c00d807903262ce402980fd004610640b64053975e028c07c80f5021e06dc04c8b1715de006c3948e39036617bc0f281df0be6078c2288ac501a2218c42080af00b6125c42f85f100a5026607c80f5009e043c0db8baf08e610a404c8419015a05b45528aa9003601e438d810f0132106405680fb02db07940f1870a81f72ebc027847308522a9400d875f0a021902056c0a301f22ebc0278473085203d40a8864d021e06dc0f081e3001a001407d8aa515521ca43af81b300f238e42808193155a00a408c8ab505da02b46d840fb8132106408781e503c6020c02985f101ea054432683bf0c1a0c0a04cc04f175e11cc04c879681f32ebc07a804f15b6006c051810f036e2c0c550847303ca077c0ea81e103c6163c70887bd0f1205b4558803702f2020c03e822f004a008c5a88b230cb21cdc0f887b90a86140c1a782ef01f203ec142889b107e06fc0de84df03f905e65d7804f15b6006c3b3416d821e2ebc027847308522d9c30d80f502a219341df89c082a3013c2f985e90929043e02785f30bd212545df80f50c9a013c5b98baf047a07940f1810f02da163c2a487bd0f1e05440bc81950832020c1178251037201f40038196837307940f1858f0f7a065420c8083045e15243c78005032f013c5d7823d173a24b41094195975e013c2398659171105e601281ba82a32dcc087816d175e054407e416d809e2ebc11e800d0042006c00a8adf03762a92087c04f175e08f40b68021003625340878ade82db03d4326804f175e11cc2c787bd09aa1e5c5d787290ee6013c23989330ebe14045e980f5009e2ebc11e80a308d2158c231845d137e2c5c3f9833704fd03f65d7862d009d03d64a8804e8187145c18086d680f3028c0d5865f00f1026600d80f4812b0c0408a4079836605cc4a580f680af158c44f404f95ee17842f480c3030615f402b801b009e2d8423b80fd16c5013e0618183009e015c03c81e503be0af42f085e90afa006c04c816b009e015c06181830bc217a42be807903ca077c15e801b0129026600d8477012b2f0c000875d008e0ebc1d084690a02042c59a8de105da243203cc5e10bd215f400d80a3012a11dc5b08b11036605b4098844d032602642908b35025e1b741838b7d05ce0bb403c409580360ebc1d483b3074202543eb8b1502db028c0a98bc2812b17842f4857d08d2140404a416b8ad237520a9c5690fb503f63d184688187))) (q (q (ReplayFast.packedGroup 6 0x37340f88283042103ee02186db03ce0d0407d86670dd6148409544799c1e37dc23c459d919a08522c6c6070c1a30d22c2c60d0c0e31fa2c1c6970b9600842c745818dd6150601f83130a810ee62fc808d0b06074a0d4c3b9035115e617386d3065624da2afc0210ab71ca42c787cf0ab31ef440445418bee08b229fc03901990ec61cf854085ab192c30283b0858702440568141097a076415c853f12560b0c064422b849220ea111c2d505cd032e021822b0446032c173454d861603f225dc4bb021d15162178525082904ae0d9814f02561e522a1c4b9021d150616d866a88e3179c23884128a7b005c0d54537803230f207fc7950cb603fa299c8310c7d0e2607d852b0bee02440ab8389094e13662b5810e89471b4436b855910490f4600982330729071616483d109b200f40e2419d8b2a261c0ce420b8086188c0138071912e10cc038820b082501c6038877c838b17740e244058ca6128a193c4b50809090e193824284cb0054132431d807a0c72122c0250489098e1ce826280c71474031419d8086067228dc01b12410f7e1a288e486df18841b740eb81e603aa168c4ed05a10b5619682d4870700cc1ef4133870604ca05ac04101690a5e010829681bb193406e4049806e0122288c61f0f61141601d87488a0716ec47c44f9867a236224cc4c3093113861b0897c8593155c16444df8c3a22e226ec0890bd91356152821a82730eec09c44d38aa6043a268c2890e7d0df62e085c30d5103ae00e801f0d3101f6075807c836f17042e1869e81db1544279810e81d7043c2aa80ed01d60b6c0db41d18b7e0df40c281d085ab0b5473744cb8b2e16e408744c9881a15c408744c78b7214ec2f1857c864b194c19282e10b02080c14041d3811a0d1c11f81d304fd060617b82fb01f9046618082e90152145c085811903021ff225fc025008d12b61a3813689470ae4044827d0586031a24cc03d0fb911662ee865108b10b8e1a382e2891b1ef46fb87b70f1e11e610a8467919a221a232c575011e0f6c25984a708d211340b2854f0b42043a231c6f90d2902660ad8098818b03142d580c688bf001411ec6130479027e1448479013d1176215846d011e15ea04cc0050131116625c8938866b157c19a83d688af00fc228c3130459100e26a8ec30805112e23f810e831306243fc4449846a0e52221c003000a16ec2df80cc845b08b417344298ade17742ec833b089a19342e0886481f3129c07c44259c8620944a3418189ee060408c44238a5e0104029846e881b113423484078a561434087418985fa062417344058ca2218430f8007081e0b2423643fd805a13421fbc5f70da90eae237852b08d2001c28383ab0ad610b408743f5883e0dc420143f1882a252420940c18b92030427043e18c26144c1f289671ce104ae3b1812a87bf149c0af814887bb056c48943cf8aa211ba139c4bf04e50f2e18082e6876f16e42be43b3801a011a1d7c01f003600545f94243862a090c07e4263873e0c3c13142f586160bd203fc25100fd02e604580b88757001c0028e7107ce17dc22f841287471134137c46f1d22278c2dd8595130e043a132c4210f2d09861af81810b4d086e327821a84171704100419f8c12009c1cb8779033e066c2a7859d0b8209940874209877a24220c4c379041608241938176816b14c4259841080ff187441d80350776110c013826f00fe13bc31480b5104505f623b875a826f0ba41d182ea823715d423f8483011e1454284810f023617144ea411b831e06241af85a480c7184c36a86d7077600ac130811b05d20b9c08e833506c2169c0be8e8d026e018a1d4c61f096a055a1d1c32502b21ce44a98060835f109c0d7874087431214676439980661daa1cac73103e10e262fc851103c90dfe23a87ec82cb06240b2818c86ef1a8c18d811286e314843f783cc86d70104209435988ea115a1aac235110d0d4e711878b069f0fd406b83ca83cf15d40f3844c868314bc1a0434d854a03f207dc0fb08990d2e67b852f1af1079e2fc8575011e079a1a0c44d008203ea19dc44d03cf079c23441d385d2273c03041338266074a16ec2dd06530c9c07e431b87120e32181c50d08d10bce21583db0bf200141f640bb896a194407c861f0a1a142405d810f000e14ac430407787da01dc1f242ef8aa2043a023c0471c85071622484c103890b4633884c6859b0cd42af8e4082cb0df40e9406380c60592164c59d058b13ac08742c389de27aa116c22d0456032c17582c186b60dec07e42a98c3a00fc1898607032a002430142a180320a2423c86ab0a99075604681d484830fcc30782e50246090214fc509021d078e28981e2852f005400d8bf4850f0e9c1cd827f04f2194c15d4285982616bc6084273895a043a0e6c1cd03a1084e0158515042509c62dd81c4833b188c0ce89e30b76043a07bc017032603da029c1450296156c029426d8c36010427c838f0a5e119c2dd825b13c615b4087426b8b7e1714226424d86820b12124c249049a03f2132c4e3087e0fa212dc46f0b1a113211ec513042508e621e803700fd08de1d2832d0229084e109846e84470bac173853d06b603f2023c04706d5086602388be8013011c0044213808e2252103c0470f59080e02382a88403011c44641fd808e167a0f3c04711550796023850483c7011c45a41e1808e) (ReplayFast.packedGroup 6 0x14ac162838d075617e4179438d8a4a129c203816d08d10bce2958525058a0eac2fe82f3085a0e343be42f38a561494162840702da0bca1d5c0f902da10aa1d4c435011605b408783b507b505de0bb813682f312dc23240ed811600f406280ed082505de745833d068605dc0bc43a191fa03f21cfc5990d9d0e3600183e886ef184c3ce85991c950dae38488d707150c9e2168e7107ca000c271877c8637366c6ce86ab1b310b2621883e081e30314078880f073e1f82162c4830895079632684870902132c0f2416389ea3a1c0b140f587ca0fb427280f48403260c2cb80b883bf056c08c41b78faa15620cec62308de067422641178c36278c1f584148177023c2ba81e080eb04741b58116809f0efc30f86510c06185425a861f00ea273400384130ca210ac20c8473009e02ec0898796832f0bac1ad82e680eb024403a411380421e1a03ac0750ca2187c1e9407580ea12d4328846d0b2e02ec30f8113095a15ea089c5bd08b101d625a865108da0efc089866d00e9044e25a861f0ca21a8c08981b70635013e02780bb817612d430f8811032e001c4e6856f09ee0c9a05dc4b50c3e194405d85dd03be1f74003858508d9077e2ee84b50c3e19440ef40bb817611a20b6c56f09b102ee2b7856b06ed013e25a8651009e11b4215800710c216e422e85950ae603746b7404f817612d430f8651058a0804430840f1d32001c2758ced139a013c0b685bd1271080616280bb087212d430f8651059233b407c804f0b0624e42e1861304010b2602083a8858b02ec25a861f0cae121c1d08e990a520b1205dc0bb05920e342428d6e871b02ec164811f096a187c328846d0856001c43085b90a710b2625a861f0ca20b2420988610aa214ac0df842b0ad6077c08741bf890e06fa164c2c90ca212d400389cd08da15bc2b5848106ef043c292846e859312d430f86511022065c00389cd08da111c2b781bf8902043a0cbc4b50c3e194420988610a5613dc164842a817712d430f86510ae6065c07c80bb000e2734236856f0ad605b40878525081d02ee05d8439096a187c20981bf10c20eac2c183ec832f12d430f8651032e11b421580070ade15ac20988610aa214fc0efc4f106ed065e25a861f0ca2065c430840f000e13ac4e6856f03be0e320cbc4b50c3e19442958525032e1f7400389cd099616162768376832f14ac0cb82c908d115ce25a85730441160e30f804f02da170c22c45738b0612d430f86510b0a15cc6b780f9009e0e3649c831b071a1a8c1cf87cc8b0b160c2cb861f0af617742de8459009e12522c1c4b5120d0e861d08cf88a7f043c24a85b9085514c62988019001e3042298cc5300262fda1c5c23b0c610dae197838a858b0dac74c8531058910e60028003037d0fae21c810e836f12d432881b70b7a218400389cc809f12d42188609009e0fac3bd404f8ca212d402742c187020de41cf839b11a209e215ac607008606543c9830b061e03f40c08e5705d107261a180fc827b022c0a080ad097a165c09e853f039215ea030c2a7056a018416088368b0309ac37d431f80d60c7a23cc33d08f115e62fc85f70d4227d42e3838c88f30d8c13d40e581fa068c0724467825e1e843ed40e580620224072866a88130a9419e80fc833b010c0ce43f5846a119c45243dd8a6216ec74c429f8ade15ac14f846e879b0cf40448389843603f21c2c09106750d3e29582ad8a1e043a132c4690c1a181c17484e10af108a611a802108f212343e383f48423183464140638602018a107c1830686034a0c5c409031507fe2fc85f701fa0dbc156822905ba248a0c5c3851d21053623482eb05d206340c5879e82531e6472580fb8a42158c37740b18bf217dc04482b904fa19bc351409d83620f7202bc09d0d7e1a5c2e580210b0a11dc2c7875f0faa140436d805708d1029e1198021014b00042a48dd90f1e16740f8409d8772024434b85cb004217e42fb866701f602743498391006e20f43b281570b0a1b1424b8193000215243a3874d0162029404286eb06821b6a04ec66701f6160c3e386970b9600842fc80a70eca00c440d858500461b140c981ab0002197c3a3809d092e0fe4290812b1c32158c22686da813b0244110846d0ac611cc0ba809d03621d62053c66701f602442c187bd0f8e1a5c2e580210bf617e40ff834f0832029c36283210dd604a424b82210ac61f6c095c337026d04a601080011bb204a438c8084814f1a5c2e580210b061ef43e385f901220d3c20c80fb025600042a487470e9a1e3c05383f90a4204a437580330b0a064c05880a5042e02cc1838dfa825315243a681ab0ec608bc0d98085015e083c0678129029a020a053c5cb0d2e008400087470356197c04885f9092e0884236856308e616140c980a683ff199c07d80910d2e172c01085fb0bf21b8406a86c50b0a06ac00081930cbe1d1c0ff8497044211b42b18473014f05d4053809c83ff172c34b802101f602442fd86e101aa1b142a4874d00021d1c2c281930bf202c405280850b01029614e80a50ea20a0207dc58d04221b8436d85b30eca160c3de87c70d2e172c01081ff0d26010c07d850707121b120ffc42104ca0f342398501120e07fc23742118b1a1a5c04885cb004217e400085491bb21e3c44141e78f121e44441412b81221a5c2e580210bf200042a48dd90f1e)) (q (ReplayFast.packedGroup 6 0x130e021861f0b22062c14643278c12186c0f18326863b15a4710429985320c746b041d39d4e074c1c0823e863b188c021822d060e06743b0845708a614840aa84e319fe04bc658415587820d1c04683b90516061c46484f702aa1e7214cc61b063a0a6426184ca899b15a44ef44c98ed21f0424b84730b09130e229826d086b0d1c04682c19d4e0b044794111868e0e4c75381110e8a061a18ec2990c36355c1e0807b0ab6358a14cc45304da186c021819d045a148418381f5063a0a6421a84e3193204bc674443583ea092e30d8043045a0674295824a8533114c21a84e30532126630d83c1193e01ec2ad8cb28533186c021822d060e0674290845304da0f0409784c30be2125c14c898508d214043b487cb1b7633c46d5849889870674290861b008608b4183812f08a609b41e084190ad233c46e4849980f6340221ac61b008608b40ce852b08a6092e136824b033a14ac26d8434849717c412584cc82cb15b40b2846883fb16640fe84688497139c187830b04951036264856d081910d621a84988497181c321824b05f627ea0b2c5a102c9126608784938ada17fa193c7750ef6144c295832709990c7602187810ef614ac14c8493024d01ae30f83bd063a130c24c8089057200f44fa80c704fa13c403589ea8b57060417344af895e1df221bc4370821169e010801d19a50f9e30d852b07cd169635b829a8b3f060407e889905cd16762c787d508ee227c403875e87330eec6fe40e3804200646354099907a066c21e809901c60e620c7c9a3031d166e21080130b1e1c3c3de85210fde11622c6c01d073d03ee08580fb015116163d280030ef5160e25086b30e5e1484183898e84bb097404045439986007c69444058036150a161c0310281034600780d1084e08ec02e4141858600e425e8405028115ce21d8146813b128415180bf0c7a0c1c04e4559991e006c61d45519a62006c62e4543883e150c34d435388420d4a1bac4a106e9150e06b86b08a7f1ae42674539853a031a296c2331c221e4410a830705ce0bb4428452988420d4c0f3451d8c6a367228dc0370a52057c0a24241804e090228ac5db02891426010873a8a0f00c4448450384661ddc41344fb81120ae449544eb803238821e6c17d1a310e7e11a83cc82fb345c02584eb09c6342c1cf8d0d0c46188468a8d21093612ac688841f02fa313a275c39f095634442718d0b046a00841e6c3cd060e1f7a271c39f1a3913662908798873f0e7c68c44d3811236e21cfc04b073e186468b84d31a423444627848d893612321dbc0c3021639241db84e080c3022412b806105d10ede061810b01521c0c1db439f8bee144c1f08e4b0f3210fc319839f0399134e30d8d14891b146c280848c89a317c41f885c10bd61332243c8cf0af10af618c8135095e24540ed82bc85b7184c109404b89a2121c0258d190a260b6a268c4871a32132e1648438855700ec1558782856b1aac15a44bb8936116e359844f8f4238821a7c7a108b50b6e22b8482856b11d424f87250ff6200c33086ed0d2101a615e82b101120c6416d806900150996180851704c907d602181f500a2136c0ce834f056905fe210817f0b590f9e087843503810ed601e877a80bf278c527404b9a1a342c02f84868057012c015405f9a32184c1dd8d170a2608f41f084ab1c961e643bc84190862158c29084c7181e313c68a823300be37143c28d2109a21eac68f402b805614543e8846f098e149c296857d0bca0ed42cd83e70e56113a025c04b0a2a1f441da846f0a5615f21f0c51307c21e641f285b911e90b26218860903c6144c164877b0a060f9225ac3bb0c1e2322255c5130f32392c1bb83b680e3009c01b8070891b11a423785630a42371221cc4390f31121e6888d0b1a32345c232855f1a3d120e23484c708dd11961e0888e882b0a246fc41c1807a070420a4073846a123403943cd85ce0bb46da435f8286204c0a441b985ea06e410242df83020ba2030c0610501095e0338343079908e601586130602392428e811d06be399427d421d85da0d5205bc02504ae066c10e8239016e0b7a22ec61505fe390c17484a301de138210cc24705fe086410282e904ce1f120c4c029031104b62ef812c88b31084134444b804e08f20efc1df0602008c3a544398a561494309851306ee0c9c08741c18382104a137c52f008209bc1c743fd8a260ff2131c6130a26392c3cc86d70b7216642be424385fe185472184a304c60c4c121836105d10d6620f8358885f1ce40e88220849703f4125831485df16e426941cd8b720bba0e0c525038105160e68144885b109c701870887f710dc08743cf89ce241a07cc42d094e03e41e783fa885730846168235182d101e254854281b70d8406d41278c26144c3cc812707c90fee2fc83e8871b10fc1f24075895612ea025c02b0a2a012c1f3843300560e3428a852b0a5e0f9c21683fb08021034087859b00e90f3e001800508da17f42094179811e15d448783db0c0205e2181c557079d048e2b5830281c3241c09180e087db194423683d9095205b2029c04100a616fc1c7438d8a1210bc1f283e70006141a0a5c38d1305015602a814a86630d9c1eb83a506621fda1b3c3f706ce1b3a1f5c0c7019200e40e7c8e1039d0f4e01e841086d71aac1b543ab81720e362fe81ac85e70acc11342c58a4a) (ReplayFast.packedGroup 6 0x3b42b5850f04120f6a10cc219074509a601e84ae843314ac292800707f60702104c5a30f39040e23b8dc7113d02f605e8082800f001c0818655070a1174305820883ff10442b78572800f07fc30d800704d2040c0ff82190c360ef408f8839004909a61378cf683ff0fbc00381ff0696040c22e844c83ff047c0ff810309ee040c106802483ff001c6ad81030c46010c0cec22d02a70c3c17a82728207040c0ce810302a6040c0f0c6130872144c3cc83770a4a14ac200810f0a620cc20cec0f9058a0a7c226415382a60c9a081c10319320674081802d077a078432a8c9f110a19540488cb110561f2462041e1820606740fa8c9a8207067408181098aea0e12081c19d03c207fc081810919d1040e09b8385066e040c68541ff8aa207860ce83bd03c2186c32a83c683c3067402781ff03c2008432a813703a60e1408483370686158c134826d0fb60ad2136c65503a600846908d1d054623a41b4878d0506376447b835505760bb41d6890c84d334343ed8cea8497205c49d8356843b15d4047833a83c306740f0810919e2195409b81d3070a0cdc0818d108213067432a81d3008204241b941ff833a07d60218623045a0c2c09b840902a1078600c8c6e833b001c69f8007033a07841db8d6d0042356c6c780011c2237643c883f483c306740fa81fe833b001c69f80071b26001c65281e10a5e067413680071ab635b42848d8e83c3078421a819d0a56010c311822d0e8a0784125862302aa06720f0c0071a7e05f400381e1194a35b40be8cf70042364c6ad850305461cec6158085078a363a0f0c00707de188c0ce8ca5069635b401083e882130014084826e828b188c001800d043a055a084c1e10ade000c297814508de247c084816d005e129c21b42478036314210ec63b02a1001e003800d047a001c0068047000e0a5c0758453043a091c04c8344848f13cc075421d800e0a5c075881909e505ce0d983e302e50746173890b05d1070e6978015183506a60d48021003e32da0d4cce3003a32e20c4cd230032317a008c3af183e004466640eb8c9203ac2718c44805b15640108536805300b411e40259c860bfc30a82e906f20c541d289291131001e00381a9041a00a402382ff004a0ba40c4838f03a2108a0c4ce4305fe0ba41bc8615041a0c541d28e8b113208141498928822b193c0e9402983120bf43fc85f906820b9c1bc8315074a3a0c01482fd03a604520a9c61f02a610e2088c5710221001e00381c3191614bc1c785630f32327c2378501128a31020e1c007043a06a4229811f09e6070c2558c9f04871674620421d88a608741938007093108760038c990c3e0edc21c8007077a1eac659855f193d054e30d82428097383c1b040078352012c003845302a614bc020826f071e11bc3cc85fd0ac614040e9898d04b6381c2088307083208741ef8235042a1e443c587d304d221c46bb421d9ae616746404153800e054c1238d5082a7001c2798453038605f415a84ab1c221e242b4815313be0cdc6cf8d77043a0ba20e1c20d05f1001e1de861f0f5610e430f826f000e33c42ad8d00809706a4229861b076e070c229820d04da0d1430d83bd111e012c6788d01070232ea025c61b076e114c106829900963a9c192830707bf1cbc6a842998b1e1f543de856905321da44ef8521092e103c6bb432588a609b419243b7877a186c32983c6868b0edc72483cb02320d144884381914206da1b7c20d064b0e4c1a38ea705da23cc1c08df111a50ad6681873b19fd001e229851b02fa001c18382eb066e054a003c61f0a3605f409784670a420cdc1d182e905d6001c19242998ad21f6c713812e848f0a8c1b742438592078c2a2851083870c9c21c41b988ea1dfa08bc5e30bb6149408b41a987fa0f7c3118043033a08b4292830f061620940d482ff084a070c1748961048606e406d41a987be188c13783fd0872091c0218463053206a415a44638c460ef444741a987fa0f7c0218623048e11c414c843909e60674116876108a605540be81a9091e0fa46598c9f196a322462086ab08ea1d5a1b7c58f06c3127c3ea880508c621c215acc8b19e233a468182b51a0109ce0fd84f901f9091e1ef83fd03ff0ef431187ab008608b40ce8525104a0c2c187818b03fe0e9c17d86c305d20d8425186d30bf2143c12341ff808624a407e81ff0d9e0dbc28782728a231444206458591b203f2298c48907c913ce28b80a90a4a13ca28dc65303a513ce13283cb06021f8a207c46f0eda103a029c52f08de0e3c410802b0092014a1efc3df07fa114c25584f31aad13de17f80ee87bf0f7c273c5fd03a50f7e27983fd0872355a17cc3470726023416088f3029a0be44d083de85830d1c16043fd89ce086427384f307fa355a279c59d18cd13c623b87c0816f0ef401b8025016e002a273c62705310fa6021819d045a1484416424784e61a7a121c247048505962ec81648143006c05043e18bb6146a1dbc265076d0ec630983e081c303841f443678bee0d9a029c52f00a50dde289837686670b3c1d84237866608da0fec5d903f911fe327806081eb11fc07a4409855e102218fc4f3063d032e31180ca838b155c0e242718b7209c2271c0210ba9136e30a8d0a89970f040054297852e14c21c2c6550709030e13280c281f311fc07c43e78a4a0f9a035c65300d5)))) (q (q (ReplayFast.packedGroup 6 0x141c03e41c19a8e04dc19b83850ac615d408680b680fb01f460e41bb9a1632643ed8ce8824323544788408822f0ac40e98ea70726234c2fe830f02420c6203cc0790376045c6a341bb9a7e057c6a341ad8a82084c18982eb1d4e072c0f688f111f6149c225816680f301e4095c4bb1a8d01e669f8d4700f2342c6a38d3f070a158c095419d8caa06b20afc6550102057c0ce41178936114c2278116833b0fbc309819c835b15d40ee89e111ce133a0cec5131c961e64091858b0ade14ec2a9836682bf184c2898e4b0f32048c07a856f0a4e043a025c2a3009637920aac3ad061a16aa0a5c4e5010504ee4778220825705a411c812b016d049e046830482371954048839b074e0aec47140558caa0244110857f11de176c2df8054822f1734359849b192104361e580a902760462081c3030a16057c29380d18dc61582065c469123a113203ec42100f902fe174810d030d02f600280030886073c06640bb8c2617ac22086e30a6502de665814b1a150206242845f0246020204ec60d0a160bdc37386d4811f080c1c44077837e0fb200ac48505ca0d242bd85e30bca111c03b400b9a6e002c69f80151a99020609383f2802b00546a38d31083e34c42a8807c802b005409b83371a8e342c1c285630472055200ac651043a351a005cd3f0016042400a40798aea11a4226854f011e143408d8080802b12b469c400b9a4e002c69c8d331a760054695841f0d4e01f200acd3d1a76112c60a801518a9002e0058d3680bb003411e400b9a4e002c6a08d451a0e0174696841f00f2324c25082a3132a040c21687c719ca305c450809d198901e60458d4118ae1954202405d9a0e35146a0805d0122324c25082a3085a305c01383bf048237ac6a180bd19c901766a28d4100ba01b460b405d98ae005600780b68017349c1df80150176017403c8c971a96316c22f800b004e034460d40799a9a02ec22580bb002a117c1df80ca80bb02ec00a83bf011601b4005800d00f2352c60d842704761ac402e881d092e033c29c4079877e0054045800b001a02ec09c80bf1a12316466381930e521dcc09b8079070902fe1df80150116002c05d806d017d02ee00a81171a9a02ec04883bf0016008c0ce8d0a817702ec60e41179aa2045c6a641798c9a022c03a81bf08d9045e04581790c9a195c1df80150016003408b81ad033634120d6c3bf0116141c19d8563026e06b419b82111c3210146604179877e022c0bc8507033a136c0d6c6250b15067609b8385066e158c0aa419b883e01f20bcc25f0672092c0bc8427050905e66a786ab183a34c411d836b13561a3c2fa41559996052e70c8c5c822f0efc00a808b0197002c05fc00d016e307200ac1e3002902f60d98374802b005405e80bf183234246a58c950066128415180cb19cd02fe6a880bd183a00cc05f8d0519c6323c25082a3019502fe05e8c1d0066326405f869d193102fe00f841f09420a8c05f863d060e0f2c4ce4103894220ca065c137070a0cdc2b18e08817b353405dcd5119321284151842c802b35340188015183634bc0e180ba802b00c460e80b7002a34c205bc23b084e163c358881d0fea02da05dc42700f902de346838a810301d41ed407d80021c3c6dd837080f7127c3b44053800e3462024c027086600dc0038897082617041f885eb0aaa178c03e4025846e0202003c007007a0094297846f009212dc0a580b7038a1042024c0250a5e11bc003803d077a012403d8049004a09bc30d852f08de1134003803d00a50126012852f0092040a05bc0250a5e001c01e84b7075607fc0a5405380a609c4410407b838e021c36f842280d300841234025804a045c0f08025800e00f41de80690c360e8c03d80b70196009205bc0b70176001c01e8089005e132a05bc0bb000e00f404484cb001a0ef4034861b00f605e405b80bd058205f40aa8d6d1a7e336463b86651b2105560348179016e001c05e8089058205f40cd8497077a186c03d803d099600340aa859d0ab6320a0aacd3118de03c62b484ea817701a430d8007007a0e8c1f385e503fa030a034c007007a13cc0348089099600bc0ce81ac80d302ec2798007077a12fc075808900d6040c034852b01e205540dd81c118ee34fc6c786f7051201343278d908383001c044855b1c2216743c4879119023174641864f0b6906ee0758d3118de35b46b98d77046a0134150864f1ae905560be80eb1aae356c6938ccf18ce11dc2b487c1128a1f2c280874708d236bc6f9857d1ac60a0c38184dd111d032e2958007077a275c01e86230562032c0aa82bd11fe14d20cec007007a188c0ce41ad85fe03bc0124155807a188c17a822d0a0a06ec18785848207001c01e80890996113423783a30b2a17f40e9825b0afa104413588c304e103c61a381d311e617f4470815480d3001c01e83bd0c46032c18c806901e20c3c12481db010e15b419f81a5031903660dd82de817b10f40cd83970c36001c01e822d04a2137c40c80d90179031600d8102817702ec0624117800e00f408b861b04d210341644179800e00f408b861b096e06b43da852b075103b600d859c8177124c00380bb0aea05e407881c11ca211a2062c0c501d903c6003803d043103162fe8007007a022c25b80b908da15bc06284ef02da1494208843b01e103b6003808b096e0e440d685f90a56) (q (ReplayFast.packedGroup 6 0x54084802b002a010c290846f089a14042b180e3004204dc19b87db1a42128413a841f0842347406a8c0e81c700540218521089a158c0158015026e024419b80f70fb6038a07bc3c1001a006400986291801010e00a802b0086008408f8007070a04dc32a85630ade0cdc3ed8d210942071c68e841f080609d4078c4730a02241c2378547099d010e00a83c1070a04dc0488563066e010c07887db001a0064009862918de020461c40f19a22020468f4043802a04dc19b83850ac600ac07187db008600341b981e318dd038e0af8d10813f3a9c04f86ee81af0a9410540d589be088c27f40c189ce12d2021c0190cd22334097402b802a010c3108457000e00ac67a40bf800e33d2015c02b002a010c05f80070042167463a402b802a010c05f800708a6359c4408035005605f466b856901ee31d205fc0af000e35e2057c62102ee02bc179405980420c4c478822d01b1010e02c80210086114c00a8007017e05f42668d82817f008400381d30c9e156c6c0409f8ac611343b0828a80b3005402c809f000e06b467a40ab931a0aa4225831303da23c447d85270056059a02cc04300b2005204fc0071acd016600380591d4e074c1c9830705da359c09381ff184e070c05f8cd680b3114c003817d1b06001c266801918e9010e00a8007008635e400a8007007e33d2021c015000e35e402180148093001c63a4043800e0f041c281370122158c19b8043070a15d40038d1480871f6c0068019002618a45fc4015995a012400a80210086362409a83cd004204541a38d9b03720d646cc8c331d4e0e4c4e782fb09be0c3c1a640439af601240218d890986075424b83cd01e231f2021c05919f6027c021845080b300540248d89013e008408f80431b3a127c26683cd040e366c23a877f083213440c84049995a005402480590ca21884010809111fa0acc05584d704560a0c0578227045e060c0f7824f0f1237dc1a985d3185902be159809109ae23f43288621061603f4243820880b3194402786210042024447e82b303ea00d405584d702b208ac6798d1305060cdc61281b30fb61ddc3d985630f1238e44e683d91b9a125c23980af00b21e5a024ccad009233ec01fc655095a00fa024c015009212b46ce84a10042346404888fd0caa163c04287c701ae0a7410f8c3311c608aa024cd7b0182012468c409f8c4635ea02ac0d5197500fe01f8313026e11f408b8055065a089203fc65503a6346202ac155062600fc04888fd022e060c11240498086051201ac2b30ca608fa00acd6f002a00740318cda802b012400a8027006a0eec751807f039e015203fccad01c600d41dd80271d4604e403f8035004e024448c80e11c2211cc3fd831b1b36198c63e4055879a04d4656401580920154656864f03a60fbc09c860f0c9e075c00a4055809201546568d89093a30cc04f8d9a82730f3409ac58f0faa07746c44117862600fc08b4055809212b4656865512ba0fbc0488d991a3204dc19b818b19f600fc09c8055092e31f46cd82890269062e3ed85630442125c4548c32822f1024197835e81c700d42c8886d0566194c1878249067a11e417440498316012400c8c7080930124071818a8093012408b818b831632b2024c62308ae01220c5c18b1af507d601f83130b21062e0fa80430c420acc329886d0b2208bc187818b0d420b7419e827b05061eba0fac1f51af5005632a809111fa005426a834705bd07d60fa8d6e846f0a74105c28311a507d60fa82371b12366c6ce849f0c26082c619809f813e31f211bc6230969081e32780430c460d1c046881f047e09fc26a82af040e03f418582e2845b102417542238616102210cc7bd0431087e30e8d9d132a366210cc41f06e21c3a093c3bb024d084630982088373127421081b8841f181433f82d50a7d035e21087c70f7a16b406b865884130efc3108e6683ff17e410941e19b0e077624e876883b7163c3e3862f0b9a364a04fc7051016027a0ebc3bf1ca9073e04882408397008400e8cd080f301e466441c78c3a07020e2c47b0512028435e892e836f006434281b6838700740098c0483830f041e341bb80f234d20d7c1c7030d0656230838d02d904d66bd8d99035e30ca08bc01900262fea06cc47d03ae2352069c0791a8900ee04482b10076045c06c81350bfa1874069827d11c60d0c33582d701fa0c2c4808223044904d606c811701120ac401d81350632164c187833301fa0cf4174836304f1036604482b10626235409a821f0bfa0cb41074009832a036400440158c1e00520cac61d078e065406cc30f01b1067630e82aa81b30c2c06c41798c2605e2073c5eb088a039c27a808282f314641f2407980f2351c0abc0071a6d0546309858a828b05141b940c182aa010c31181510caa23f44ec8157054a081c06082e3049a15320aac3470e65037606e8349037901be2ae806f02cd053e0468007033904ae44f86c11bdd00f6044803d0caa12dc05c89830afe23bc1e9827107aa21da07fc0791aa102fe0a787530fe203fa03cc0790aa2351c02e8079825601e202dcdd300b502de04483c11b720d1c1c981c702f6061c05f856d06c901e669f80791a8e0e142ba8563026e0cdc0e081ba80f301e469f409d873a055203ec3850ade15ac0bc809d08fd01e66a38137066e0e142b18575011201e41e08d31016e) (ReplayFast.packedGroup 6 0x1742a982ef09c20cac09483d6801300a4289846908de078c0038015033a0aa400484c70422020402181650bfa02ea0b2c6130a260654021415d83321a920aac6070201054e07f8d24829f32b404fc09f194a054c22583c102aa181c08080071942327c65a848d1881027e1c28563026e0cdc1e081550c0e04040a9809f029e32246468e191881054e0a9815d1935058604083b082bf144c3cc8e4b087e1b3c02e81cc82bb001c06d802d1942300c119859b193e004c0acc79902be14840ac82ed072a07c418387851d4e36943d483b082b30e4c1314155800e05540ac8ca082ab055464d8153802a054c7214155800e328464f80db02aa00b20acc15f02af184c3cc845f0a260b6c3ce84ab06da3a9c1a3858882ab08a4658414986f60b3c15d41478122056410d81c8828b155c28f410583f613e417a83a0815f125c36c825a80670e740198104811f023c0574105861a05740a4891b028502f61e08522815f09fc14082950405020e048833b0ade04dc19e8177017a17ac25483ed028e13bc2768083020a058c0b080ae820b0cf40ae80af928202ba05ec09101470cec051816d015b05dc181891f010500f6256803c80ef022410084b7017212b42bf857b07a616fc18f82ca807f00c40448105027a0ae405684bd007e02f4063835100ce01dc186838280cf019c12b829503460562033c8f700ce1ce209ccd5905123182012c023075a058401240c5828a031403180db0c3236646a3858d19b503166b786191b320514093861f1af604e46c485fd0c3e074c68c8d7b083e031463e408f867a0d0c047413d857204f40ec41458c42357209ec141097a02b409e80310e2904e6010841f0bfa02442e840d591ee1a9416c80d4825f0f644bf846c81f315941ec40dd81f2037208ec47b05120422085c2c70b4a1a8a061c3cb018604640548023056d030e72483010186145c0858261023904b65fe852317fd048e0918c0a81e30efc078412989120e32093c0db1a8d04861e085170602099408c810d0a0e0482091c523180d048616686d481e3181c0784117893a1f1c3ea834f0c5d04561df80f0820b0b0c0824109802e200201fc56f007d032e1df80ca81df254c19440db85fe03bc08480db052608144fc82e904aa072206dc0ef02120bfc30a8e4305d20d0c19e80fd11321b9406d894681df0bfc07782e9067a0bfc1748e430c2a128c06d82770bc61092088c5d90b7e0afc1a3808d0319035e06b853c82130a3c1298204820f001c66b40c58ad20312080c6530fd103de29e870f0cb6148407ac19308de1134280856302021c0470c40f18ca21fa206cc4770b1e1c3c3ea87bd0a42227c1e4856308d5035e32d8de081ab241c47584ed0d49032e5018140815f080c352403d800e00f2055c03b085501a60348188813f001c0ef4093848a005202ec5e503f900ee01d8014805b00b464c40598c26024a016c02d1a8d002e22a800a805b00b40ab404381020f0430985131c96180c07a812306ce0bbc3cc403f89720882016c015005a03fc3298129000e1ad4005402d82ae005407f8007005a002c01ac6190ca60702016c0ff08a603ec28d817d03ba03ac6e9402b81fe06ea00ac0151a8e00ac00a81568057005407f802b005a02bc021402d806a03fa015cd47002b005402c803f005600b464f8243194900b6015802c80b30054015803f00ba00b432a81c7193e066c658403f807e00ac00a81ad191500fe02c80150102047c060803e80b3047c00a809f08a6016404f811f08a600fc00a409f80563294015801502be01760038ca080b3001c2498e4b0f3215c429d85eb060612440bc40558bba125201fc00700a900ae0158035002a00ac01f80438c42115c00382b30ca60164263804308dd0166003844d06fa032a021c25b104216f4146403f815e00ae01f8155008600ac00a803f02120164290844d0ae211bc2ca83471d4e0e4c046810680b3027c67b40559c96131c3cc403f802a2634021802b007e0f3402a8d0303da148405580d7004207b429082a900b21e146fb8da5043218bc6c64055802a00ac021898d007e0154010805d03da148439e87bf1bb2016202ec5cd0a4211342b186fd19ed015600a802b0086263402a81ad062611f40f682eb032e148408b812106861cf412487bf052e376406c405599e2017426c85cc807f010c01f8043005600544c680550a4207b42378501094203c40108275083e108409b8cff01aa3032078c043005600544c680550a4207b40af8cf080ab0054015804301ee015401fc03f1a05015639e87bf0f8e36ec25083c1007e02440788c0d11420152078c3850ade0084003845901e205fa07bc043005603dc01f8cf081ef057c00a40e39b1e096461540d79ad615a43774043823e00ac00a804301c603dc1a38ea7072602340b2811107260bb4753830f0042027c1a38d9309420fe43df8dd905be035c0f940f7823e0d1c7538393011a059407b81118a4211bc2268571020f04443a28365030d03de04f8ea7060e0ee46c98d6d0942049c10983f9185604b466c40e3802a001c0218107005626341e681b30496038c290846f089a158c07b801918ee1274396896b066e1bc417486cb12d103de12581b30b1e1f6c3ea833705d21b2c0ee8d93094225ac378896881c706cc08f800703b6006463b849d0ad2258c26389648087))) (q (q (ReplayFast.packedGroup 6 0xd0c01e8045025e009c30682910cf2167a013c01f007a000c106801b077e223c02a80910caa00a4022812f08e618340308137008e003400e88f70cfa0a740a48051060e0b9c36385870832009c2b18221092e1e5c3588d66804f007c47b829d00a20c1c01e80290caa024400d8045004e01a409785db03ca0b9c0928137066e003400e8d19195a1f6c67d40698b9210ba028c01f007a000c006871f18f901162f2848101f100f609b801b077e223c30680470006083408d80910caa036c00484290c4a00f40178373008a02740a382670cfe06fc48f83030a4e142c068403d8122195405180290006083408d801b0caa12040288907041e00cc01e814680a317ac240890702ee058c274814a808f011c24083ce808f024432a8003041a04bc18486750d7623dc39c834305750106017804506e5007e0238739066e006c04880dd000e00a40068655077e036c028888f00d200bc1b980410816007a034c007195a001c00180290036011c47b820d0e720d0c15d82d30caa183433e8703001a0cdc1d680510cfe024406e8069006e0dcc036806f0bb615ec1108497053a007468c8085073e33fa037c007037e12cc00fc2210ac632b468c8003003a007a036c03706be0f8403780b5037d01a632a80510686001c00180db041a0b8418a804106e602f401786d507c2147a023c01b0122000c0038029041a046c32a8291007a051c1ce860d0b3e1c0c0b780f8807b006c1488003041a39b415d40298006083408d801b012219544ec8347047e0a441c3818e8037036c00d8029008e00b2014c4ad007a00a2023c6550036001c0288047001a00740488655000601346cb40478036011c003807e808f006c0348047007b01b401e40478036001c0238cac80d3006c006804702d200a432a80071952327461f80510326071465340478006003400e801b000e1954397873b060e0b9c1768db100a231e41448d948053001c014401b803635ec006801b01b600ac0238d81070a04dc2b1833718ea00240c98def0196359a023c01b095a345201ac6e90b0d009e267813a803f1f6c70c839f1895006e001865503a604dc0238385004e006c06d80ff0ad60cf4494809108520d0c006801d1a42344411480b91a3a007c60740278122000c06d80ff001a007400d8137066e011c1c285631c3231bc05c82290ad60cf44948429068619540e98c011902321400fc0270c0e17ac2cf80e904b2007c01a8162808f006c006865503a6036c07f8d1918fa35bc08e8d9a80770cf409b4027870a15ac06d849502da241c05d80ac803700340048d9b00361954004800301b603fc0488289004e30cc27e81e6804f184c32a800903a601b401380e108e6042468c401b801231f2006ccdb000b33840038cd7000a3364006848d1891006618e83cc800b001c66b800519c2036c03c8385001a00642b585750042000c3038c05197e04dc1a1833d00360eb404e859f197609dc31a807d1911006e09b833d068615d42b7856b0042000c07e801b1976040c0b680e9003e00d604f898d0b05007e04882a700ea0faa00dccbf0006047c31a80e5191100160028cde8033001c66b800919aa036c2cd8078800b001400c80db001203aa00cc00501b601e400c8c468023041c66d400599b6000c06d8079046a001410a8e0f000e335c10c800d80123352002ccdb000e335c00180db00f208d446681f11bee08640ac8cd4800700440238003000a003400881fb05ea13e407e82af06860c8c0fb8278802300ec006cd5d001200340038d53020a356c0768c60801b01a4061800d006a006a006c1051ab600340768c62801b04146ad801f19360f041e1800d083e0364633400d801a280c008401f820a356c24e80fb01da116c00f8c4281f7041407d8d5a80d300246ab401b80d2006c0828d5b076612ea00dc06918ca04146ad80091aaa0f0423b801b0d5e326c4eb8c2308420362034c00702a601a40048d55020a356c0108c650b1e03d2034c1051ab6126c08280091ab601a422d403f807e0502082c105027e195410e8d0d020a04c409f40cb8ede0282041c655010600fe01f80ca822b178c28581290b16045423784a506cd02a6003833b082e02a209fc1051ab904e6307806082631954048833b0ac604dc19b81311c32319a098c1050186333a094c50b0daa154c2374105820a00ea030c4ad0122195406e848505ca03e42f285950e0604bc4e8806081eb11dc3ea87bd113e201c39b4017802e03d206ac65301a9023e329808e8183072c2a14087810e06ba049c09304b902f6363833507ae122c28a81d08173195429440298caa12dc01480b88177257c1a8405d818a38ea02ac0c50c49010e394877302ea1bfc0984029920e23bc2cb8054802b0d8c1ad82868013002400a82f705f6144c23786130f3a0ddc13b808108fe055a004c513002a0bec23786130012178c18185530d9e09dc06081608013005417b851308d2158c11e800d08de16e4014844b03c60b6c003853b02ce059400482eb02860cdc0d881850e2e05f2004c0150a2611bc00484690b72001c29d82db0896059417d89a105da08f400685210052117c30982e1027e061c1d8857d08320f540af863900ba010c440800700561c3c70887891b6a07cc61382330271010e1768007017a1a046f8802a802b144c234846f0c261b5c36a82e905ce) (ReplayFast.packedGroup 6 0x2640ad8093074e0252017c0010032023441e8cda802b00ac079801700a6146c2738347011a00dc001820d072600540c781111d4e1d8402f402b80020ef4044806b0a0e003400b8053068e139c0bd89a5010e0f740d28576802f005c00088a10faa13c463e4029800e0fbc00580db00520f340a78001026900a60008cad00023a9c183851b0043000c6c4800100963672003c00901b6001c01680210006036c0048007005a00ac00c80910caa20d400084ad005600640038003005200bc0788cad0a3a3462017c0011b3100a60008d990002036c003802d01220efc0788cfb064200a2015c091107a006e027801a804f009c0538002804f0004093401f8002018c00d80c502a100660008d7a8017000c0058001011200646b78399001100660008d7b0002005c06d8d470002036c0108c7d08ee01cc6cc801f1b3a20343e58dd900320ba44e782ed08fe10546cd40198002367424d80db068e006200fc001018a13ec32981d905720d74085803b098a250200bc0011b11002e0038009800230ca002c0010009001e000808b077e141c002c13d003500061e0800301b6002c00b801f000e027c0448009018600143298155000206a40268cee8003001c04f800503b20d0c15c80890ca6238c1e0815509f6146c000845301b600e404e893708fe03f41ff892905b20684063857904d612c412d86cf0a4e0ab2002c0010186002400f800b000a007401e4007805600040038027001500ae00f80090055007e001800700160004010801f07263a9c1768307005e027c08b8df71c1e00fa017c02f0006002c010801f07260bb47538307072a08bc273846505f60bdc02180f3002e000406d80b7034624f4469837f05060ffc35688c0805f00c4017809e8063007c27384651d4e0c1c28d8003000e002c2cd80210002156c08b8815186d00be00f80070016166c00b80b71819007e00180070016166c02180f3045200841e180170002036c1e088a10976156c08b809f0062007c01784d28063001c00580010086114c4508117013e0084057803100820ae401a815d0a69010e0018007001608a41e080c3001a055466f4027812e045a00fc1231811001e0138009000e35fc00580070002000c00f82ed05ce0c1c6b3823518ea03d47078214803f001c005800301b600042298043079a007c6bf823503e21e243e98d6709e231d2021c0030016000400383c107263a9c27383b905da0c1c4648009003e11246398d7d036e3592013c0430012000c005800108a6036c00383c1004e0f34022801f0186055404e80050ad2360c397809f08fe36043838c74808b005c05f4027802e001c67a800300160e4c17683d1000e030c0138c268087000406d8453060e3a9c1e682eb066e001c00480c3002215a46b3812b18e900fe0f98237042d00f60038d67097635da01dc6190a96169435040178076000c08f800b0002114c06d8007007a030c00685490e5206ac052878f0c8e196c02183cd09061404285803f002e37840c985210a760bb40f4809b04d6170417382e9019e0c1c19b821702e60a74064809e8087002c01d8003023e0dba01fc03b007a00fc0048001000e31a425d8c6c807b00fc004803b00160f0401e81551ae500fe01d8003023e002c0008453078200fc11480410d0e194c28d858f0ab6166c70880af022e03d43c4809f01120ae40ec84fb11c60d0c2c08283019a03240f9803105ae0bb407e82e70656015c09680de80830004076803f007612ec642403f800203b4024403d873e000a01dc00900160074010802b8186335200fc0db000e030c060400b81b6001c01580db000e34dc00480db005a022415c851b03b20484075800b006a1a9400f8170806b07641a1865301120ae447184fb01b60b6414d80fd0b5602c43398898803f1a942e189408017000422980ae80030004048865500120cec2b5856f026e00ec1a189410016006c00f809d011e03f410188f701aa0b6420385790229007e00180db003600fc106800701060102005c119021a247c0544001803e000c06d820d000e0f0400080ff0ca6002a000c0c300023362013c103068e02341c98ea7016e124c0a682fb062215c40c78181021e04cc12c4001818600242d3801f0006036c1e08d6d0452166c6c78c2b0c0e04046c98035013a040c00083cd068e02341c98ea7016e124c0a682fb062215c40c78181021e04cc071400198ee000c00f81930002010c3a381b10142160c01340358006007c0048d6d0452363c1e086070202364c2cd8c2b179e2f3406185a701b633dc01a839d075a0e9418b8e8b139e0bdc372859f0b560cdc1a381290daa24a43818307079a1404397809f01ce31dc08780f70326035c70c85a9083a106c052804305e2159c2eb8231036a07e201ac003041a074417680350079009e0138d90807b036c00383cd0906140406b8c76806b000c06d820d0869009e23f809e803f001c6bc80c30caa074c0038d15000e335c0038655012204dc19b833b0ac6386463a401b81b6195400d802d004e00aa00dc01b003e01f4014c03d0036007c03383a5075a0e740018029012219541df820d0c1a074c44782f70b56167c022862506561c0c1fb80f90a3e05141688034808b0e941d680ef1d1100f600d8081027100a632a8027800e01dc43b401f8006083408d801b01221954014801f026e)) (q (ReplayFast.packedGroup 4 0xc06d80d307263a9c176830707a20022005c00500b2184c000800b01120e640018063001a036c069801d02d20194106800f04be00440098c31185a2fec055856903260a8446e8c2f0c9e069a009c52d00050046000839f1b09003e0008063001a10c430d83b504d213040de83e508e6362400080db01a600740b5400b8002000c06d806301a6003400e814f0002036c069858f0faa002c6c384c9073e365a005c0010b1e1f5439d850300f636140cf8c28800b000c06d8019000a00b400883bb00c6007c3098015001a007400583cd012e1f5400780011946016c655400f800238443c887291c72003c25082a30c6a37942e680b3060e14840d885031866263c67d400f80020782005c3bb0c26005400f814f00023a9c1838020800b002c0088063077600643098015001e009400c800301b603fc1198013002e001401183cc804b0eec309800f00c6001463b40238002036c07f801300b631ea00bc0170005003e00180db002a03fc119800f0149005e1a383931d4e273c17682fb060e068c10a88d30f1a0a0c6ec81ea802b000402e40118002001e6b7800101b6009c0898007001200a400c8011002a000c06d820d002e10d402940158002336c01b8003041a20f4044808d004a0c040e84011803200dc06d802b002a00bc01980110046) (ReplayFast.packedGroup 0 0x2001c00280630036036c00583cd00b2000427383b900e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26803 : (runProg 6 (evenMask 217) (s26803,get4 s26803 0) p26803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h61 h70 h73 h85 h89 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u61 (R u57 (R u49 Z2898 49) 57) 61)
  have u59 := (R u61 (R u57 (R u49 Z2904 49) 57) 61)
  have u41 := (R u61 (R u57 (R u49 Z2910 49) 57) 61)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s26803 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3823,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z926,Z5603,Z926,Z926⟩,⟨Z1799,(R (R (R Z6729 u59 59) u70 70) u123 123),Z1799,Z1799⟩,(R u113 Z2516 113)⟩,⟨⟨Z191,Z4839,Z191,Z191⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5833,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z1953,(R (R (R Z7025 u59 59) u70 70) u123 123),Z1953,Z1953⟩,Z2784⟩,⟨⟨(R Z484 u9 9),Z5146,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u122 (R u89 Z1343 89) 122),Z6108,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2136,(R (R Z7390 u59 59) u123 123),Z2136,Z2136⟩,(R Z3184 u58 58)⟩,⟨⟨Z654,Z5312,Z654,Z654⟩,⟨(R u96 Z1603 96),Z6378,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2347 u125 125),(R (R Z7789 u59 59) u123 123),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z972,Z5702,Z972,Z972⟩,⟨Z1822,(R Z6811 u41 41),Z1822,Z1822⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z272 u5 5),Z4911,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1165,Z5895,Z1165,Z1165⟩,⟨Z1996,(R (R Z7143 u59 59) u123 123),Z1996,Z1996⟩,Z2835⟩,⟨⟨Z518,Z5196,Z518,Z518⟩,⟨(R u32 Z1431 32),(R (R Z6164 u59 59) u123 123),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2189,(R (R Z7484 u59 59) u123 123),Z2189,Z2189⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z695,Z5372,Z695,Z695⟩,⟨(R u96 Z1646 96),Z6534,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2387 112),Z3566⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4734,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1015,Z5744,Z1015,Z1015⟩,⟨Z1858,(R (R (R Z6899 u59 59) u70 70) u123 123),Z1858,Z1858⟩,Z2676⟩,⟨⟨Z346,Z5020,Z346,Z346⟩,⟨(R u32 Z1212 32),(R Z6002 u41 41),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2021,Z7205,Z2021,Z2021⟩,Z2891⟩,⟨⟨Z558,Z5254,Z558,Z558⟩,⟨(R u85 Z1500 85),(R (R Z6226 u59 59) u123 123),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2249 48),(R Z7546 u41 41),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3341⟩,⟨⟨Z745,Z5414,Z745,Z745⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6596 u59 59) u123 123),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2432 112),Z3644⟩⟩,⟨⟨⟨Z175,Z4773,Z175,Z175⟩,⟨Z1039,Z5788,Z1039,Z1039⟩,⟨Z1905,(R Z6962 u70 70),Z1905,Z1905⟩,(R (R Z2755 u50 50) u53 53)⟩,⟨⟨Z378,Z5091,Z378,Z378⟩,⟨(R u89 Z1281 89),(R Z6048 u70 70),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2050 48),(R (R Z7288 u59 59) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3078 u58 58)⟩,⟨⟨Z605,Z5284,Z605,Z605⟩,⟨(R u96 Z1549 96),Z6318,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2292,(R (R Z7621 u59 59) u123 123),Z2292,Z2292⟩,Z3424⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5543,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1757,Z6656,Z1757,Z1757⟩,(R u112 Z2476 112),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z933 u81 81),Z5668,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1809,Z6774,Z1809,Z1809⟩,(R u113 Z2551 113)⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z4860,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1114,Z5852,Z1114,Z1114⟩,⟨Z1962,(R (R Z7051 u59 59) u123 123),Z1962,Z1962⟩,Z2795⟩,⟨⟨Z500,Z5160,Z500,Z500⟩,⟨(R (R Z1383 u25 25) u59 59),Z6116,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨Z2164,Z7405,Z2164,Z2164⟩,(R u61 Z3226 61)⟩,⟨⟨(R Z666 u73 73),Z5337,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1607 96),(R (R Z6394 u59 59) u123 123),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),(R (R (R Z7801 u41 41) u59 59) u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z985 u81 81),Z5712,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1834,(R Z6856 u41 41),Z1834,Z1834⟩,Z2645⟩,⟨⟨Z310,Z4926,Z310,Z310⟩,⟨(R u85 Z1178 85),Z5958,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2006,(R Z7153 u41 41),Z2006,Z2006⟩,Z2839⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5203,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z6180,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2224,Z7522,Z2224,Z2224⟩,Z3321⟩,⟨⟨(R Z719 u70 70),Z5380,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1650 96),Z6548,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2401,Z3615⟩⟩,⟨⟨⟨Z152,Z4746,Z152,Z152⟩,⟨Z1021,Z5749,Z1021,Z1021⟩,⟨Z1866,(R (R (R Z6915 u59 59) u70 70) u123 123),Z1866,Z1866⟩,Z2680⟩,⟨⟨Z350,Z5053,Z350,Z350⟩,⟨(R u32 Z1219 32),Z6012,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,Z7211,Z2025,Z2025⟩,(R u122 Z2988 122)⟩,⟨⟨(R Z562 u73 73),Z5261,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1521 32),Z6272,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z7552,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3375⟩,⟨⟨Z768,Z5459,Z768,Z768⟩,⟨(R Z1734 u33 33),Z6612,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u112 Z2436 112),Z3656⟩⟩,⟨⟨⟨Z179,Z4789,Z179,Z179⟩,⟨(R u85 Z1071 85),Z5805,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1918,(R Z6992 u70 70),Z1918,Z1918⟩,Z2769⟩,⟨⟨Z398,Z5101,Z398,Z398⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6066 u70 70),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2065 112),(R (R Z7318 u59 59) u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3098⟩,⟨⟨Z618,Z5290,Z618,Z618⟩,⟨(R u96 Z1559 96),Z6328,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u61 Z2315 61),(R Z7741 u41 41),(R u61 Z2315 61),(R u61 Z2315 61)⟩,Z3434⟩,⟨⟨Z894,Z5554,Z894,Z894⟩,⟨Z1761,(R (R Z6668 u59 59) u123 123),Z1761,Z1761⟩,(R u112 Z2480 112),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z957 u3 3) u17 17),Z5683,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1813,Z6796,Z1813,Z1813⟩,(R u113 Z2555 113)⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z4875,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1125 85),Z5862,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1974 u70 70),Z7087,(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R (R Z2808 u51 51) u53 53)⟩,⟨⟨Z504,Z5171,Z504,Z504⟩,⟨(R u89 Z1398 89),Z6138,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2169,(R (R Z7451 u59 59) u123 123),Z2169,Z2169⟩,Z3264⟩,⟨⟨Z671,Z5357,Z671,Z671⟩,⟨(R u32 Z1632 32),Z6414,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2363 48),(R (R Z7810 u59 59) u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4148,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,Z5720,Z990,Z990⟩,⟨Z1847,(R Z6865 u41 41),Z1847,Z1847⟩,(R (R Z2651 u50 50) u51 51)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4946,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u85 Z1186 85),Z5970,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2013,(R (R Z7161 u59 59) u123 123),Z2013,Z2013⟩,Z2865⟩,⟨⟨Z543,Z5223,Z543,Z543⟩,⟨(R u96 Z1452 96),Z6196,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2233,(R (R Z7529 u59 59) u123 123),Z2233,Z2233⟩,Z3326⟩,⟨⟨Z724,Z5391,Z724,Z724⟩,⟨(R u96 Z1654 96),(R (R Z6564 u59 59) u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u48 Z2406 48),Z3619⟩⟩,⟨⟨⟨Z156,Z4754,Z156,Z156⟩,⟨Z1025,Z5764,Z1025,Z1025⟩,⟨Z1870,(R Z6946 u70 70),Z1870,Z1870⟩,(R u113 Z2719 113)⟩,⟨⟨Z354,Z5059,Z354,Z354⟩,⟨(R u96 Z1235 96),(R Z6030 u70 70),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2029,Z7248,Z2029,Z2029⟩,(R u122 (R Z2994 u121 121) 122)⟩,⟨⟨Z579,Z5266,Z579,Z579⟩,⟨(R u32 Z1531 32),Z6294,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),(R (R Z7562 u59 59) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3388⟩,⟨⟨Z774,Z5479,Z774,Z774⟩,⟨Z1749,(R (R Z6624 u59 59) u123 123),Z1749,Z1749⟩,(R u48 Z2461 48),Z3666⟩⟩,⟨⟨⟨Z183,Z4798,Z183,Z183⟩,⟨(R u85 Z1082 85),Z5813,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1923,(R (R Z7002 u41 41) u70 70),Z1923,Z1923⟩,Z2774⟩,⟨⟨(R Z405 u70 70),Z5116,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1324,(R Z6080 u70 70),Z1324,Z1324⟩,⟨(R u112 Z2073 112),(R (R Z7360 u59 59) u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u61 Z3109 61)⟩,⟨⟨Z634,Z5299,Z634,Z634⟩,⟨(R u32 Z1577 32),Z6336,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2334,Z7754,Z2334,Z2334⟩,Z3443⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5563,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1770,(R (R Z6696 u59 59) u123 123),Z1770,Z1770⟩,(R u112 Z2484 112),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z967,Z5694,Z967,Z967⟩,⟨Z1818,Z6800,Z1818,Z1818⟩,(R u113 Z2602 113)⟩,⟨⟨Z267,Z4903,Z267,Z267⟩,⟨Z1139,Z5870,Z1139,Z1139⟩,⟨Z1984,(R (R Z7093 u59 59) u123 123),Z1984,Z1984⟩,Z2821⟩,⟨⟨(R Z508 u73 73),Z5186,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1420 32),Z6148,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u122 Z2176 122),(R (R (R Z7472 u41 41) u59 59) u123 123),(R u122 Z2176 122),(R u122 Z2176 122)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z679,Z5363,Z679,Z679⟩,⟨(R u32 Z1642 32),Z6428,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z7821 u41 41) u59 59) u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4620,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,Z5728,Z997,Z997⟩,⟨Z1852,(R (R Z6876 u59 59) u123 123),Z1852,Z1852⟩,Z2671⟩,⟨⟨Z332,Z4998,Z332,Z332⟩,⟨(R u85 Z1190 85),Z5990,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2017,Z7178,Z2017,Z2017⟩,Z2878⟩,⟨⟨Z547,Z5231,Z547,Z547⟩,⟨(R u61 Z1482 61),Z6210,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨(R Z2239 u123 123),(R Z7539 u41 41),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3333⟩,⟨⟨Z739,Z5407,Z739,Z739⟩,⟨(R u96 Z1658 96),Z6584,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2428 112),Z3635⟩⟩,⟨⟨⟨Z160,Z4760,Z160,Z160⟩,⟨Z1034,Z5780,Z1034,Z1034⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6953 u70 70),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2748⟩,⟨⟨Z360,Z5077,Z360,Z360⟩,⟨(R u96 Z1242 96),(R Z6040 u70 70),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),(R (R Z7270 u59 59) u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u122 Z2998 122)⟩,⟨⟨Z591,Z5272,Z591,Z591⟩,⟨(R u32 Z1535 32),Z6310,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),Z7600,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5508,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1753,(R Z6638 u41 41),Z1753,Z1753⟩,(R u112 Z2472 112),Z3675⟩⟩,⟨⟨⟨Z187,Z4816,Z187,Z187⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5828,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1934,(R (R Z7016 u41 41) u70 70),Z1934,Z1934⟩,Z2780⟩,⟨⟨Z475,Z5141,Z475,Z475⟩,⟨(R u89 Z1338 89),(R (R (R Z6096 u59 59) u70 70) u123 123),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2130 u121 121),(R Z7378 u41 41),(R Z2130 u121 121),(R Z2130 u121 121)⟩,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5305,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z6362,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2343,(R (R Z7774 u59 59) u123 123),Z2343,Z2343⟩,Z3452⟩,⟨⟨Z922,Z5583,Z922,Z922⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6722 u70 70),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u113 Z2507 113),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z930 u81 81),Z5624,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1800,(R (R Z6746 u59 59) u123 123),Z1800,Z1800⟩,(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨⟨Z192,Z4848,Z192,Z192⟩,⟨Z1095,Z5834,Z1095,Z1095⟩,⟨Z1955,(R (R (R Z7029 u59 59) u70 70) u123 123),Z1955,Z1955⟩,Z2785⟩,⟨⟨Z497,Z5147,Z497,Z497⟩,⟨(R u122 Z1351 122),Z6110,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2154,(R (R Z7393 u59 59) u123 123),Z2154,Z2154⟩,(R u122 Z3201 122)⟩,⟨⟨Z659,Z5330,Z659,Z659⟩,⟨(R u96 Z1604 96),Z6380,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),(R (R Z7792 u59 59) u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,Z5704,Z979,Z979⟩,⟨Z1825,Z6814,Z1825,Z1825⟩,(R u113 Z2617 113)⟩,⟨⟨Z300,Z4916,Z300,Z300⟩,⟨Z1167,Z5934,Z1167,Z1167⟩,⟨Z1997,(R Z7145 u41 41),Z1997,Z1997⟩,Z2836⟩,⟨⟨Z519,Z5197,Z519,Z519⟩,⟨(R u32 Z1432 32),Z6174,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2207,Z7491,Z2207,Z2207⟩,Z3317⟩,⟨⟨Z697,Z5374,Z697,Z697⟩,⟨(R u96 Z1647 96),Z6536,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2388 112),Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4735,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1016,Z5745,Z1016,Z1016⟩,⟨Z1860,(R Z6904 u70 70),Z1860,Z1860⟩,Z2677⟩,⟨⟨Z347,Z5028,Z347,Z347⟩,⟨(R u32 Z1215 32),(R Z6004 u41 41),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2022,Z7206,Z2022,Z2022⟩,Z2892⟩,⟨⟨(R Z559 u73 73),Z5257,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u89 (R u85 Z1503 85) 89),(R (R Z6228 u59 59) u123 123),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2253 48),(R Z7547 u41 41),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3351⟩,⟨⟨Z748,Z5416,Z748,Z748⟩,⟨Z1712,(R Z6602 u41 41),Z1712,Z1712⟩,(R u112 Z2433 112),Z3645⟩⟩,⟨⟨⟨Z176,Z4774,Z176,Z176⟩,⟨Z1040,Z5791,Z1040,Z1040⟩,⟨Z1906,(R Z6965 u70 70),Z1906,Z1906⟩,(R (R Z2757 u50 50) u53 53)⟩,⟨⟨Z379,Z5092,Z379,Z379⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6050 u70 70),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2058 112),Z7310,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u122 Z3092 122)⟩,⟨⟨Z614,Z5286,Z614,Z614⟩,⟨(R u96 Z1556 96),(R Z6322 u41 41),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,(R (R Z7625 u59 59) u123 123),Z2295,Z2295⟩,Z3427⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5547,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1758,Z6658,Z1758,Z1758⟩,(R u112 Z2477 112),Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3828,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z934 u81 81),Z5669,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1810,Z6775,Z1810,Z1810⟩,(R u113 Z2552 113)⟩,⟨⟨(R u65 Z233 65),Z4862,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1119 u21 21),Z5857,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1971,(R (R Z7066 u59 59) u123 123),Z1971,Z1971⟩,Z2796⟩,⟨⟨Z501,Z5161,Z501,Z501⟩,⟨(R u89 Z1388 89),Z6118,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u122 Z2165 122),(R (R Z7409 u59 59) u123 123),(R u122 Z2165 122),(R u122 Z2165 122)⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z667 u73 73),Z5339,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1608 96),(R (R Z6396 u59 59) u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),Z7803,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z986 u81 81),Z5713,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1844,(R (R Z6861 u59 59) u123 123),Z1844,Z1844⟩,Z2646⟩,⟨⟨Z320,Z4932,Z320,Z320⟩,⟨Z1180,Z5960,Z1180,Z1180⟩,⟨Z2007,(R Z7154 u41 41),Z2007,Z2007⟩,Z2841⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5204,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z6182,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2226,Z7523,Z2226,Z2226⟩,Z3323⟩,⟨⟨Z720,Z5381,Z720,Z720⟩,⟨(R u96 Z1651 96),Z6552,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u48 Z2402 48),Z3616⟩⟩,⟨⟨⟨Z153,Z4750,Z153,Z153⟩,⟨Z1022,Z5751,Z1022,Z1022⟩,⟨Z1867,(R Z6926 u70 70),Z1867,Z1867⟩,(R u113 Z2708 113)⟩,⟨⟨Z351,Z5055,Z351,Z351⟩,⟨(R u32 Z1221 32),Z6014,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2026,(R (R Z7213 u59 59) u123 123),Z2026,Z2026⟩,(R u122 Z2991 122)⟩,⟨⟨(R Z564 u73 73),Z5263,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1522 32),Z6276,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z7553,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3380⟩,⟨⟨Z771,Z5464,Z771,Z771⟩,⟨(R (R Z1735 u33 33) u50 50),Z6616,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u112 Z2437 112),Z3661⟩⟩,⟨⟨⟨Z180,Z4792,Z180,Z180⟩,⟨(R u85 Z1076 85),Z5807,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1919,(R (R Z6994 u41 41) u70 70),Z1919,Z1919⟩,Z2770⟩,⟨⟨(R Z401 u70 70),Z5104,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R Z6074 u41 41) u70 70),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),(R (R Z7330 u59 59) u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3103 u123 123)⟩,⟨⟨Z621,Z5291,Z621,Z621⟩,⟨(R u96 Z1560 96),Z6330,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2326,Z7744,Z2326,Z2326⟩,Z3437⟩,⟨⟨(R Z904 u17 17),Z5557,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1762,Z6676,Z1762,Z1762⟩,(R u112 Z2481 112),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5684,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1814,Z6797,Z1814,Z1814⟩,(R u122 (R u113 Z2556 113) 122)⟩,⟨⟨Z261,Z4878,Z261,Z261⟩,⟨(R u85 Z1128 85),Z5863,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z1975 u70 70),(R Z7088 u41 41),(R Z1975 u70 70),(R Z1975 u70 70)⟩,(R (R Z2810 u51 51) u53 53)⟩,⟨⟨Z505,Z5183,Z505,Z505⟩,⟨(R u89 Z1400 89),Z6140,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u122 Z2170 122),(R Z7454 u41 41),(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z676,Z5359,Z676,Z676⟩,⟨(R u32 Z1633 32),Z6418,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2364 48),(R (R Z7813 u59 59) u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4212,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,Z5723,Z992,Z992⟩,⟨Z1848,(R (R (R Z6867 u41 41) u59 59) u123 123),Z1848,Z1848⟩,Z2662⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4947,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u85 Z1187 85),Z5972,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2014,(R (R Z7165 u59 59) u123 123),Z2014,Z2014⟩,Z2866⟩,⟨⟨Z544,Z5225,Z544,Z544⟩,⟨(R u96 Z1456 96),Z6198,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2236 u123 123),Z7531,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3327⟩,⟨⟨Z735,Z5393,Z735,Z735⟩,⟨(R u96 Z1655 96),Z6572,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u48 Z2407 48),Z3620⟩⟩,⟨⟨⟨Z157,Z4755,Z157,Z157⟩,⟨Z1028,Z5765,Z1028,Z1028⟩,⟨Z1871,(R Z6949 u70 70),Z1871,Z1871⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨Z356,Z5062,Z356,Z356⟩,⟨(R u96 Z1236 96),(R Z6032 u70 70),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2032 48),Z7249,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u122 (R Z2995 u121 121) 122)⟩,⟨⟨Z580,Z5267,Z580,Z580⟩,⟨(R u32 Z1532 32),Z6296,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z7588,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3393⟩,⟨⟨Z775,Z5480,Z775,Z775⟩,⟨Z1750,(R Z6630 u41 41),Z1750,Z1750⟩,(R u48 Z2462 48),Z3668⟩⟩,⟨⟨⟨Z184,Z4803,Z184,Z184⟩,⟨(R u85 Z1083 85),Z5814,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1924,(R Z7003 u70 70),Z1924,Z1924⟩,Z2775⟩,⟨⟨Z459,Z5137,Z459,Z459⟩,⟨(R Z1333 u58 58),(R Z6084 u70 70),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2074 112),(R Z7363 u41 41),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5302,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),(R (R Z6342 u59 59) u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2336,(R (R Z7757 u59 59) u123 123),Z2336,Z2336⟩,Z3445⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5564,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6714 u70 70),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u112 Z2485 112),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z968,Z5695,Z968,Z968⟩,⟨Z1819,Z6802,Z1819,Z1819⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z268 u5 5),Z4904,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1147 u70 70),Z5871,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1989,(R (R Z7105 u59 59) u123 123),Z1989,Z1989⟩,Z2822⟩,⟨⟨(R Z509 u73 73),Z5189,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1425 32),Z6152,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2179 122),Z7474,(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z680,Z5368,Z680,Z680⟩,⟨(R u96 Z1643 96),Z6432,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z7825 u41 41) u59 59) u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4720,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,Z5733,Z999,Z999⟩,⟨Z1853,(R Z6887 u70 70),Z1853,Z1853⟩,Z2672⟩,⟨⟨Z333,Z4999,Z333,Z333⟩,⟨Z1199,Z5992,Z1199,Z1199⟩,⟨Z2018,(R (R Z7186 u59 59) u123 123),Z2018,Z2018⟩,Z2879⟩,⟨⟨Z548,Z5236,Z548,Z548⟩,⟨(R (R Z1487 u21 21) u25 25),Z6212,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R Z2240 u123 123),Z7540,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3335⟩,⟨⟨Z740,Z5408,Z740,Z740⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6586,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2429 112),Z3639⟩⟩,⟨⟨⟨Z161,Z4763,Z161,Z161⟩,⟨Z1036,Z5784,Z1036,Z1036⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6955 u70 70),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2749⟩,⟨⟨Z366,Z5078,Z366,Z366⟩,⟨(R u96 Z1244 96),(R Z6042 u70 70),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),(R (R (R Z7276 u41 41) u59 59) u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z593,Z5274,Z593,Z593⟩,⟨(R u96 Z1546 96),Z6312,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),(R (R Z7610 u59 59) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3399⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5522,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1754,(R Z6640 u41 41),Z1754,Z1754⟩,(R u112 Z2473 112),Z3677⟩⟩,⟨⟨⟨Z188,Z4818,Z188,Z188⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5830,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1943,(R (R Z7018 u41 41) u70 70),Z1943,Z1943⟩,Z2781⟩,⟨⟨Z478,Z5143,Z478,Z478⟩,⟨(R u122 (R u89 Z1340 89) 122),Z6102,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R (R Z7381 u41 41) u59 59) u123 123),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z647,Z5306,Z647,Z647⟩,⟨(R u96 Z1600 96),Z6366,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2344 u125 125),(R (R (R Z7780 u41 41) u59 59) u123 123),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3454⟩,⟨⟨Z923,Z5585,Z923,Z923⟩,⟨Z1796,(R (R Z6724 u41 41) u70 70),Z1796,Z1796⟩,(R u113 Z2509 113),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z931 u81 81),Z5649,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1801,(R (R Z6762 u59 59) u123 123),Z1801,Z1801⟩,(R u113 Z2549 113)⟩,⟨⟨Z193,Z4854,Z193,Z193⟩,⟨Z1107,Z5837,Z1107,Z1107⟩,⟨Z1956,(R (R (R Z7032 u59 59) u70 70) u123 123),Z1956,Z1956⟩,Z2786⟩,⟨⟨Z498,Z5148,Z498,Z498⟩,⟨(R u122 Z1353 122),Z6112,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R (R Z2159 u41 41) u58 58),Z7401,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,(R Z3208 u125 125)⟩,⟨⟨Z660,Z5332,Z660,Z660⟩,⟨(R u96 Z1605 96),Z6384,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),(R Z7797 u41 41),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z983 u81 81),Z5706,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1827,(R Z6849 u41 41),Z1827,Z1827⟩,(R Z2626 u123 123)⟩,⟨⟨Z308,Z4920,Z308,Z308⟩,⟨(R u85 Z1175 85),(R Z5954 u70 70),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1999,(R (R Z7150 u59 59) u123 123),Z1999,Z1999⟩,Z2837⟩,⟨⟨Z522,Z5198,Z522,Z522⟩,⟨(R u96 Z1440 96),Z6176,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2217,Z7492,Z2217,Z2217⟩,Z3318⟩,⟨⟨Z707,Z5377,Z707,Z707⟩,⟨(R u96 Z1648 96),Z6538,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2389 112),Z3589⟩⟩,⟨⟨⟨Z139,Z4739,Z139,Z139⟩,⟨Z1018,Z5746,Z1018,Z1018⟩,⟨Z1863,(R Z6907 u70 70),Z1863,Z1863⟩,Z2678⟩,⟨⟨Z348,Z5043,Z348,Z348⟩,⟨(R u32 Z1216 32),Z6006,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2023,(R Z7208 u41 41),Z2023,Z2023⟩,(R u122 Z2984 122)⟩,⟨⟨(R Z560 u73 73),Z5258,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u89 Z1504 89),Z6240,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2254 48),(R Z7548 u41 41),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3352⟩,⟨⟨Z749,Z5417,Z749,Z749⟩,⟨Z1723,(R Z6604 u41 41),Z1723,Z1723⟩,(R u112 Z2434 112),Z3649⟩⟩,⟨⟨⟨Z177,Z4779,Z177,Z177⟩,⟨Z1041,Z5792,Z1041,Z1041⟩,⟨Z1911,(R Z6967 u70 70),Z1911,Z1911⟩,Z2763⟩,⟨⟨Z385,Z5097,Z385,Z385⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z6062 u70 70),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2061 112),(R Z7313 u41 41),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u122 Z3093 122)⟩,⟨⟨Z616,Z5287,Z616,Z616⟩,⟨(R u96 Z1557 96),(R Z6324 u41 41),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u61 Z2303 61),Z7735,(R u61 Z2303 61),(R u61 Z2303 61)⟩,Z3430⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5548,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1759,Z6660,Z1759,Z1759⟩,(R u112 Z2478 112),Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨Z936,Z5671,Z936,Z936⟩,⟨Z1811,(R (R Z6777 u59 59) u123 123),Z1811,Z1811⟩,(R u122 (R u113 Z2553 113) 122)⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z4865,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1121,Z5859,Z1121,Z1121⟩,⟨(R Z1972 u70 70),(R (R Z7080 u59 59) u123 123),(R Z1972 u70 70),(R Z1972 u70 70)⟩,Z2797⟩,⟨⟨Z502,Z5164,Z502,Z502⟩,⟨(R u89 Z1389 89),Z6130,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2167,(R (R Z7421 u59 59) u123 123),Z2167,Z2167⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z669 u73 73),Z5353,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1628 32),Z6410,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),Z7804,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z988 u81 81),Z5714,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1845,(R Z6863 u41 41),Z1845,Z1845⟩,Z2647⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4933,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1181,Z5962,Z1181,Z1181⟩,⟨Z2009,(R (R (R Z7156 u41 41) u59 59) u123 123),Z2009,Z2009⟩,Z2843⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5211,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z6184,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2228,(R Z7524 u41 41),Z2228,Z2228⟩,Z3324⟩,⟨⟨(R Z721 u70 70),Z5388,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1652 96),Z6556,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2404 48),Z3617⟩⟩,⟨⟨⟨Z154,Z4751,Z154,Z154⟩,⟨Z1023,Z5752,Z1023,Z1023⟩,⟨Z1868,(R Z6927 u70 70),Z1868,Z1868⟩,(R u113 Z2713 113)⟩,⟨⟨Z352,Z5056,Z352,Z352⟩,⟨(R u96 Z1229 96),(R (R Z6022 u59 59) u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2027,Z7217,Z2027,Z2027⟩,(R u122 Z2992 122)⟩,⟨⟨Z565,Z5264,Z565,Z565⟩,⟨(R u32 Z1523 32),(R (R Z6286 u59 59) u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),(R (R Z7555 u59 59) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3384⟩,⟨⟨Z772,Z5473,Z772,Z772⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6621 u59 59) u123 123),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u48 Z2456 48),Z3663⟩⟩,⟨⟨⟨Z181,Z4793,Z181,Z181⟩,⟨(R u85 Z1077 85),Z5809,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1920,(R Z6997 u70 70),Z1920,Z1920⟩,Z2772⟩,⟨⟨(R Z403 u70 70),Z5107,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1307,(R (R Z6076 u41 41) u70 70),Z1307,Z1307⟩,⟨(R u112 Z2070 112),(R Z7355 u41 41),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z622,Z5293,Z622,Z622⟩,⟨(R u96 Z1561 96),Z6332,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2328,(R (R Z7746 u59 59) u123 123),Z2328,Z2328⟩,Z3439⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5561,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1763,(R (R Z6684 u59 59) u123 123),Z1763,Z1763⟩,(R u112 Z2482 112),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5686,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1815,Z6798,Z1815,Z1815⟩,(R u122 (R u113 Z2557 113) 122)⟩,⟨⟨Z262,Z4900,Z262,Z262⟩,⟨(R u85 Z1130 85),Z5865,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1976 u70 70),Z7089,(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R (R Z2813 u51 51) u53 53)⟩,⟨⟨(R Z506 u73 73),Z5184,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R Z1411 u123 123),(R Z6142 u41 41),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2171,(R (R Z7459 u59 59) u123 123),Z2171,Z2171⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z677,Z5360,Z677,Z677⟩,⟨(R u32 Z1636 32),(R Z6422 u41 41),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),(R Z7818 u41 41),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,Z5724,Z993,Z993⟩,⟨Z1850,Z6869,Z1850,Z1850⟩,Z2664⟩,⟨⟨Z329,Z4948,Z329,Z329⟩,⟨(R u85 Z1188 85),Z5974,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2015,(R (R Z7168 u59 59) u123 123),Z2015,Z2015⟩,Z2867⟩,⟨⟨Z545,Z5227,Z545,Z545⟩,⟨(R u96 Z1458 96),Z6202,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2237,Z7535,Z2237,Z2237⟩,Z3328⟩,⟨⟨Z736,Z5394,Z736,Z736⟩,⟨(R u96 Z1656 96),Z6578,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u48 Z2408 48),Z3632⟩⟩,⟨⟨⟨Z158,Z4757,Z158,Z158⟩,⟨Z1030,Z5777,Z1030,Z1030⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6951 u70 70),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨Z357,Z5070,Z357,Z357⟩,⟨(R u96 Z1238 96),(R Z6034 u70 70),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),(R (R Z7255 u59 59) u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u122 (R Z2996 u121 121) 122)⟩,⟨⟨Z588,Z5269,Z588,Z588⟩,⟨(R u32 Z1533 32),Z6298,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),Z7593,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3394⟩,⟨⟨Z777,Z5483,Z777,Z777⟩,⟨Z1751,(R Z6632 u41 41),Z1751,Z1751⟩,(R u48 Z2465 48),Z3670⟩⟩,⟨⟨⟨Z185,Z4808,Z185,Z185⟩,⟨(R u85 Z1084 85),Z5815,(R u85 Z1084 85),(R u85 Z1084 85)⟩,⟨Z1930,(R (R (R Z7007 u59 59) u70 70) u123 123),Z1930,Z1930⟩,Z2776⟩,⟨⟨Z471,Z5138,Z471,Z471⟩,⟨(R u89 Z1335 89),(R Z6088 u70 70),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2076 112),(R (R Z7368 u59 59) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5303,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),(R (R Z6344 u59 59) u123 123),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2339,(R (R Z7761 u59 59) u123 123),Z2339,Z2339⟩,Z3446⟩,⟨⟨Z920,Z5565,Z920,Z920⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6717 u70 70),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u112 Z2487 112),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,Z5697,Z969,Z969⟩,⟨Z1820,(R (R Z6804 u59 59) u123 123),Z1820,Z1820⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z269 u5 5),Z4905,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1148,Z5872,Z1148,Z1148⟩,⟨Z1990,(R Z7130 u41 41),Z1990,Z1990⟩,Z2832⟩,⟨⟨(R Z510 u73 73),Z5191,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1426 32),Z6156,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u122 Z2182 122),(R (R Z7477 u59 59) u123 123),(R u122 Z2182 122),(R u122 Z2182 122)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z689,Z5369,Z689,Z689⟩,⟨(R u96 Z1644 96),(R (R Z6442 u59 59) u123 123),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7828 u41 41) u59 59) u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4732,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z5742,Z1005,Z1005⟩,⟨Z1854,(R Z6891 u70 70),Z1854,Z1854⟩,Z2673⟩,⟨⟨Z336,Z5001,Z336,Z336⟩,⟨(R u32 Z1209 32),Z5994,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2019,Z7188,Z2019,Z2019⟩,Z2887⟩,⟨⟨Z555,Z5242,Z555,Z555⟩,⟨(R u89 (R u85 Z1497 85) 89),Z6216,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R Z2241 u123 123),Z7542,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3337⟩,⟨⟨Z741,Z5409,Z741,Z741⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6588,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2430 112),Z3641⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4767,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1037,Z5785,Z1037,Z1037⟩,⟨Z1899,(R (R (R Z6957 u59 59) u70 70) u123 123),Z1899,Z1899⟩,Z2750⟩,⟨⟨Z372,Z5083,Z372,Z372⟩,⟨(R u96 Z1245 96),(R Z6044 u70 70),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z7278,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z599,Z5280,Z599,Z599⟩,⟨(R u96 Z1547 96),Z6314,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),(R (R (R Z7616 u41 41) u59 59) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3412⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5526,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1755,(R (R (R Z6646 u41 41) u59 59) u123 123),Z1755,Z1755⟩,(R u112 Z2474 112),Z3680⟩⟩,⟨⟨⟨Z189,Z4821,Z189,Z189⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5831,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z1950,(R (R (R (R Z7020 u41 41) u59 59) u70 70) u123 123),Z1950,Z1950⟩,Z2782⟩,⟨⟨(R Z481 u9 9),Z5144,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u89 Z1341 89),Z6104,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7383,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R u61 Z3121 61)⟩,⟨⟨Z652,Z5308,Z652,Z652⟩,⟨(R u96 Z1601 96),Z6370,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2345 u125 125),Z7782,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3456⟩,⟨⟨Z924,Z5586,Z924,Z924⟩,⟨Z1797,(R Z6725 u70 70),Z1797,Z1797⟩,(R u113 Z2511 113),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z932 u81 81),Z5652,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1808,Z6773,Z1808,Z1808⟩,(R u122 (R u113 Z2550 113) 122)⟩,⟨⟨(R u65 Z231 65),Z4859,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1112,Z5849,Z1112,Z1112⟩,⟨Z1958,Z7039,Z1958,Z1958⟩,Z2787⟩,⟨⟨Z499,Z5156,Z499,Z499⟩,⟨Z1360,Z6114,Z1360,Z1360⟩,⟨(R Z2162 u58 58),(R Z7404 u41 41),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u61 Z3225 61)⟩,⟨⟨(R Z665 u73 73),Z5336,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1606 96),Z6388,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),(R Z7799 u41 41),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z984 u81 81),Z5707,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1828,(R (R Z6854 u59 59) u123 123),Z1828,Z1828⟩,Z2628⟩,⟨⟨Z309,Z4921,Z309,Z309⟩,⟨(R u85 Z1177 85),(R Z5956 u70 70),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2004,(R Z7152 u41 41),Z2004,Z2004⟩,Z2838⟩,⟨⟨Z531,Z5202,Z531,Z531⟩,⟨(R u96 Z1444 96),Z6178,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2219,(R (R Z7499 u59 59) u123 123),Z2219,Z2219⟩,Z3319⟩,⟨⟨(R Z718 u70 70),Z5378,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u96 Z1649 96),(R Z6542 u41 41),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2390 112),Z3613⟩⟩,⟨⟨⟨Z141,Z4740,Z141,Z141⟩,⟨Z1019,Z5747,Z1019,Z1019⟩,⟨Z1865,(R (R Z6910 u41 41) u70 70),Z1865,Z1865⟩,Z2679⟩,⟨⟨Z349,Z5046,Z349,Z349⟩,⟨(R u32 Z1218 32),Z6008,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2024,Z7209,Z2024,Z2024⟩,(R u122 Z2985 122)⟩,⟨⟨(R Z561 u73 73),Z5259,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z6254,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u48 Z2255 48),(R (R (R Z7550 u41 41) u59 59) u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3372⟩,⟨⟨Z761,Z5453,Z761,Z761⟩,⟨(R (R Z1733 u33 33) u50 50),Z6608,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2435 112),Z3651⟩⟩,⟨⟨⟨Z178,Z4783,Z178,Z178⟩,⟨(R u85 Z1070 85),Z5794,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1912,(R (R (R Z6969 u59 59) u70 70) u123 123),Z1912,Z1912⟩,Z2764⟩,⟨⟨Z386,Z5100,Z386,Z386⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6064 u70 70),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2064 112),Z7314,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u122 Z3094 122)⟩,⟨⟨Z617,Z5288,Z617,Z617⟩,⟨(R u96 Z1558 96),Z6326,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u61 Z2305 61),(R (R Z7739 u59 59) u123 123),(R u61 Z2305 61),(R u61 Z2305 61)⟩,Z3433⟩,⟨⟨Z883,Z5551,Z883,Z883⟩,⟨Z1760,(R (R Z6666 u59 59) u123 123),Z1760,Z1760⟩,(R u112 Z2479 112),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z5679,Z941,Z941⟩,⟨Z1812,(R (R Z6791 u59 59) u123 123),Z1812,Z1812⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z238 65),Z4871,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u85 Z1122 85),Z5861,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1973 u70 70),Z7085,(R Z1973 u70 70),(R Z1973 u70 70)⟩,Z2807⟩,⟨⟨Z503,Z5167,Z503,Z503⟩,⟨(R u89 Z1397 89),Z6134,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u122 Z2168 122),(R Z7446 u41 41),(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R Z3261 u125 125)⟩,⟨⟨(R Z670 u73 73),Z5355,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1629 32),Z6412,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),(R (R Z7806 u59 59) u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3500⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3879,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z989,Z5717,Z989,Z989⟩,⟨Z1846,(R Z6864 u41 41),Z1846,Z1846⟩,Z2648⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4940,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u85 Z1185 85),Z5964,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2010,Z7158,Z2010,Z2010⟩,Z2864⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5217,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z6194,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2230,Z7527,Z2230,Z2230⟩,Z3325⟩,⟨⟨(R Z723 u70 70),Z5389,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1653 96),(R (R Z6562 u59 59) u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2405 48),Z3618⟩⟩,⟨⟨⟨Z155,Z4752,Z155,Z155⟩,⟨Z1024,Z5760,Z1024,Z1024⟩,⟨Z1869,(R (R (R Z6944 u59 59) u70 70) u123 123),Z1869,Z1869⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨Z353,Z5058,Z353,Z353⟩,⟨(R u96 Z1232 96),(R (R Z6024 u59 59) u123 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2028,(R (R Z7225 u59 59) u123 123),Z2028,Z2028⟩,(R u122 (R Z2993 u121 121) 122)⟩,⟨⟨Z567,Z5265,Z567,Z567⟩,⟨(R u32 Z1530 32),(R (R Z6288 u59 59) u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),(R (R Z7559 u59 59) u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3385⟩,⟨⟨Z773,Z5476,Z773,Z773⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6623 u59 59) u123 123),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u48 Z2457 48),Z3665⟩⟩,⟨⟨⟨Z182,Z4794,Z182,Z182⟩,⟨(R u85 Z1078 85),Z5812,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z1922,(R (R (R Z6999 u59 59) u70 70) u123 123),Z1922,Z1922⟩,Z2773⟩,⟨⟨Z404,Z5114,Z404,Z404⟩,⟨Z1321,(R Z6078 u70 70),Z1321,Z1321⟩,⟨(R u112 Z2071 112),Z7356,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u61 Z3108 61)⟩,⟨⟨Z628,Z5298,Z628,Z628⟩,⟨(R u32 Z1576 32),Z6334,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,(R (R (R Z7752 u41 41) u59 59) u123 123),Z2332,Z2332⟩,Z3441⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5562,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1765,(R (R Z6694 u59 59) u123 123),Z1765,Z1765⟩,(R u112 Z2483 112),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5692,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1817,(R Z6799 u41 41),Z1817,Z1817⟩,(R u113 Z2558 113)⟩,⟨⟨Z263,Z4902,Z263,Z263⟩,⟨Z1134,Z5869,Z1134,Z1134⟩,⟨Z1977,Z7091,Z1977,Z1977⟩,Z2819⟩,⟨⟨(R Z507 u73 73),Z5185,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1413,Z6146,Z1413,Z1413⟩,⟨(R u122 Z2172 122),(R (R Z7466 u59 59) u123 123),(R u122 Z2172 122),(R u122 Z2172 122)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z678,Z5362,Z678,Z678⟩,⟨(R u32 Z1638 32),Z6426,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2376 112),(R Z7819 u41 41),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4536,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z995,Z5727,Z995,Z995⟩,⟨Z1851,Z6874,Z1851,Z1851⟩,Z2670⟩,⟨⟨Z330,Z4971,Z330,Z330⟩,⟨(R u85 Z1189 85),Z5978,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2016,Z7174,Z2016,Z2016⟩,Z2873⟩,⟨⟨Z546,Z5230,Z546,Z546⟩,⟨Z1466,(R Z6206 u41 41),Z1466,Z1466⟩,⟨(R Z2238 u123 123),(R (R Z7537 u59 59) u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3331⟩,⟨⟨Z737,Z5406,Z737,Z737⟩,⟨(R u96 Z1657 96),Z6580,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u48 Z2411 48),Z3633⟩⟩,⟨⟨⟨Z159,Z4758,Z159,Z159⟩,⟨Z1031,Z5779,Z1031,Z1031⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6952 u41 41) u70 70),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2734⟩,⟨⟨Z359,Z5072,Z359,Z359⟩,⟨(R u96 Z1241 96),(R Z6036 u70 70),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),(R (R Z7263 u59 59) u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u122 (R Z2997 u121 121) 122)⟩,⟨⟨Z590,Z5271,Z590,Z590⟩,⟨(R u32 Z1534 32),Z6300,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),(R (R Z7595 u59 59) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5505,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1752,(R Z6636 u41 41),Z1752,Z1752⟩,(R u48 Z2471 48),Z3672⟩⟩,⟨⟨⟨Z186,Z4812,Z186,Z186⟩,⟨(R u85 Z1088 85),Z5816,(R u85 Z1088 85),(R u85 Z1088 85)⟩,⟨Z1931,(R (R (R Z7014 u59 59) u70 70) u123 123),Z1931,Z1931⟩,Z2779⟩,⟨⟨Z472,Z5139,Z472,Z472⟩,⟨(R u122 (R u89 Z1337 89) 122),(R (R (R Z6094 u59 59) u70 70) u123 123),(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2110,(R (R Z7375 u59 59) u123 123),Z2110,Z2110⟩,(R u61 Z3115 61)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5304,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z6350,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2342 u125 125),(R (R Z7764 u59 59) u123 123),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3449⟩,⟨⟨Z921,Z5581,Z921,Z921⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6721 u70 70),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u113 Z2506 113),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,Z5701,Z971,Z971⟩,⟨Z1821,Z6808,Z1821,Z1821⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z270 u5 5),Z4910,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1154,(R Z5879 u70 70),Z1154,Z1154⟩,⟨Z1993,(R (R Z7135 u59 59) u123 123),Z1993,Z1993⟩,Z2834⟩,⟨⟨Z512,Z5192,Z512,Z512⟩,⟨(R u32 Z1430 32),(R (R Z6162 u59 59) u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2184,(R (R Z7481 u59 59) u123 123),Z2184,Z2184⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z694,Z5370,Z694,Z694⟩,⟨(R u96 Z1645 96),(R (R Z6444 u59 59) u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),(R (R Z7838 u59 59) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1014,Z5743,Z1014,Z1014⟩,⟨Z1856,(R (R Z6894 u41 41) u70 70),Z1856,Z1856⟩,Z2675⟩,⟨⟨Z345,Z5007,Z345,Z345⟩,⟨(R u32 Z1210 32),Z5996,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2020,(R (R Z7200 u59 59) u123 123),Z2020,Z2020⟩,Z2890⟩,⟨⟨Z557,Z5248,Z557,Z557⟩,⟨(R u89 Z1498 89),Z6218,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2248 48),(R (R Z7544 u59 59) u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3339⟩,⟨⟨Z742,Z5413,Z742,Z742⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6594 u59 59) u123 123),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2431 112),Z3642⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4768,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1038,Z5787,Z1038,Z1038⟩,⟨Z1901,(R Z6961 u70 70),Z1901,Z1901⟩,Z2754⟩,⟨⟨Z377,Z5087,Z377,Z377⟩,⟨(R u96 Z1247 96),(R Z6046 u70 70),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),(R (R Z7281 u59 59) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3077 u59 59)⟩,⟨⟨Z600,Z5283,Z600,Z600⟩,⟨(R u96 Z1548 96),Z6316,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),Z7618,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3417⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5531,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1756,(R (R (R Z6648 u41 41) u59 59) u123 123),Z1756,Z1756⟩,(R u112 Z2475 112),Z3708⟩⟩,⟨⟨⟨Z190,Z4822,Z190,Z190⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5832,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z1951,(R Z7022 u70 70),Z1951,Z1951⟩,Z2783⟩,⟨⟨(R Z483 u9 9),Z5145,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u122 (R u89 Z1342 89) 122),Z6106,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z7386 u59 59) u123 123),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z653,Z5309,Z653,Z653⟩,⟨(R u96 Z1602 96),(R Z6374 u41 41),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2346 u125 125),(R (R Z7785 u59 59) u123 123),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3462⟩,⟨⟨Z925,Z5597,Z925,Z925⟩,⟨Z1798,(R Z6727 u70 70),Z1798,Z1798⟩,(R u113 Z2513 113),Z3820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26803 ok26803)
