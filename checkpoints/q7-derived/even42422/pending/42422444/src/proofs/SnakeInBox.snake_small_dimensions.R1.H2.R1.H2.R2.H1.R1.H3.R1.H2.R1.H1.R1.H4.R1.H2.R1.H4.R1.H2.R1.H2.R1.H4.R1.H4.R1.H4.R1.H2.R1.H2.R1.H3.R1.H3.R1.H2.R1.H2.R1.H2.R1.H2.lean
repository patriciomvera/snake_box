import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s42964 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3375389) (lf 882783596854001678) (lf 1138821)) (node (lf 19998818348) (lf 819754099167117364) (lf 19998818348) (lf 19998818348)) (node (lf 14564270217) (lf 8043699237328807100446) (lf 14564270217) (lf 14564270217)) (node (lf 1777825) (lf 1107974028415385612) (lf 1777825) (lf 1777825))) (node (node (lf 25840603766799) (lf 3293511) (lf 9076707896060143026202) (lf 25840603766799)) (node (lf 63225878454323) (lf 5756068777307456864272) (lf 63225878454323) (lf 63225878454323)) (node (lf 5302181903) (lf 8043681230626878980140) (lf 5302181903) (lf 5302181903)) (node (lf 139104127590605) (lf 1157562554194542628) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14362787992) (lf 3424633) (lf 1098986069003108402) (lf 14362787992)) (node (lf 94905178124558541550665754) (lf 8855419019271705673744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761367) (lf 9372080995515052818484) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386258998) (lf 7453124191697502322696) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 122608365592731) (lf 954852741669879836) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105535) (lf 7822203199355556839452) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029609626) (lf 9298239990318203011150) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180221) (lf 7453223273088327909388) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 9076689875064563744782) (lf 40133852274697)) (node (lf 103915460010125) (lf 1080963977066709046) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173398221003) (lf 9298239963929923944478) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16443613413) (lf 1157533965415399438) (lf 16443613413) (lf 16443613413))) (node (node (lf 113811198828687) (lf 3424597) (lf 1062939679261081636) (lf 113811198828687)) (node (lf 12416622757) (lf 9297861653864642740240) (lf 12416622757) (lf 12416622757)) (node (lf 5436465229) (lf 9372026947921477763116) (lf 5436465229) (lf 5436465229)) (node (lf 1648386740366983214) (lf 108860308766770) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 3959660571) (lf 3506557) (lf 1126034055449444402) (lf 3959660571)) (node (lf 8389107765) (lf 8855193843688383250456) (lf 8389107765) (lf 8389107765)) (node (lf 2023639) (lf 8043699252721969889338) (lf 2023639) (lf 2023639)) (node (lf 13872528070710259286072) (lf 8707601867903835865096) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1351717) (lf 954852741804097566) (lf 1351717) (lf 1351717)) (node (lf 178126521434181) (lf 9371864809538799108124) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832804045) (lf 9372063002007264231514) (lf 14832804045) (lf 14832804045)) (node (lf 140204310257855) (lf 1107962482066341900) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 10403029131) (lf 3391789) (lf 8707601877799440515098) (lf 10403029131)) (node (lf 97318524477583) (lf 1135017068199903304) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 8855355982071061905448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503794345) (lf 84671052791834) (lf 15503794345) (lf 15503794345))) (node (node (lf 97316511015053) (lf 3514795) (lf 9076707901557701165092) (lf 97316511015053)) (node (lf 3825655861) (lf 6420241635954756255760) (lf 3825655861) (lf 3825655861)) (node (lf 14027432081) (lf 7600959373956556062766) (lf 14027432081) (lf 14027432081)) (node (lf 8255332403) (lf 1157562556342026308) (lf 8255332403) (lf 8255332403))) (node (node (lf 120409073868939) (lf 837759150552727568) (lf 8707773038774536716358) (lf 120409073868939)) (node (lf 4228341807) (lf 9371900836136794882072) (lf 4228341807) (lf 4228341807)) (node (lf 14564384981) (lf 8855355999663247949896) (lf 14564384981) (lf 14564384981)) (node (lf 69827243696219) (lf 8707745983091911983112) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 30239724216359) (lf 981877088682983464) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468220762757857351) (lf 8855193846986918133790) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6375989279) (lf 1157509775756574728) (lf 6375989279) (lf 6375989279)) (node (lf 3252619) (lf 9003074034455920082956) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112709673787531) (lf 3408193) (lf 1098962979258777626) (lf 112709673787531)) (node (lf 3288670225) (lf 1117009266760155220) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629901) (lf 8855220876281263800364) (lf 130306960629901) (lf 130306960629901)) (node (lf 137454793089226) (lf 1125984577425514522) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 14295670937) (lf 3309935) (lf 9224254833649393369126) (lf 14295670937)) (node (lf 16711622837) (lf 7527109330774125920272) (lf 16711622837) (lf 16711622837)) (node (lf 1531287651155091524) (lf 9298140893534214635566) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 139104664330421) (lf 1126035157578367094) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 121506572230797) (lf 900809545872900120) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226783) (lf 9371657643955939688476) (lf 12819226783) (lf 12819226783)) (node (lf 104576584825608357357895706) (lf 8855392030659290234956) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1144052860663447738) (lf 9002650696090946486284) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 10920724719606218129416) (lf 1116987276527599660) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 99135164195684672269221896) (lf 9297942726354516951070) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 729169) (lf 738678858970333196) (lf 729169) (lf 729169)) (node (lf 3211535) (lf 738668407570071566) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 9463472261) (lf 3490077) (lf 1098956382189010958) (lf 9463472261)) (node (lf 3288703013) (lf 927840490224205876) (lf 3288703013) (lf 3288703013)) (node (lf 1486237360290627659) (lf 8043708244528061857822) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2900082) (lf 693632416597884942) (lf 2900082) (lf 2900082))) (node (node (lf 1215997190170869775) (lf 3539273) (lf 9224434971037418749978) (lf 1215997190170869775)) (node (lf 7717969971) (lf 5829873768000938803216) (lf 7717969971) (lf 7717969971)) (node (lf 114912858267791) (lf 9150503889449974857772) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007368016167084) (lf 1157532867514368038) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330573028833030774792) (lf 3539321) (lf 1062958370958917682) (lf 10330573028833030774792)) (node (lf 137451705696443) (lf 9372062961325334003728) (lf 137451705696443) (lf 137451705696443)) (node (lf 1540295950055702615) (lf 9371864823832450269238) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 136905775308983) (lf 6051225685288554807304) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8191210140627843104910) (lf 1116982328255512604) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105533) (lf 8855256896282189807644) (lf 2105533) (lf 2105533)) (node (lf 8389369947) (lf 9372081009808703979598) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131196) (lf 7231871351402665394188) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1188989886728962057) (lf 3227943) (lf 9076707889463073259534) (lf 1188989886728962057)) (node (lf 846773498580074636) (lf 918836589504331834) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1053962173398212746) (lf 9372080983420424912926) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16443547813) (lf 1157554856136638478) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837191354318991) (lf 3359063) (lf 7453367401470543560740) (lf 927837191354318991)) (node (lf 1098981675520925860) (lf 6862900443329807499280) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5436448841) (lf 6863008546213539004462) (lf 5436448841) (lf 5436448841)) (node (lf 7584194609) (lf 129753177489458) (lf 7584194609) (lf 7584194609))) (node (node (lf 6107160603) (lf 3408255) (lf 9002902928456405270596) (lf 6107160603)) (node (lf 12685107381) (lf 8043555118842196099096) (lf 12685107381) (lf 12685107381)) (node (lf 16577650887) (lf 8043708259921224646714) (lf 16577650887) (lf 16577650887)) (node (lf 16712130777) (lf 7305658325498614562824) (lf 16712130777) (lf 16712130777))) (node (node (lf 160532187643941) (lf 1116982328389730334) (lf 160532187643941) (lf 160532187643941)) (node (lf 112713432342661) (lf 9371900838335818137628) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832738461) (lf 9372081028500401651824) (lf 14832738461) (lf 14832738461)) (node (lf 1153061708849987774) (lf 8707745985290935238668) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 13624369291) (lf 3195187) (lf 747682203894595610) (lf 13624369291)) (node (lf 96768768655502) (lf 1080976071694614604) (lf 96768768655502) (lf 96768768655502)) (node (lf 114912724082829) (lf 8855364989270316662824) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712081577) (lf 891801247240732698) (lf 16712081577) (lf 16712081577))) (node (node (lf 114910844559497) (lf 3228003) (lf 9224480012531250675748) (lf 114910844559497)) (node (lf 3825639465) (lf 7600833256674315042832) (lf 3825639465) (lf 3825639465)) (node (lf 8855378520966094717072) (lf 9298077843139431333934) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727329415253) (lf 1157559257941311558) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 981886983818403978) (lf 963859940119330832) (lf 9003074066341757288518) (lf 981886983818403978)) (node (lf 4228309023) (lf 9372080980121890029592) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 9371873840927309676616) (lf 14564368585) (lf 14564368585)) (node (lf 13946306041455445950522) (lf 9224281838754483224584) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 161631833489447) (lf 1144006675268616232) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167328839) (lf 7527046288075924013086) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587355) (lf 1157533965012746248) (lf 17114587355) (lf 17114587355)) (node (lf 3449251) (lf 9224479999337111142412) (lf 3449251) (lf 3449251)))) (node (node (node (lf 95118293082253) (lf 3522881) (lf 7453367395972985421850) (lf 95118293082253)) (node (lf 11879702697) (lf 1117010366271782998) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898132620) (lf 9371765739143089799212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722466349) (lf 747687708901818404) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295670917) (lf 3441009) (lf 9076689888258703278118) (lf 14295670917)) (node (lf 9150418326558640242840) (lf 9371783738148436525072) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777877) (lf 9372026949020989390894) (lf 1777877) (lf 1777877)) (node (lf 1117027413064843444) (lf 6124949611188743929864) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 34636696870927) (lf 1080953530968047640) (lf 34636696870927) (lf 34636696870927)) (node (lf 516153) (lf 7822176177757792567324) (lf 516153) (lf 516153)) (node (lf 138003542139083) (lf 8855419052257054507084) (lf 138003542139083) (lf 138003542139083)) (node (lf 1144052309766652090) (lf 693631311784656908) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 11342766245) (lf 819750800632234030) (lf 11342766245) (lf 11342766245)) (node (lf 119310502125765) (lf 8043600158137004769310) (lf 119310502125765) (lf 119310502125765)) (node (lf 106390194915959185433296928) (lf 76969169657868) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375377) (lf 8707601871202370748430) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1155205) (lf 3440927) (lf 7453367389375915655182) (lf 1155205)) (node (lf 4094009357) (lf 1116991674574110772) (lf 4094009357) (lf 4094009357)) (node (lf 120410416455883) (lf 8043735266125826129950) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925351) (lf 1157515273717448718) (lf 1925351) (lf 1925351))) (node (node (lf 96216999387275) (lf 3293515) (lf 747687701452734500) (lf 96216999387275)) (node (lf 31339638579237) (lf 6862891436130552741904) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609439662223) (lf 8855364991469339918380) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298240007367613317292) (lf 1157554857747251238) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1777817) (lf 3277179) (lf 1062960569982206002) (lf 1777817)) (node (lf 137451705688218) (lf 8043483061248158040088) (lf 137451705688218) (lf 137451705688218)) (node (lf 1777879) (lf 9298113876334496874550) (lf 1777879) (lf 1777879)) (node (lf 1144050661371723958) (lf 7453178234893030866952) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 270361) (lf 774708756708950046) (lf 270361) (lf 270361)) (node (lf 1450145) (lf 9297996768450533867548) (lf 1450145) (lf 1450145)) (node (lf 6241820701) (lf 9372062998708729348180) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 9002758782482003574796) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110512261177481) (lf 3457321) (lf 9076897040647423164430) (lf 110512261177481)) (node (lf 1062952877763625100) (lf 981886984287633466) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 51132458688581) (lf 8855256902879259574312) (lf 51132458688581) (lf 51132458688581)) (node (lf 1892519) (lf 1157560353694859278) (lf 1892519) (lf 1892519))) (node (node (lf 26939175854093) (lf 3440987) (lf 9224254832549881741348) (lf 26939175854093)) (node (lf 65424633258023) (lf 8043492064049366286352) (lf 65424633258023) (lf 65424633258023)) (node (lf 5436416017) (lf 9150404811357684154414) (lf 5436416017) (lf 5436416017)) (node (lf 132507057660081) (lf 141303753916466) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102815008792731) (lf 734170311808974864) (lf 9076707919149887209540) (lf 102815008792731)) (node (lf 12685058221) (lf 7379535382582227583000) (lf 12685058221) (lf 12685058221)) (node (lf 8120901719) (lf 8043735281518988918842) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812229816) (lf 9224119709167897591816) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99517145063557) (lf 783718705078321192) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377182341) (lf 9371927859933582409756) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376087639) (lf 88521021857818) (lf 6376087639) (lf 6376087639)) (node (lf 1056889) (lf 8707754992490189996044) (lf 1056889) (lf 1056889)))) (node (node (node (lf 42333143965709) (lf 3391797) (lf 8707610884998695272474) (lf 42333143965709)) (node (lf 1450033) (lf 981897979403911246) (lf 1450033) (lf 1450033)) (node (lf 130306960629963) (lf 9298239969427482083368) (lf 130306960629963) (lf 130306960629963)) (node (lf 1117024664420122792) (lf 1062938033081122842) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 7674638256168252850312) (lf 3178861) (lf 1062940778772709414) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 6862972500923845558288) (lf 8120639529) (lf 8120639529)) (node (lf 1753300) (lf 8855364992568851546158) (lf 1753300) (lf 1753300)) (node (lf 66528305913909) (lf 1157559258209747018) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51129237069837) (lf 1144003925214478352) (lf 9003074068540780544074) (lf 51129237069837)) (node (lf 8523341855) (lf 7379409283991684235292) (lf 8523341855) (lf 8523341855)) (node (lf 14564270233) (lf 9298239987019668127816) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140443) (lf 5682236762817187397644) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 819750800968704162) (lf 837764099630121004) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 117661570236615) (lf 9371720695450234617886) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967038111) (lf 1157559253780561928) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 7231817309306648477710) (lf 3178761) (lf 3178761)))) (node (node (node (lf 112711552966797) (lf 3227973) (lf 9224254827052323602458) (lf 112711552966797)) (node (lf 11879686289) (lf 1135026963804553306) (lf 11879686289) (lf 11879686289)) (node (lf 44535523139655) (lf 7822257251347178405932) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639371844329504812) (lf 1157532867380150308) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 116560313385092) (lf 3539313) (lf 9076707902657212792870) (lf 116560313385092)) (node (lf 8254890043) (lf 8855337954478412857360) (lf 8254890043) (lf 8254890043)) (node (lf 16443416773) (lf 8043618184630142189620) (lf 16443416773) (lf 16443416773)) (node (lf 69827109511255) (lf 9002641686692668473352) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10551960982613844549658) (lf 756694358065217564) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 466993) (lf 7379472334386467536924) (lf 466993) (lf 466993)) (node (lf 16846151899) (lf 9298239989218691383372) (lf 16846151899) (lf 16846151899)) (node (lf 68727329366077) (lf 8707556834106585333772) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11879653541) (lf 927837191689322542) (lf 11879653541) (lf 11879653541)) (node (lf 114912455614601) (lf 7527109338470707314718) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105567) (lf 1157532865769537548) (lf 2105567) (lf 2105567)) (node (lf 3490065) (lf 747675606824828942) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1613957) (lf 3178789) (lf 9224254820455253835790) (lf 1613957)) (node (lf 90673421238059478307602444) (lf 900819991971561526) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410282221707) (lf 8855419026968287068190) (lf 120410282221707) (lf 120410282221707)) (node (lf 1941733) (lf 78073983025166) (lf 1941733) (lf 1941733))) (node (node (lf 113811198713999) (lf 3440973) (lf 9224119724561060380708) (lf 113811198713999)) (node (lf 64325524299813) (lf 7822122127965194256400) (lf 64325524299813) (lf 64325524299813)) (node (lf 999913480378728590) (lf 8855392013067104190508) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 8523472943) (lf 107762944606258) (lf 8523472943) (lf 8523472943))) (node (node (lf 1269787) (lf 3391869) (lf 1099008059235991602) (lf 1269787)) (node (lf 4094124061) (lf 7895918115857467949080) (lf 4094124061) (lf 4094124061)) (node (lf 16577716439) (lf 9372062982216054931510) (lf 16577716439) (lf 16577716439)) (node (lf 2039929) (lf 9224065665972369047560) (lf 2039929) (lf 2039929))) (node (node (lf 1319065) (lf 837759151492251678) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 8855337961075482624028) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 9372062999808240975958) (lf 14832853205) (lf 14832853205)) (node (lf 8523800671) (lf 891789696731332620) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 900812294115631236) (lf 3244331) (lf 738675004639838234) (lf 900812294115631236)) (node (lf 3154436111) (lf 1144016570873266234) (lf 3154436111) (lf 3154436111)) (node (lf 59928551710733) (lf 7600959370658021179432) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712081639) (lf 747686059164614682) (lf 16712081639) (lf 16712081639))) (node (node (lf 82209907429036952849072140) (lf 3408225) (lf 9076689887159191650340) (lf 82209907429036952849072140)) (node (lf 16577454263) (lf 6346436645261274316816) (lf 16577454263) (lf 16577454263)) (node (lf 16174948559) (lf 8043618181331607306286) (lf 16174948559) (lf 16174948559)) (node (lf 8255348851) (lf 1157536168062566468) (lf 8255348851) (lf 8255348851))) (node (node (lf 120409073885339) (lf 774708755769425936) (lf 9224434994127162933316) (lf 120409073885339)) (node (lf 16980091053) (lf 9298059816646293913624) (lf 16980091053) (lf 16980091053)) (node (lf 5973385241) (lf 9371927876426256826426) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979451) (lf 1062924286098292744) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8412490009117514285188) (lf 900812295390167080) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276696404100) (lf 9372080982320913285148) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6376054863) (lf 1157502079175065608) (lf 6376054863) (lf 6376054863)) (node (lf 2105593) (lf 8707773006888699510796) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1207006484530069517) (lf 3473723) (lf 882790193923768346) (lf 1207006484530069517)) (node (lf 7583703087) (lf 1144027565989544014) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323533) (lf 6862972516317008347180) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117024664285675688) (lf 1107970178647597082) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 12147990681) (lf 3162479) (lf 7305793449980110340134) (lf 12147990681)) (node (lf 12416639129) (lf 8855220860888101011472) (lf 12416639129) (lf 12416639129)) (node (lf 64327403610181) (lf 9298113871936450363438) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781667380) (lf 1157560360003092588) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10478164998020239958028) (lf 783715955561054232) (lf 9224480033421971603530) (lf 10478164998020239958028)) (node (lf 17114325179) (lf 8043492070646436053020) (lf 17114325179) (lf 17114325179)) (node (lf 67626341195851) (lf 8043708269816829296716) (lf 67626341195851) (lf 67626341195851)) (node (lf 140204578791643) (lf 7231763265011608305676) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1384489) (lf 954857689941966892) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 7600842271570151194654) (lf 1646665) (lf 1646665)) (node (lf 778333) (lf 725157614727577612) (lf 778333) (lf 778333)) (node (lf 3178765) (lf 9002704740385986658318) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7527046286980976582794) (lf 3162439) (lf 9076689881661633511450) (lf 7527046286980976582794)) (node (lf 16174686353) (lf 1144046257687216240) (lf 16174686353) (lf 16174686353)) (node (lf 43435743043599) (lf 9150422824656682041388) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307900154029) (lf 1157554857613033508) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14429905049) (lf 3252619) (lf 9224480013630762303526) (lf 14429905049)) (node (lf 3959840795) (lf 9298086833846011674640) (lf 3959840795) (lf 3959840795)) (node (lf 16443449557) (lf 9371900851529957670964) (lf 16443449557) (lf 16443449557)) (node (lf 65428660084791) (lf 6124958618387998687240) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12819095707) (lf 837759151358033948) (lf 12819095707) (lf 12819095707)) (node (lf 1564861) (lf 9371720694350722990108) (lf 1564861) (lf 1564861)) (node (lf 16846119115) (lf 9372081008709192351820) (lf 16846119115) (lf 16846119115)) (node (lf 114852675792886373586534460) (lf 6125057699778824273932) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416524425) (lf 1080959579020197934) (lf 12416524425) (lf 12416524425)) (node (lf 114912455598217) (lf 9371783745845017919518) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105565) (lf 1157533965281181708) (lf 2105565) (lf 2105565)) (node (lf 3424537) (lf 8707610878401625505806) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1335429) (lf 3391773) (lf 891790796242960398) (lf 1335429)) (node (lf 19998916652) (lf 837768497676632116) (lf 19998916652) (lf 19998916652)) (node (lf 7969930299079227113608) (lf 8855355976573503766558) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105553) (lf 1157560353560641548) (lf 2105553) (lf 2105553))) (node (node (lf 43432789811215) (lf 3342663) (lf 9224281848650087874586) (lf 43432789811215)) (node (lf 7717953587) (lf 7379382255796850196496) (lf 7717953587) (lf 7717953587)) (node (lf 6375989263) (lf 7600977387255553949740) (lf 6375989263) (lf 6375989263)) (node (lf 130307497500845) (lf 91270270042150) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14362787998) (lf 3449251) (lf 1107993268392067122) (lf 14362787998)) (node (lf 138001394393243) (lf 9371927853336512643088) (lf 138001394393243) (lf 138001394393243)) (node (lf 65426915254343) (lf 8043618185729653817398) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204444672231) (lf 8707502788712033533960) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12819095695) (lf 963859940924637212) (lf 12819095695) (lf 12819095695)) (node (lf 1548473) (lf 8855220867485170778140) (lf 1548473) (lf 1548473)) (node (lf 1810525) (lf 9372026966613175435342) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 8707601870102859120652) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 40134926016521) (lf 3326245) (lf 9224263827654508593166) (lf 40134926016521)) (node (lf 130304812884133) (lf 1116992774085738550) (lf 130304812884133) (lf 130304812884133)) (node (lf 981897982156300426) (lf 9372026940224896368670) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906676933) (lf 909815644944941070) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206245908618) (lf 3473749) (lf 1107975676205875236) (lf 783713206245908618)) (node (lf 12685058213) (lf 9371648630159615164432) (lf 12685058213) (lf 12685058213)) (node (lf 5436465225) (lf 9372062976718496792620) (lf 5436465225) (lf 5436465225)) (node (lf 201219084238894) (lf 141300532297778) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 6107144219) (lf 3539325) (lf 1126035154961088562) (lf 6107144219)) (node (lf 4094009373) (lf 9297915701458217795608) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068487) (lf 8855355991966666555450) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872528070710125068344) (lf 9076536749378697986056) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 29140078370853) (lf 963859941058854942) (lf 29140078370853) (lf 29140078370853)) (node (lf 178126521466949) (lf 7822347314543632957468) (lf 178126521466949) (lf 178126521466949)) (node (lf 16980353237) (lf 9372081016405773746266) (lf 16980353237) (lf 16980353237)) (node (lf 1153061709118619870) (lf 1125976880844259340) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 13624254603) (lf 3457325) (lf 9002749782979330211866) (lf 13624254603)) (node (lf 105015105872015) (lf 1144024267454660680) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114897932) (lf 9298077839840896450600) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16711983273) (lf 141297579343898) (lf 16711983273) (lf 16711983273))) (node (node (lf 114908697059469) (lf 3539297) (lf 9224281854147646013476) (lf 114908697059469)) (node (lf 3825655849) (lf 6862963493724590800912) (lf 3825655849) (lf 3825655849)) (node (lf 16174948553) (lf 8855337970971087274030) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 909835987185123398) (lf 2007157) (lf 2007157))) (node (node (lf 837756402579759242) (lf 900809545336029200) (lf 9002920943954426413126) (lf 837756402579759242)) (node (lf 4228341791) (lf 9298239960631389061144) (lf 4228341791) (lf 4228341791)) (node (lf 14564384969) (lf 9298077857433082495048) (lf 14564384969) (lf 14564384969)) (node (lf 69827243696187) (lf 8707773004689676255240) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 1324087980348211239) (lf 1080956280485314600) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 9297915704756752678942) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523603999) (lf 1157516372826439688) (lf 8523603999) (lf 8523603999)) (node (lf 3318163) (lf 9076861010750892507148) (lf 3318163) (lf 3318163)))) (node (node (node (lf 95118293049483) (lf 3440961) (lf 1107970178647736346) (lf 95118293049483)) (node (lf 7583703081) (lf 1135023665269669972) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898132676) (lf 9297942734051098345516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1125988427864424474) (lf 1941613) (lf 1941613))) (node (node (lf 12147990661) (lf 3342703) (lf 7453376409769309945894) (lf 12147990661)) (node (lf 12416524441) (lf 7600896307069098344464) (lf 12416524441) (lf 12416524441)) (node (lf 12544308438262711230532) (lf 9371927869829187059758) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1135043461982748884) (lf 1157562559697469558) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14832345229) (lf 918823944382414872) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 6346436651858344083484) (lf 17114325167) (lf 17114325167)) (node (lf 14832853195) (lf 9371900864724097204300) (lf 14832853195) (lf 14832853195)) (node (lf 1144052860663316666) (lf 9076437672385918910476) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 97318121824421) (lf 1135001675037114412) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460473106039095304) (lf 9371729702649489375262) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1056857) (lf 1157515273583230988) (lf 1056857) (lf 1056857)) (node (lf 3244303) (lf 7231862345302922264590) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1122437) (lf 3522845) (lf 1107963581577969678) (lf 1122437)) (node (lf 4094009381) (lf 954862087988478004) (lf 4094009381) (lf 4094009381)) (node (lf 181424653697099) (lf 8855364983772758523934) (lf 181424653697099) (lf 181424653697099)) (node (lf 1892581) (lf 1157509776159227918) (lf 1892581) (lf 1892581))) (node (node (lf 1216014783430656015) (lf 3162443) (lf 9076897047244492931098) (lf 1216014783430656015)) (node (lf 7718002739) (lf 6346382602065745772560) (lf 7718002739) (lf 7718002739)) (node (lf 122609439695047) (lf 9298077842039919706156) (lf 122609439695047) (lf 122609439695047)) (node (lf 8855504637150434525356) (lf 1157533967026012198) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330573028833030774792) (lf 3187075) (lf 1098987168514752562) (lf 10330573028833030774792)) (node (lf 1126004373065261210) (lf 9372080975723843518480) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12618104422856315822150) (lf 9298086854736732602422) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204310323415) (lf 6125012661583527231496) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1318945) (lf 1134996726765027356) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 9371765730346996776988) (lf 1515697) (lf 1515697)) (node (lf 6241869853) (lf 9371909876321398472788) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345000124) (lf 7305658327697637818380) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 84122371432581) (lf 3309863) (lf 9224281842053018107918) (lf 84122371432581)) (node (lf 1062952877965025444) (lf 927843788759089210) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679437) (lf 7379481348182792060968) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 1098956382188871694) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354310794) (lf 3424599) (lf 8707745998485074772004) (lf 927837191354310794)) (node (lf 1499191) (lf 7379409277394614468624) (lf 1499191) (lf 1499191)) (node (lf 7583965261) (lf 7600878309163263246382) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132188794928) (lf 141303082745906) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 50031738740763) (lf 3441023) (lf 9224263857341322543172) (lf 50031738740763)) (node (lf 12685107373) (lf 7379481339386699038744) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 8855364999165921312826) (lf 1777753) (lf 1777753)) (node (lf 16712130745) (lf 7453232278088559411208) (lf 16712130745) (lf 16712130745))) (node (node (lf 160532187676709) (lf 1134996726899245086) (lf 160532187676709) (lf 160532187676709)) (node (lf 125908377247941) (lf 8855419025868775440412) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353181) (lf 9372081032898448162936) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 9002893890470824935436) (lf 2105473) (lf 2105473)))) (node (node (node (lf 909811796654784651) (lf 3277107) (lf 7231871359099246788634) (lf 909811796654784651)) (node (lf 104465417232526) (lf 1135019267223158860) (lf 104465417232526) (lf 104465417232526)) (node (lf 121509793849541) (lf 9298086847040151207976) (lf 121509793849541) (lf 121509793849541)) (node (lf 16174882985) (lf 1157533966220705818) (lf 16174882985) (lf 16174882985))) (node (node (lf 6493974569610265067656) (lf 3260771) (lf 882796790993535014) (lf 6493974569610265067656)) (node (lf 3825639449) (lf 8043555114444149587984) (lf 3825639449) (lf 3825639449)) (node (lf 14698602709) (lf 9371864819434403758126) (lf 14698602709) (lf 14698602709)) (node (lf 68727329415221) (lf 1157560357452955718) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 981886983952621706) (lf 981874338628845584) (lf 9076897071433748742214) (lf 981886983952621706)) (node (lf 8523341879) (lf 6346391615862070296604) (lf 8523341879) (lf 8523341879)) (node (lf 16711885013) (lf 9298113886230101524552) (lf 16711885013) (lf 16711885013)) (node (lf 13946297033705831219258) (lf 9003074032256896827400) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 161631833538599) (lf 783720904101576748) (lf 161631833538599) (lf 161631833538599)) (node (lf 118211393167559) (lf 8043555122140730982430) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 909815644542287880) (lf 14967070879) (lf 14967070879)) (node (lf 3482023) (lf 6051225688587089690638) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112710479126669) (lf 3547567) (lf 8707745992987516633114) (lf 112710479126669)) (node (lf 11879702673) (lf 1135024764781297750) (lf 11879702673) (lf 11879702673)) (node (lf 8707854107422429315212) (lf 7379535393577343860780) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 1157516374705487908) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 98966516727940) (lf 3457393) (lf 9224263840848648126502) (lf 98966516727940)) (node (lf 1531963) (lf 7600959357463881646096) (lf 1531963) (lf 1531963)) (node (lf 14832804037) (lf 9372062977818008420398) (lf 14832804037) (lf 14832804037)) (node (lf 1135041811574325428) (lf 630578717978099720) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 52228882915343) (lf 1134996726496591896) (lf 52228882915343) (lf 52228882915343)) (node (lf 516145) (lf 8043537106642709839900) (lf 516145) (lf 516145)) (node (lf 121510733373595) (lf 9298140910026889052236) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 7231817308207136849932) (lf 2072701) (lf 2072701))) (node (node (lf 11879653543) (lf 837765199141748782) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 9297978755151535980574) (lf 13490512069) (lf 13490512069)) (node (lf 1827037) (lf 88520081686540) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 9002749776382260445198) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 11074117765) (lf 3473695) (lf 8707745986390446866446) (lf 11074117765)) (node (lf 7315234829) (lf 1135006073083625524) (lf 7315234829) (lf 7315234829)) (node (lf 129206509478091) (lf 8855392005370522796062) (lf 129206509478091) (lf 129206509478091)) (node (lf 1892515) (lf 747686058359308302) (lf 1892515) (lf 1892515))) (node (node (lf 113809185431691) (lf 3342667) (lf 7231871364596804927524) (lf 113809185431691)) (node (lf 33538661834789) (lf 7379400270195359711248) (lf 33538661834789) (lf 33538661834789)) (node (lf 999913480378728646) (lf 9150512896649229615148) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8523751503) (lf 1157559255793827878) (lf 8523751503) (lf 8523751503))) (node (node (lf 14563877001) (lf 3309947) (lf 1098989367538040882) (lf 14563877001)) (node (lf 1548349) (lf 8855139800492854706200) (lf 1548349) (lf 1548349)) (node (lf 14564384967) (lf 9371900852629469298742) (lf 14564384967) (lf 14564384967)) (node (lf 1144050661371592886) (lf 8707556831907562078216) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 270353) (lf 783715955963707422) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 9371783744745506291740) (lf 2105521) (lf 2105521)) (node (lf 8389369933) (lf 9372081013107238862932) (lf 8389369933) (lf 8389369933)) (node (lf 8523833463) (lf 9076545758776975998988) (lf 8523833463) (lf 8523833463)))) (node (node (node (lf 110512261243017) (lf 3522857) (lf 9224470993237368012814) (lf 110512261243017)) (node (lf 8707709976289488437388) (lf 1080966176089964602) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710789) (lf 9297978760649094119464) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 1157562552718147598) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898509) (lf 3539291) (lf 7453376408669798318116) (lf 44531361898509)) (node (lf 12416639143) (lf 8855148803294062952464) (lf 12416639143) (lf 12416639143)) (node (lf 7583965201) (lf 9371765740242601426990) (lf 7583965201) (lf 7583965201)) (node (lf 16174948529) (lf 137449758998578) (lf 16174948529) (lf 16174948529))) (node (node (lf 120407194837147) (lf 734172510832263184) (lf 9224281871739832057924) (lf 120407194837147)) (node (lf 12685058205) (lf 8043618169236979400728) (lf 12685058205) (lf 12685058205)) (node (lf 5973401625) (lf 8855419042361449857082) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 882780298319118344) (lf 2056315) (lf 2056315))) (node (node (lf 125906229502117) (lf 810740302842593320) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964864197) (lf 9298239962830412316700) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6376087631) (lf 141303082745889) (lf 6376087631) (lf 6376087631)) (node (lf 1056881) (lf 9002902897670079692812) (lf 1056881) (lf 1056881)))) (node (node (node (lf 42334217707533) (lf 3424565) (lf 9002758790178584969242) (lf 42334217707533)) (node (lf 3288719405) (lf 1080977171206242382) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849485) (lf 9372026945722454507560) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080990369708572840) (lf 1157554856941944858) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 7674638256168252833928) (lf 3244397) (lf 1098969576328544294) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 7379481334988652527632) (lf 8120639513) (lf 8120639513)) (node (lf 1786068) (lf 9150512897748741242926) (lf 1786068) (lf 1786068)) (node (lf 68727329169461) (lf 1157560357721391178) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478020867438799962124) (lf 734172511369134104) (lf 9224434997425697816650) (lf 10478020867438799962124)) (node (lf 12819325111) (lf 7526983236581629083676) (lf 12819325111) (lf 12819325111)) (node (lf 16711884953) (lf 9372026963314640552008) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140411) (lf 6051171644292049518604) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1035923583082487970) (lf 900814494413422636) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 126457663258823) (lf 6641611579735509680158) (lf 126457663258823) (lf 126457663258823)) (node (lf 17114587343) (lf 1107974028146950152) (lf 17114587343) (lf 17114587343)) (node (lf 3211529) (lf 7305604285601620901902) (lf 3211529) (lf 3211529)))) (node (node (node (lf 6346382602072256233604) (lf 3260741) (lf 7453376403172240179226) (lf 6346382602072256233604)) (node (lf 16174686381) (lf 1144034163059310682) (lf 16174686381) (lf 16174686381)) (node (lf 5436465227) (lf 7896044227642150830124) (lf 5436465227) (lf 5436465227)) (node (lf 1639378441399271468) (lf 1157533966891794468) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 116560313417860) (lf 3178869) (lf 9076861025044543668262) (lf 116560313417860)) (node (lf 4228341811) (lf 8043699229632225706000) (lf 4228341811) (lf 4228341811)) (node (lf 1745093) (lf 9371846808334429126708) (lf 1745093) (lf 1745093)) (node (lf 69827109511223) (lf 9224002615577585745928) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86441664369572614550798350) (lf 774708756574732316) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056825) (lf 7527046286976412385308) (lf 1056825) (lf 1056825)) (node (lf 14967070875) (lf 9372026965513663807564) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658419804) (lf 9002704739286475030540) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101716168319113) (lf 954858789453594670) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564270279) (lf 8043618172535514284062) (lf 14564270279) (lf 14564270279)) (node (lf 1826977) (lf 891789696731193356) (lf 1826977) (lf 1826977)) (node (lf 3522833) (lf 7231871352502177021966) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 13221798021) (lf 3195173) (lf 7453376396575170412558) (lf 13221798021)) (node (lf 97318390243469) (lf 918834390481076278) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314800843) (lf 9150566932148176764958) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007269) (lf 141296774037518) (lf 2007269) (lf 2007269))) (node (node (lf 96217938911371) (lf 3457357) (lf 882795691481907236) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 7895909104260166680592) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999913480378695822) (lf 9298140892434703007788) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 201219084517454) (lf 141300398063666) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 2080612379) (lf 3416479) (lf 1108015258624950322) (lf 2080612379)) (node (lf 8389107771) (lf 8043492068447412797464) (lf 8389107771) (lf 8389107771)) (node (lf 1827031) (lf 9372080996614564446262) (lf 1827031) (lf 1827031)) (node (lf 66528305946681) (lf 6125057697579801018376) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1319057) (lf 900809546275553310) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 8043699236229295472668) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853197) (lf 9372081014206750490710) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634616894) (lf 909804095509250060) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 900812294652502148) (lf 3260715) (lf 7231862351899992031258) (lf 900812294652502148)) (node (lf 385063) (lf 927851485340483656) (lf 385063) (lf 385063)) (node (lf 44535388872717) (lf 8855337967672552390696) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175128745) (lf 747682209196195866) (lf 16175128745) (lf 16175128745))) (node (node (lf 82209907429036952849072136) (lf 3440993) (lf 9224263839749136498724) (lf 82209907429036952849072136)) (node (lf 16577388711) (lf 7379454313390888255504) (lf 16577388711) (lf 16577388711)) (node (lf 14027448465) (lf 8855274920576303972398) (lf 14027448465) (lf 14027448465)) (node (lf 7852679219) (lf 1157554859760517188) (lf 7852679219) (lf 7852679219))) (node (node (lf 102815008776331) (lf 783715955024183312) (lf 9076897070334237114436) (lf 102815008776331)) (node (lf 16980091037) (lf 9371846792941266337816) (lf 16980091037) (lf 16980091037)) (node (lf 8120901705) (lf 9298239979323086733370) (lf 8120901705) (lf 8120901705)) (node (lf 68727732068443) (lf 1098953083654127624) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 8412526037914533249156) (lf 918826693899681832) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276964839556) (lf 6420223629252828135454) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8523604055) (lf 725157614459142152) (lf 8523604055) (lf 8523604055)) (node (lf 2105585) (lf 9002920912068589207564) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1207006484530167821) (lf 3506491) (lf 891797393312727066) (lf 1207006484530167821)) (node (lf 3288703017) (lf 963886879429279828) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629957) (lf 7527055302971760164908) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846266603) (lf 1107974029354909722) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295474329) (lf 3211631) (lf 7453367402570055188518) (lf 14295474329)) (node (lf 16711622839) (lf 7379508356586416799760) (lf 16711622839) (lf 16711622839)) (node (lf 64327672045637) (lf 9150548926545760272430) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028053) (lf 1157562559026380908) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537361549) (lf 810737553325326360) (lf 9224480052113669275756) (lf 10537361549)) (node (lf 12819292335) (lf 8855148809891132719132) (lf 12819292335) (lf 12819292335)) (node (lf 67626072629275) (lf 8855365009061525962828) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578660539) (lf 7305550241306580729868) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 26940786663461) (lf 963864889196724268) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453701) (lf 8043564129339985739806) (lf 44535120453701) (lf 44535120453701)) (node (lf 778329) (lf 1157503178955145228) (lf 778329) (lf 778329)) (node (lf 3244301) (lf 9076491716680959082510) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7527046286980775231620) (lf 3211591) (lf 9224263834251578359834) (lf 7527046286980775231620)) (node (lf 32439284441139) (lf 1135043456478969976) (lf 32439284441139) (lf 32439284441139)) (node (lf 6375989323) (lf 9297996777246626889772) (lf 6375989323) (lf 6375989323)) (node (lf 139104396091597) (lf 1157559255659610148) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14429905055) (lf 3277175) (lf 891820483057057842) (lf 14429905055)) (node (lf 8254873651) (lf 8855391997673941401616) (lf 8254873651) (lf 8254873651)) (node (lf 14832804037) (lf 9298239976024551850036) (lf 14832804037) (lf 14832804037)) (node (lf 69826975031351) (lf 639585917232857096) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14966579355) (lf 900809546141335580) (lf 14966579355) (lf 14966579355)) (node (lf 1564857) (lf 6862972507520915324956) (lf 1564857) (lf 1564857)) (node (lf 14698504347) (lf 8855392031758801862734) (lf 14698504347) (lf 14698504347)) (node (lf 139105067245805) (lf 738667308058443788) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6789194545579406164104) (lf 1116988376039227438) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14564270277) (lf 7600959365160463040542) (lf 14564270277) (lf 14564270277)) (node (lf 1810593) (lf 1157536164304470028) (lf 1810593) (lf 1810593)) (node (lf 3473689) (lf 9002758783581515202574) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 1335435) (lf 3440925) (lf 909805195020877838) (lf 1335435)) (node (lf 19998916654) (lf 900818892459933748) (lf 19998916654) (lf 19998916654)) (node (lf 1663051) (lf 9298077834343338311710) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 1157562552583929868) (lf 1712289) (lf 1712289))) (node (node (lf 43433863553039) (lf 3424585) (lf 9003074042152501477402) (lf 43433863553039)) (node (lf 3959873587) (lf 7822104113566684741648) (lf 3959873587) (lf 3959873587)) (node (lf 114912858300615) (lf 8043699245025388494892) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127393965) (lf 141298384650278) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1253401) (lf 3473785) (lf 1126007667169984562) (lf 1253401)) (node (lf 138001528610971) (lf 9298239956233342550032) (lf 138001528610971) (lf 138001528610971)) (node (lf 65427317907527) (lf 9371783759039157452854) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204444672215) (lf 9002650693891923230728) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14966579343) (lf 981874339434151964) (lf 14966579343) (lf 14966579343)) (node (lf 1548465) (lf 9297942725255005323292) (lf 1548465) (lf 1548465)) (node (lf 6241869909) (lf 9298276019115222040654) (lf 6241869909) (lf 6241869909)) (node (lf 139104664527037) (lf 9224110704167666089996) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 40134926082057) (lf 3162407) (lf 8707773007988211138574) (lf 40134926082057)) (node (lf 130303739076749) (lf 1144014371850010678) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053955576194228362) (lf 9298275992726942973982) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 15906676901) (lf 1157536164438687758) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394321764490) (lf 3490133) (lf 1125990074983792676) (lf 927828394321764490)) (node (lf 16443220149) (lf 6198817656675055681552) (lf 16443220149) (lf 16443220149)) (node (lf 7583965263) (lf 9372080991117006307372) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 111061479538738) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 3359103) (lf 7453376426261984362564) (lf 50031738724379)) (node (lf 8389107757) (lf 6862963498122637312024) (lf 8389107757) (lf 8389107757)) (node (lf 14967038151) (lf 9298077849736501100602) (lf 14967038151) (lf 14967038151)) (node (lf 16712130805) (lf 9224110701968642834440) (lf 16712130805) (lf 16712130805))) (node (node (lf 1315079681447624741) (lf 981874339568369694) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747322053) (lf 8855364982673246896156) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832803997) (lf 9298276037806919712880) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099733975230) (lf 7305793435686459179020) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10403045515) (lf 3506477) (lf 9076536759274302636058) (lf 10403045515)) (node (lf 855780697969049742) (lf 927853684363739212) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724082885) (lf 9371864816135868874792) (lf 114912724082885) (lf 114912724082885)) (node (lf 15369576617) (lf 882794047985975322) (lf 15369576617) (lf 15369576617))) (node (node (lf 114908697059465) (lf 3162467) (lf 9224434976534976888868) (lf 114908697059465)) (node (lf 3825655833) (lf 7379472327789397770256) (lf 3825655833) (lf 3825655833)) (node (lf 14027399313) (lf 9298059828740921819182) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867123) (lf 1157536168196784198) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 981871590655615114) (lf 918823943845543952) (lf 9076707920249398837318) (lf 981871590655615114)) (node (lf 8523341883) (lf 9372026936926361485336) (lf 8523341883) (lf 8523341883)) (node (lf 16711885015) (lf 9371864833728054919240) (lf 16711885015) (lf 16711885015)) (node (lf 69827243499579) (lf 9002920909869565952008) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1324087980348211239) (lf 1116985077504344104) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179225630408775) (lf 6420241643651337650206) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070935) (lf 88519813251080) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 9224434963340837355532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112710479093899) (lf 3473729) (lf 1125984577425653786) (lf 112710479093899)) (node (lf 7583703057) (lf 1144030864524427348) (lf 7583703057) (lf 7583703057)) (node (lf 8117504253868195217548) (lf 9371729710346070769708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 1125984577896005658) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295474309) (lf 3375473) (lf 8707755006783841157158) (lf 14295474309)) (node (lf 16711622825) (lf 8043618164838932889616) (lf 16711622825) (lf 16711622825)) (node (lf 14564368581) (lf 9150666020136072118318) (lf 14564368581) (lf 14564368581)) (node (lf 1135043461982748852) (lf 5239505895649074839560) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 8117414157133615939724) (lf 927831143637172248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325151) (lf 7379454319987958022172) (lf 17114325151) (lf 17114325151)) (node (lf 16846135515) (lf 8855401037858544992332) (lf 16846135515) (lf 16846135515)) (node (lf 9372081034554964132026) (lf 6051225687487578062860) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 101716168335525) (lf 1144008874291871788) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101460473106039078920) (lf 8043591150937750011934) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 729121) (lf 747686058225090572) (lf 729121) (lf 729121)) (node (lf 3293455) (lf 7305649321597894688782) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 11074084997) (lf 3359007) (lf 1125977980355887118) (lf 11074084997)) (node (lf 3020201997) (lf 981883685752750132) (lf 3020201997) (lf 3020201997)) (node (lf 181425459003467) (lf 9298086841542593069086) (lf 181425459003467) (lf 181425459003467)) (node (lf 1925349) (lf 738678859104550926) (lf 1925349) (lf 1925349))) (node (node (lf 1216014783430770703) (lf 3195211) (lf 9224470999834437779482) (lf 1216014783430770703)) (node (lf 11289920815357227335731) (lf 6420169578360718196752) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 113813078204559) (lf 9371864818334892130348) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368015970476) (lf 909818394999078950) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1253513) (lf 3219847) (lf 1107994367903711282) (lf 1253513)) (node (lf 1126004373065261210) (lf 5829873772398985314328) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384967) (lf 9371873831031705026614) (lf 14564384967) (lf 14564384967)) (node (lf 140204310192311) (lf 693629112761401352) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270367) (lf 1144003926019784732) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 7379535384781250838556) (lf 1515681) (lf 1515681)) (node (lf 6241820749) (lf 9298239993616737894484) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513899808129212) (lf 7453232280287582666764) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 92919001391241) (lf 3326247) (lf 9003074035555431710734) (lf 92919001391241)) (node (lf 1062946280693858444) (lf 954865386523361338) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388921925) (lf 7822203205952626606120) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023655) (lf 1098956383061966862) (lf 2023655) (lf 2023655))) (node (node (lf 1187857) (lf 3359067) (lf 9002893903664964468772) (lf 1187857)) (node (lf 31339772796967) (lf 7526983229984559317008) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436448785) (lf 7896026214343152943150) (lf 5436448785) (lf 5436448785)) (node (lf 16175177937) (lf 141303619682354) (lf 16175177937) (lf 16175177937))) (node (node (lf 6107389979) (lf 3506559) (lf 8707773037675025088580) (lf 6107389979)) (node (lf 12685107357) (lf 7379517368183718068248) (lf 12685107357) (lf 12685107357)) (node (lf 5973401685) (lf 9298086856935755857978) (lf 5973401685) (lf 5973401685)) (node (lf 16712114393) (lf 9002758780282980319240) (lf 16712114393) (lf 16712114393))) (node (node (lf 99517413531813) (lf 1144003926154002462) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 9150566931048665137180) (lf 117111747289221) (lf 117111747289221)) (node (lf 9298154428528259072156) (lf 88520082333708) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1056895) (lf 9224254819355742208012) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1155085) (lf 3309875) (lf 7305658335394219212826) (lf 1155085)) (node (lf 855780697969049742) (lf 1144026466477916236) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130305886871749) (lf 8855392010868080934952) (lf 130305886871749) (lf 130305886871749)) (node (lf 16711753897) (lf 909815645750247450) (lf 16711753897) (lf 16711753897))) (node (node (lf 7674566190327676371080) (lf 3309923) (lf 891803990382493734) (lf 7674566190327676371080)) (node (lf 8120639541) (lf 9297933711458680799248) (lf 8120639541) (lf 8120639541)) (node (lf 14631485652) (lf 7896134300734210031662) (lf 14631485652) (lf 14631485652)) (node (lf 68727597867093) (lf 1157562556476244038) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1286173) (lf 1080953530431176720) (lf 9224471024023693590598) (lf 1286173)) (node (lf 4228243487) (lf 6641539521041959993372) (lf 4228243487) (lf 4228243487)) (node (lf 14564368537) (lf 9298122893429356281928) (lf 14564368537) (lf 14564368537)) (node (lf 13946306040905085960250) (lf 9224470989938833129480) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 100617059377319) (lf 810742501865848876) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486189767) (lf 8855211861385427648542) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967038159) (lf 1157536164036034568) (lf 14967038159) (lf 14967038159)) (node (lf 3514795) (lf 6125012664882062114830) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112711552868493) (lf 3178821) (lf 9002893898167406329882) (lf 112711552868493)) (node (lf 16174686383) (lf 1144031964036055126) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898083468) (lf 7527109346167288709164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639378441600868428) (lf 90170758414372) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 116558702772356) (lf 3482023) (lf 8707773021182350671910) (lf 116558702772356)) (node (lf 4094124083) (lf 7822320286348798918672) (lf 4094124083) (lf 4094124083)) (node (lf 16443482325) (lf 9372080992216517935150) (lf 16443482325) (lf 16443482325)) (node (lf 2023543) (lf 7453115184498247565320) (lf 2023543) (lf 2023543))) (node (node (lf 52231030431771) (lf 1144003925751349272) (lf 52231030431771) (lf 52231030431771)) (node (lf 499769) (lf 9297915703657241051164) (lf 499769) (lf 499769)) (node (lf 138003542139035) (lf 9371927886321861476428) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084845) (lf 7305604284502109274124) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416524455) (lf 900815593925050414) (lf 12416524455) (lf 12416524455)) (node (lf 110514274869385) (lf 9371765731446508404766) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827033) (lf 76974471397388) (lf 1827033) (lf 1827033)) (node (lf 3440913) (lf 9076536752677232869390) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 13221601413) (lf 3490079) (lf 9002893891570336563214) (lf 13221601413)) (node (lf 59927477723173) (lf 1144013272338382900) (lf 59927477723173) (lf 59927477723173)) (node (lf 113813212455051) (lf 9371900839435329765406) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925283) (lf 1157516373229092878) (lf 1925283) (lf 1925283))) (node (node (lf 96217938927759) (lf 3375437) (lf 7305658340891777351716) (lf 96217938927759)) (node (lf 64325524299827) (lf 7526974222785304559632) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191291231262545068174) (lf 9298086849239174463532) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523751471) (lf 1157560355305472038) (lf 8523751471) (lf 8523751471))) (node (node (lf 14564139161) (lf 3342715) (lf 1107996566926999602) (lf 14564139161)) (node (lf 4094124085) (lf 6420178589958019465240) (lf 4094124085) (lf 4094124085)) (node (lf 16577667287) (lf 9371909859828724056118) (lf 16577667287) (lf 16577667287)) (node (lf 1117028512710705334) (lf 9002704737087451774984) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1319071) (lf 810737553727979550) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 7896107269240841109532) (lf 2105505) (lf 2105505)) (node (lf 6241755165) (lf 9298239994716249522262) (lf 6241755165) (lf 6241755165)) (node (lf 8523833439) (lf 9224119711366920847372) (lf 8523833439) (lf 8523833439)))) (node (node (node (lf 756688309946753156) (lf 3162411) (lf 9224480000436622770190) (lf 756688309946753156)) (node (lf 1433647) (lf 1116994973108994106) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 9371765736944066543656) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 738678859909857306) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854089) (lf 3318163) (lf 8707755005684329529380) (lf 26939175854089)) (node (lf 16577405111) (lf 9297870661063897497616) (lf 16577405111) (lf 16577405111)) (node (lf 14027448525) (lf 7527109347266800336942) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011597390000) (lf 141304022384690) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 102814874558603) (lf 734173610343907344) (lf 9003074065242245660740) (lf 102814874558603)) (node (lf 16980091061) (lf 7822320290746845429784) (lf 16980091061) (lf 16980091061)) (node (lf 5973385289) (lf 9150566947541339553850) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979507) (lf 891787497708077064) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 6641602578041397330052) (lf 819747502097350696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 954875284611965060) (lf 9372026939125384740892) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8523604059) (lf 141303619682337) (lf 8523604059) (lf 8523604059)) (node (lf 2105599) (lf 9076689873965052117004) (lf 2105599) (lf 2105599)))) (node (node (node (lf 42334217805837) (lf 3359035) (lf 9076545766473557393434) (lf 42334217805837)) (node (lf 3288719401) (lf 1117005968225271886) (lf 3288719401) (lf 3288719401)) (node (lf 130305886871693) (lf 9372062974519473537064) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117019166727536808) (lf 1098966830100152346) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 417819) (lf 3309933) (lf 1107976775717503014) (lf 417819)) (node (lf 12416639157) (lf 7600842263873569800208) (lf 12416639157) (lf 12416639157)) (node (lf 1786070) (lf 9298086850338686091310) (lf 1786070) (lf 1786070)) (node (lf 13724936103172250681396) (lf 1157562556744679498) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10478164998020239958042) (lf 734173610880778264) (lf 9076897073632771997770) (lf 10478164998020239958042)) (node (lf 12819325103) (lf 7600770212876601507868) (lf 12819325103) (lf 12819325103)) (node (lf 1794139) (lf 9372062992111659581512) (lf 1794139) (lf 1794139)) (node (lf 139105067163867) (lf 6124958620587021942796) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1035927981128999074) (lf 918828892922937388) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 126458200129735) (lf 6862972508620426952734) (lf 126458200129735) (lf 126458200129735)) (node (lf 14966972575) (lf 1157560353292206088) (lf 14966972575) (lf 14966972575)) (node (lf 3293449) (lf 7453178238191565750286) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7526974222789667537028) (lf 3293509) (lf 8707755000186771390490) (lf 7526974222789667537028)) (node (lf 11879653521) (lf 1117024659922944112) (lf 11879653521) (lf 11879653521)) (node (lf 52232104534087) (lf 8043618180232095678508) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104396091627) (lf 909817295487451172) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12282224793) (lf 3277173) (lf 9076897053841562697766) (lf 12282224793)) (node (lf 67624193450035) (lf 9371864802941729341456) (lf 67624193450035) (lf 67624193450035)) (node (lf 2007253) (lf 8855355988668131672116) (lf 2007253) (lf 2007253)) (node (lf 66528440148023) (lf 5682236760618164142088) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10551960982613844549646) (lf 783715955829489692) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1056817) (lf 8043555121041219354652) (lf 1056817) (lf 1056817)) (node (lf 138003676356811) (lf 9298276018015710412876) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672658288700) (lf 9076491715581447454732) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416524453) (lf 963865988708352046) (lf 12416524453) (lf 12416524453)) (node (lf 13490512009) (lf 8855274911780210950174) (lf 13490512009) (lf 13490512009)) (node (lf 1810649) (lf 891801246301208588) (lf 1810649) (lf 1810649)) (node (lf 3375385) (lf 7305658328797149446158) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1122313) (lf 3227941) (lf 8707754993589701623822) (lf 1122313)) (node (lf 130304007577765) (lf 927841589735833654) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410416439435) (lf 9298140884738121613342) (lf 120410416439435) (lf 120410416439435)) (node (lf 1876165) (lf 1157532865903755278) (lf 1876165) (lf 1876165))) (node (node (lf 113810124955787) (lf 3490125) (lf 891802890870865956) (lf 113810124955787)) (node (lf 11363716799950966136882) (lf 8043483056850111528976) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 999912930287337614) (lf 9150666019036560490540) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 201219084517422) (lf 108856349179937) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 32437673631771) (lf 3441021) (lf 1126029657402867762) (lf 32437673631771)) (node (lf 4094074925) (lf 9297870665461944008728) (lf 4094074925) (lf 4094074925)) (node (lf 16577650887) (lf 8043681238323460374586) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515448) (lf 738665109035188232) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1351843) (lf 918823944785068062) (lf 1351843) (lf 1351843)) (node (lf 1459212463857270853) (lf 8855355975473992138780) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353243) (lf 9298239996915272777818) (lf 16980353243) (lf 16980353243)) (node (lf 140204578889951) (lf 1062926485121548300) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 900812294652559497) (lf 3309867) (lf 7305649328194964455450) (lf 900812294652559497)) (node (lf 385039) (lf 963880282359513160) (lf 385039) (lf 385039)) (node (lf 59928551661581) (lf 9298059825442386935848) (lf 59928551661581) (lf 59928551661581)) (node (lf 16711999689) (lf 1157516374034399258) (lf 16711999689) (lf 16711999689))) (node (node (lf 82209907429036952849055752) (lf 3473761) (lf 8707773020082839044132) (lf 82209907429036952849055752)) (node (lf 1107989974287311014) (lf 7600815242275805528080) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14027432137) (lf 9297996778346138517550) (lf 14027432137) (lf 14027432137)) (node (lf 8255365235) (lf 1157559257807093828) (lf 8255365235) (lf 8255365235))) (node (node (lf 120407194820747) (lf 810737552788455440) (lf 9224471022924181962820) (lf 120407194820747)) (node (lf 1564735) (lf 9371864807339775852568) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 9372026955618059157562) (lf 5973286937) (lf 5973286937)) (node (lf 68727732068411) (lf 1107960283043086344) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 8412526040113556504708) (lf 927833893154439208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 7379454321087469649950) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 1157503178686709768) (lf 6376054815) (lf 6376054815)) (node (lf 3187075) (lf 9076707888363561631756) (lf 3187075) (lf 3187075)))) (node (node (node (lf 86321394720907) (lf 3350935) (lf 909811792090644506) (lf 86321394720907)) (node (lf 3288702993) (lf 981901277938794580) (lf 3288702993) (lf 3288702993)) (node (lf 121509793800333) (lf 7600842279266732589100) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 1107970179386490906) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147957893) (lf 3244399) (lf 8707745999584586399782) (lf 12147957893)) (node (lf 12416622761) (lf 7379517363785671557136) (lf 12416622761) (lf 12416622761)) (node (lf 1531274456747122756) (lf 9371909855430677545006) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 139104933028021) (lf 1157560360539963508) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12684861595) (lf 819744752580083736) (lf 9224480056511715786868) (lf 12684861595)) (node (lf 12819292319) (lf 9150296715071022415900) (lf 12819292319) (lf 12819292319)) (node (lf 12765570287955624935450) (lf 9298086866831360507980) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 138004481663163) (lf 7453124193896525578252) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 22542605918217) (lf 981879287706239020) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 8855220868584682405918) (lf 48933166964805) (lf 48933166964805)) (node (lf 778321) (lf 725164211797442572) (lf 778321) (lf 778321)) (node (lf 3293453) (lf 9224065669270903930894) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7527046286980976582788) (lf 3227975) (lf 8707773014585280905242) (lf 7527046286980976582788)) (node (lf 3691421747) (lf 1144050655733727352) (lf 3691421747) (lf 3691421747)) (node (lf 5302214671) (lf 9371783753541599313964) (lf 5302214671) (lf 5302214671)) (node (lf 139104396091565) (lf 1157560355171254308) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12215107736) (lf 3375481) (lf 909834881834975282) (lf 12215107736)) (node (lf 67623924949019) (lf 9298113855443775946768) (lf 67623924949019) (lf 67623924949019)) (node (lf 16443482325) (lf 9372026952319524274228) (lf 16443482325) (lf 16443482325)) (node (lf 13798732086666477846582) (lf 7231763262812585050120) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 105014032031887) (lf 918823944650850332) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564849) (lf 7379481341585722294300) (lf 1564849) (lf 1564849)) (node (lf 16846119067) (lf 9298140911126400680014) (lf 16846119067) (lf 16846119067)) (node (lf 139105067245789) (lf 7231862344203410636812) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959808045) (lf 1135002774548742190) (lf 3959808045) (lf 3959808045)) (node (lf 13490495625) (lf 8043681222930297585694) (lf 13490495625) (lf 13490495625)) (node (lf 1777873) (lf 1157554856002420748) (lf 1777873) (lf 1777873)) (node (lf 3490073) (lf 9076545759876487626766) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 10872766596) (lf 3473693) (lf 1062927584633176078) (lf 10872766596)) (node (lf 1417261) (lf 918833290969448500) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 9371864810638310735902) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 725164211931660302) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863667727) (lf 3457353) (lf 9076861018447473901594) (lf 43433863667727)) (node (lf 63225878470707) (lf 7895891089861657165840) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858300559) (lf 8855355984270085161004) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007368016167116) (lf 882796797234806822) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1261056277933719577) (lf 3506553) (lf 909835981346619442) (lf 1261056277933719577)) (node (lf 104466222637210) (lf 9372026932528314974224) (lf 104466222637210) (lf 104466222637210)) (node (lf 1540282755513507910) (lf 9371846809433940754486) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 140204444672183) (lf 9224011622776840503304) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 122608365592719) (lf 1080953531236483100) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548449) (lf 9371729701549977747484) (lf 1548449) (lf 1548449)) (node (lf 6241869901) (lf 9372062995410194464846) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513900345131228) (lf 747674507313201164) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1188989886728896521) (lf 3211559) (lf 9002920913168100835342) (lf 1188989886728896521)) (node (lf 130304812884109) (lf 900822190994817082) (lf 130304812884109) (lf 130304812884109)) (node (lf 1053962173263995018) (lf 9372062969021915398174) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16443547845) (lf 1062938032275816462) (lf 16443547845) (lf 16443547845))) (node (node (lf 927837190414786698) (lf 3539285) (lf 7305793448880598712356) (lf 927837190414786698)) (node (lf 16443154597) (lf 6346391609265000529936) (lf 16443154597) (lf 16443154597)) (node (lf 5436465169) (lf 9371756733043346669614) (lf 5436465169) (lf 5436465169)) (node (lf 7584194641) (lf 141300800766002) (lf 7584194641) (lf 7584194641))) (node (node (lf 3959676955) (lf 3383707) (lf 8707755023276515573828) (lf 3959676955)) (node (lf 8389107741) (lf 7895981166252251250712) (lf 8389107741) (lf 8389107741)) (node (lf 16577716439) (lf 9371864826031473524794) (lf 16577716439) (lf 16577716439)) (node (lf 136905775554777) (lf 747672308289945608) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 160531650773029) (lf 1080953531370700830) (lf 160531650773029) (lf 160531650773029)) (node (lf 125907840344261) (lf 8855392004271011168284) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353229) (lf 9372063014101892137072) (lf 16980353229) (lf 16980353229)) (node (lf 1153061709118423230) (lf 7453367388276404027404) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13624270987) (lf 3162419) (lf 9224110711864247484442) (lf 13624270987)) (node (lf 104465417232550) (lf 963882481382768716) (lf 104465417232550) (lf 104465417232550)) (node (lf 130306155323595) (lf 7822347321140702724136) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712081609) (lf 1157532866709061658) (lf 16712081609) (lf 16712081609))) (node (node (lf 114908697043081) (lf 3195235) (lf 9076897052742051069988) (lf 114908697043081)) (node (lf 8120639543) (lf 7527046280379342618640) (lf 8120639543) (lf 8120639543)) (node (lf 16174948497) (lf 9371846805035894243374) (lf 16174948497) (lf 16174948497)) (node (lf 66528306159701) (lf 1157554859894734918) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 981886983952629915) (lf 927831143100301328) (lf 9224281872839343685702) (lf 981886983952629915)) (node (lf 4228309039) (lf 9372062965723380514840) (lf 4228309039) (lf 4228309039)) (node (lf 14564384921) (lf 9298086864632337252424) (lf 14564384921) (lf 14564384921)) (node (lf 67627683373115) (lf 9076707886164538376200) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 161631296618535) (lf 1134999476013858856) (lf 161631296618535) (lf 161631296618535)) (node (lf 179226167279687) (lf 6862963501421172195358) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070927) (lf 1157532865501102088) (lf 14967070927) (lf 14967070927)) (node (lf 3416479) (lf 9224470992137856385036) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112711552835723) (lf 3506497) (lf 7305793443383040573466) (lf 112711552835723)) (node (lf 11879702701) (lf 1080981569252753494) (lf 11879702701) (lf 11879702701)) (node (lf 8707800064226900869260) (lf 6862999537914772619308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930605) (lf 1157562553523453978) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295670941) (lf 3408241) (lf 9002902911963730853926) (lf 14295670941)) (node (lf 16711622809) (lf 9297996761853464100880) (lf 16711622809) (lf 16711622809)) (node (lf 16443449557) (lf 9298239972726016966702) (lf 16443449557) (lf 16443449557)) (node (lf 1135043461982617780) (lf 5682227753418909384712) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1302559) (lf 954852741401444376) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 7600815248872875294748) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853147) (lf 9298122895628379537484) (lf 14832853147) (lf 14832853147)) (node (lf 1135045110511911098) (lf 6125012663782550487052) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 92919941079177) (lf 810743601377476654) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 7379517371482252951582) (lf 114912455614661) (lf 114912455614661)) (node (lf 663585) (lf 1157516373094875148) (lf 663585) (lf 663585)) (node (lf 3326223) (lf 7453223274187839537166) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 13221568645) (lf 3408159) (lf 7305793436785970806798) (lf 13221568645)) (node (lf 7315234853) (lf 1080962877555081268) (lf 7315234853) (lf 7315234853)) (node (lf 181425459019851) (lf 9371873817837565493278) (lf 181425459019851) (lf 181425459019851)) (node (lf 1876131) (lf 738668412871671822) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365067) (lf 3244363) (lf 9224480007033692536858) (lf 87420906365067)) (node (lf 1482805) (lf 6715317483540607893520) (lf 1482805) (lf 1482805)) (node (lf 122609439694991) (lf 8043708252224643252268) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298226494919463764140) (lf 1157536166049300518) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1515673) (lf 3244411) (lf 1126008766681628722) (lf 1515673)) (node (lf 137451571470490) (lf 7379400274593406222360) (lf 137451571470490) (lf 137451571470490)) (node (lf 16577667287) (lf 8855392018564662329398) (lf 16577667287) (lf 16577667287)) (node (lf 1144050661371723990) (lf 7305604282303086018568) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 270365) (lf 756694358199435294) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 8043618171436002656284) (lf 2105529) (lf 2105529)) (node (lf 8389369941) (lf 9372026969911710318676) (lf 8389369941) (lf 8389369941)) (node (lf 9445872510601273245884) (lf 8707610877302113878028) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 110511187435657) (lf 3424553) (lf 9076861011850404134926) (lf 110511187435657)) (node (lf 1062952877965025420) (lf 963872585778118714) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 59928820162635) (lf 9297942731852075089960) (lf 59928820162635) (lf 59928820162635)) (node (lf 1892551) (lf 1157559254183215118) (lf 1892551) (lf 1892551))) (node (node (lf 9346855575561) (lf 3391835) (lf 9076680879959936892964) (lf 9346855575561)) (node (lf 34638307680295) (lf 7600770206279531741200) (lf 34638307680295) (lf 34638307680295)) (node (lf 7583965257) (lf 8855256906177794457646) (lf 7583965257) (lf 7583965257)) (node (lf 16175177905) (lf 135250735710258) (lf 16175177905) (lf 16175177905))) (node (node (lf 87421711769739) (lf 3539327) (lf 9002920942854914785348) (lf 87421711769739)) (node (lf 16980091067) (lf 9371765728147973521432) (lf 16980091067) (lf 16980091067)) (node (lf 5973401673) (lf 9371873833230728282170) (lf 5973401673) (lf 5973401673)) (node (lf 136905641107641) (lf 9076545756577952743432) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 125905692598437) (lf 774711505823563816) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311429) (lf 9298140883638609985564) (lf 125907840311429) (lf 125907840311429)) (node (lf 1826911) (lf 141296773898254) (lf 1826911) (lf 1826911)) (node (lf 1056893) (lf 7453376395475658784780) (lf 1056893) (lf 1056893)))) (node (node (node (lf 24740957921293) (lf 3326259) (lf 7453232287984164061210) (lf 24740957921293)) (node (lf 104465350049934) (lf 963883580894396494) (lf 104465350049934) (lf 104465350049934)) (node (lf 112713566560397) (lf 9298113868637915480104) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664420122824) (lf 1157536165243994138) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 7674638256168252850316) (lf 3342691) (lf 909818389160411174) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 9371720687753653223440) (lf 3825541145) (lf 3825541145)) (node (lf 14631485652) (lf 8043708253324154880046) (lf 14631485652) (lf 14631485652)) (node (lf 68727597867061) (lf 1157554860163170378) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 33537051025421) (lf 1134996725959720976) (lf 9224480031222948347974) (lf 33537051025421)) (node (lf 8523341871) (lf 6862900449926877265948) (lf 8523341871) (lf 8523341871)) (node (lf 16711885001) (lf 9150666034429723279432) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140459) (lf 9224479997138087886856) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 127005875364007) (lf 819749701120606252) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 9297933719155262193694) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587351) (lf 1157554855733985288) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 693632411296284686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552835717) (lf 3195205) (lf 9076680874462378754074) (lf 112711552835717)) (node (lf 11879686313) (lf 1080983768276009050) (lf 11879686313) (lf 11879686313)) (node (lf 1695823) (lf 7600896322462261133356) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868396) (lf 882795697723179044) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 116560313417880) (lf 3506545) (lf 9002920926362240368678) (lf 116560313417880)) (node (lf 4094124059) (lf 8043681215233716191248) (lf 4094124059) (lf 4094124059)) (node (lf 1810645) (lf 9371765743541136310324) (lf 1810645) (lf 1810645)) (node (lf 69827109511283) (lf 8707493781512778776584) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10551960966121102983182) (lf 734173611149213724) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 499745) (lf 6862963500321660567580) (lf 499745) (lf 499745)) (node (lf 14967070923) (lf 9150666036628746534988) (lf 14967070923) (lf 14967070923)) (node (lf 68727732084797) (lf 7453178237092054122508) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11342766217) (lf 918829992434565166) (lf 11342766217) (lf 11342766217)) (node (lf 14027399367) (lf 7379535385880762466334) (lf 14027399367) (lf 14027399367)) (node (lf 1827025) (lf 882794047046451212) (lf 1827025) (lf 1827025)) (node (lf 3457297) (lf 9224110705267177717774) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1351813) (lf 3522847) (lf 9076680867865308987406) (lf 1351813)) (node (lf 59926403915789) (lf 837769597188259894) (lf 59926403915789) (lf 59926403915789)) (node (lf 129207314784459) (lf 8043744273325080887326) (lf 129207314784459) (lf 129207314784459)) (node (lf 128658297356450) (lf 88520215904270) (lf 128658297356450) (lf 128658297356450))) (node (node (lf 113810124972175) (lf 3391821) (lf 7453232293481722200100) (lf 113810124972175)) (node (lf 64324987412517) (lf 7600761199080276983824) (lf 64324987412517) (lf 64324987412517)) (node (lf 936862535504150670) (lf 9371873825534146887724) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7583948847) (lf 1157562554328760358) (lf 7583948847) (lf 7583948847))) (node (node (lf 14563877001) (lf 3375485) (lf 1126010965704917042) (lf 14563877001)) (node (lf 4094124077) (lf 7379409281792660979736) (lf 4094124077) (lf 4094124077)) (node (lf 14967038151) (lf 9372026953419035902006) (lf 14967038151) (lf 14967038151)) (node (lf 1144050110474928310) (lf 9076491713382424199176) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1319069) (lf 819744752982736926) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 8043681221830785957916) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369885) (lf 9372026971011221946454) (lf 8389369885) (lf 8389369885)) (node (lf 8523833407) (lf 882782497342373900) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 900803498022609028) (lf 3195179) (lf 6125057707475405668378) (lf 900803498022609028)) (node (lf 3288719399) (lf 1135009371618508858) (lf 3288719399) (lf 3288719399)) (node (lf 59929625469003) (lf 8043618178033072422952) (lf 59929625469003) (lf 59929625469003)) (node (lf 15503777959) (lf 747682203089248282) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 3375457) (lf 9002902910864219226148) (lf 44531361898505)) (node (lf 12819292327) (lf 9371657637358869921808) (lf 12819292327) (lf 12819292327)) (node (lf 14027448521) (lf 7600896323561772761134) (lf 14027448521) (lf 14027448521)) (node (lf 7986913395) (lf 1157533969039278148) (lf 7986913395) (lf 7986913395))) (node (node (lf 120407060603019) (lf 756694357259911184) (lf 9076861041537218084932) (lf 120407060603019)) (node (lf 12684992669) (lf 8043681219631762702360) (lf 12684992669) (lf 12684992669)) (node (lf 8120901717) (lf 9298140900131284402234) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979483) (lf 909801896485994504) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8412526040113757855906) (lf 837761900606865448) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026932878649892996) (lf 9372062967922403770396) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6376087583) (lf 725156514947497992) (lf 6376087583) (lf 6376087583)) (node (lf 2105597) (lf 9224263826554996965388) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1206988891270283277) (lf 3391803) (lf 9224119719063502241818) (lf 1206988891270283277)) (node (lf 3288719377) (lf 1135020366734786638) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323589) (lf 9372080988917983051816) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117024664419893416) (lf 1157559254988521498) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 10537345157) (lf 3342701) (lf 1125991174495420454) (lf 10537345157)) (node (lf 12416639145) (lf 8043564121643404345360) (lf 12416639145) (lf 12416639145)) (node (lf 1744981) (lf 9371873826633658515502) (lf 1744981) (lf 1744981)) (node (lf 13724918087124272185396) (lf 1157559260491448428) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 85837127663781805736280076) (lf 756694357796782104) (lf 9224471026222716846154) (lf 85837127663781805736280076)) (node (lf 12819325087) (lf 7822131141761518780444) (lf 12819325087) (lf 12819325087)) (node (lf 67626206978123) (lf 9372081006510169096264) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067032763) (lf 639588116256112652) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1035927981531652258) (lf 927836092177694764) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 126458200178887) (lf 7379481342685233922078) (lf 126458200178887) (lf 126458200178887)) (node (lf 17114587295) (lf 1125988426656464904) (lf 17114587295) (lf 17114587295)) (node (lf 3326217) (lf 8707556835206096961550) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7527046280383705464964) (lf 3342661) (lf 9002902905366661087258) (lf 7527046280383705464964)) (node (lf 16174686377) (lf 1135039058432458864) (lf 16174686377) (lf 16174686377)) (node (lf 5302214727) (lf 8855274919476792344620) (lf 5302214727) (lf 5302214727)) (node (lf 132507057873069) (lf 1157536165915082788) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14429708441) (lf 3211639) (lf 9224471006431507546150) (lf 14429708441)) (node (lf 4228341787) (lf 8043708236831480463376) (lf 4228341787) (lf 4228341787)) (node (lf 14564368581) (lf 9371864822732938641460) (lf 14564368581) (lf 14564368581)) (node (lf 69826975260727) (lf 6051171642093026263048) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10671579279) (lf 810737553593761820) (lf 10671579279) (lf 10671579279)) (node (lf 96718788214909369626001440) (lf 9297933718055750565916) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356763) (lf 9372062994310682837068) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672121417788) (lf 9224065668171392303116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11342749833) (lf 981880387217866798) (lf 11342749833) (lf 11342749833)) (node (lf 14027399365) (lf 9297996769550045495326) (lf 14027399365) (lf 14027399365)) (node (lf 1810641) (lf 891789700690919436) (lf 1810641) (lf 1810641)) (node (lf 3408153) (lf 7453232281387094294542) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 22541666230281) (lf 3260709) (lf 9002902898769591320590) (lf 22541666230281)) (node (lf 130304007577741) (lf 981884785264377910) (lf 130304007577741) (lf 130304007577741)) (node (lf 129206509461643) (lf 9371927861033094037534) (lf 129206509461643) (lf 129206509461643)) (node (lf 1876133) (lf 891801246435426318) (lf 1876133) (lf 1876133))) (node (node (lf 113811198697611) (lf 3391829) (lf 909817289648783396) (lf 113811198697611)) (node (lf 11363716799950966136868) (lf 8855139796094808195088) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1712209) (lf 9298239971626505338924) (lf 1712209) (lf 1712209)) (node (lf 201218144714798) (lf 108862456250418) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 50029859676187) (lf 3473789) (lf 1108019656671526962) (lf 50029859676187)) (node (lf 4094074909) (lf 7379454317788934766616) (lf 4094074909) (lf 4094074909)) (node (lf 1761479) (lf 9371846811632964010042) (lf 1761479) (lf 1761479)) (node (lf 113643749955258445950812216) (lf 7453223270889304653832) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1368227) (lf 927831144039825438) (lf 1368227) (lf 1368227)) (node (lf 178125984563269) (lf 9298077833243826683932) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832853149) (lf 9372026973210245202010) (lf 14832853149) (lf 14832853149)) (node (lf 140204578693311) (lf 1098955282677383180) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 9597722763) (lf 3326251) (lf 7453223280784909303834) (lf 9597722763)) (node (lf 3154436111) (lf 1080973872671359048) (lf 3154436111) (lf 3154436111)) (node (lf 100344237589254090412032012) (lf 9371846801737359360040) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16711999657) (lf 88521021210650) (lf 16711999657) (lf 16711999657))) (node (node (lf 79724190736521) (lf 3490145) (lf 9002920925262728740900) (lf 79724190736521)) (node (lf 1515577) (lf 8855193839290336739344) (lf 1515577) (lf 1515577)) (node (lf 16174948557) (lf 9371783754641110941742) (lf 16174948557) (lf 16174948557)) (node (lf 7986896947) (lf 1157560357318737988) (lf 7986896947) (lf 7986896947))) (node (node (lf 120409073901723) (lf 819744752043212816) (lf 9224480030123436720196) (lf 120409073901723)) (node (lf 4228341815) (lf 7896134288639582126104) (lf 4228341815) (lf 4228341815)) (node (lf 8120901657) (lf 9372062984415078187066) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 1125974681821003784) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1368103) (lf 963862690173468712) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 8043537107742221467678) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604047) (lf 725164211529007112) (lf 8523604047) (lf 8523604047)) (node (lf 3219847) (lf 9224281840953506480140) (lf 3219847) (lf 3219847)))) (node (node (node (lf 95117487743115) (lf 3375425) (lf 1062934181702942746) (lf 95117487743115)) (node (lf 7583703085) (lf 1080980469741125716) (lf 7583703085) (lf 7583703085)) (node (lf 130305886822541) (lf 8043564137036567134252) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250187) (lf 1157560354500165658) (lf 16846250187) (lf 16846250187))) (node (node (lf 14295441541) (lf 3285391) (lf 9002893904764476096550) (lf 14295441541)) (node (lf 12416622745) (lf 9371765723749927010320) (lf 12416622745) (lf 12416622745)) (node (lf 1531287651155116117) (lf 8855419035764380090414) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 136905641074869) (lf 1157562559563251828) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 103914386186381) (lf 837759151089598488) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325175) (lf 9297870667660967264284) (lf 17114325175) (lf 17114325175)) (node (lf 12765696389844770185242) (lf 9371873843126332932172) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 1144052860663447770) (lf 8707502790911056789516) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 10920724719606218145800) (lf 1080958479508570156) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 40136939708425) (lf 9150368773764572102686) (lf 40136939708425) (lf 40136939708425)) (node (lf 761945) (lf 1157509776025010188) (lf 761945) (lf 761945)) (node (lf 3326221) (lf 6125057700878335901710) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1171471) (lf 3260743) (lf 9002920919765170602010) (lf 1171471)) (node (lf 3959857203) (lf 1144052854756982908) (lf 3959857203) (lf 3959857203)) (node (lf 6375989319) (lf 7527172396562072010796) (lf 6375989319) (lf 6375989319)) (node (lf 132507057627309) (lf 1125990077601628196) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14362591384) (lf 3408249) (lf 1062957271447273522) (lf 14362591384)) (node (lf 8254873627) (lf 9371900831738748370960) (lf 8254873627) (lf 8254873627)) (node (lf 16443416773) (lf 9372062981116543303732) (lf 16443416773) (lf 16443416773)) (node (lf 13798705064518622036022) (lf 7305550239107557474312) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 122606218076303) (lf 927831143905607708) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564833) (lf 7600842270470639566876) (lf 1564833) (lf 1564833)) (node (lf 138003407790235) (lf 9371927887421373104206) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245757) (lf 7305649320498383061004) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 163831125229612) (lf 1144009973803499566) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027399305) (lf 8855337962174994251806) (lf 14027399305) (lf 14027399305)) (node (lf 2105561) (lf 1157559254048997388) (lf 2105561) (lf 2105561)) (node (lf 3522841) (lf 9224119712466432475150) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p42964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24743bc4843a55a4a74421865b0cba184430687b50f7234643dd87b71a36180c1c483810612341495d86cd1a264abc9398691035a1942957c7b90f76193a94ec60d25394ab6957865d0c1a1eec3dc87b70c0617e41c9838904521a4423292ad256713fc37152ada5664ab2957c65d0f6a2894008918f255d4afe092873f1ccd4ace3da87b91a321edc68d838f07124aca421c0110cb6183402686630f6a1ee468c87bb1a2e1edc68d8a2507120e040d0822518d206f412f83250432210c18487cb1a0a201c95d86cd1a2603840738b2f1716064495ec59702b14aee76f82fb1d594ae676e8ebd1dbe1af495bc39f256b1824436890b11894ace36782a919dd4ac66fe820d1cf14abe3da87bb1a2e180c2f883930702092c24c8cb30d2e3432956cdff0f6a0e4c1c48e7b04520834634430b87120e048c9830aa55708ec74852a988ee3b32953c04502954a96184814aa54705dc0a251bf886a46fa950c435041a02bc56347d192161f428f9c7b70f6a1d7c2be9192905b20b48f983c6a53f0114003529d8f721edc94dc2a70dc94a663da85d30c0d4a5e2cf813702c904ee1ab813b03114a561a382c106ed49be936926ea52709bc0d681faa5234a4418d831716ed4a465b7832517214a3e29887b1058e0d1c37a928d86ee1c849318862a4f312f493c525fa4be0562945c5f109354a261c085f1031104d609a8006a50f18741dd5285808201da92dc5e924b6138a941c7ad0b0a1d14940c5e90f36249445b527f90a20a7a93ec197065a0d4c1cb515f87160dec8af527b8c3e06ea93cc3a5080549de020800687d312dc2e3927107d2181c2088549077549d66f78df1072d49ce1d285a108c949c62cc859b077545b64308376998318248b6820087d312dc1f4860697f72fec042808317ad2fee5fd8081198149be0fd863103ad49b60ce819f03f549ae40483010f9a216a1f4c3e9092949a60208072a4cf1eb43d88b46a4cb1f3c4614c558f5a1ec462a52638f92240292fc5e91006246c45c52398b0a497a0a9d23902a5497e2d8925ea4c3065c2d4807102c9497e29685e924bb137492dc8b924b3246c44f48bf8f9a22fc2f44845864a211292bc5ed092921162c9866b0432110c422889d91822272492c927124949567388e6f072d494e30e83b8a4a314dc271524f8cb61a3a926c26f066206b46f0cde31bc20e5a925c26f066206b41144e7f9cfe3a041cb524982b20a7c402890310a5491e0d6924586620aa2921c6310c2d490630c8616a47f0cc41378396a47b18943158462a477196c30b523990120ddc3e68866a46f169c3c7523585f2432a919c353060d48c60ce82a103ca06ea8ddc40b2376080a3f0c7e1121a2232489c8b51225475e30491d7038d48be04687e310f948b604688290fc723e43f14855924e2152915c7af0b2e0ddc0ac88612453246c401522786ee23ac4768864a44b1ebc3d9866ea44713cc26952219236239a90fc8f9121d48762f488ad124e22da90dc6290c2d486649388a8a42f20d4468c90b11a148568dd840ca42720d43de88d10ce548463de88d10cd9483e15381bca41b1eec3db87b51b121a546c0520b8f6e318c66452098f761edc3da8ced19d2199466552078d7218228c0d1eb0789220645a88808f831f048c0520584720812901d1cd1049480600784f3021a03b28ffc03f23a51f163e2883ea3fb20fc1cf87c510ed47ee20791bb040947e68d783c4a3ef1f1441651f5905a0f248f9c7c5110547c648687e0a3df11e48e051ed8f761ee4327865107b207641e281c723d7220445a882aa3d3005c00351c1a3821822447c8f9111d208e3e28822a3cf0c1c3b051d58f761edc8ea51e5802a113c1dd51e3835647868e68834a3bf03a400351dd80a637f28edc23b0401476630491d7904e243446351d5889a1a1a8cac23f0395464e8ca87b70f6a464c3b04ecb88ee3b2a8e9c015000d46663dc87b52331474600b80f2a39f182c3dd87b90c0617fc31784030cb147364858818a397242c3ec51b7a36e10328e4d16b111d471e3dc87b709ea1b8a425c8df1095471601f80a6a3871bec67551c1919a465e8dc840e98c71eec3db919718c546fe20691bda3520e7a8ddc83d237322d444851b7912218243e188cca33708ec8bd51958f6e1ed432d865f23261d8c8ca85550c22466c72991b7081e22443e1883d22c60be475551b788de11dc76391b58a3e0f5a8d9c477081e46c61e491afa30622328d6c433235710341d191a99116469e485886ca33746540df83810726091c8cd51a58f721ed48d1c51d0e1d468601f80bf014d466e2aa86110c1a08ec8cd87bf104e1eec3dc81c703b219428cfc1d9038d467630185f10a3e13441eb81010206126404e80df000d466e41b888d040210348cbc7bb0f6e19a43358ce6a32b18443dc87b51c9e08ec8cb9195233314843875195a32a3b4a8cbc8c90f8220e410282f91d4d465630486bf1d4d318e631866518c1464e1c08389060d4646004918f807e001a8c6c4330745462e10781aaa3131adc30451878c120f248c2c8c72307243443d51819072080a8bfc60922da08128bec8f9107145ee8b48204a2f31f048bbc8c90c1145d61098439190945ce28f84d4a2e3458c8b7c60922db20e48b5c8f9119145a60e59167906e45964868826a2c708ec10251618476072a8afc19f0489) (ReplayFast.packedGroup 6 0x1b3c677822b10671eec3dc81b3035a1962418c7cf10650f963da87b91a322e2c59782d310621eec68b8bed1a0e14ec25782370f6e346c3d586030bf23b5c3918665120a34243e5888715be0f9468a839908d92b7e3da8b8b165e2fb4683801d00421fec56f4b8b9a1a1ed43dc8d1917da341c29d82370f6e346c3d5839307124b3496280e101b633bc5c58321059a1c8c68988ff04661f1c0d0927ea58b34343da87b91a321edc9628d1aa59b20c468687b50f76345c3dc8d19046e1edc68d8c690cce3b5c962c6cf01c233ba418cd0d0f6a1eec68b87b917da341c25787b71a361eac361861b0dca20c4634825f0cce0c9435588e70f8e24643bc859701ce2e2a418c61b0f721edc3dd8bed0c9e1b9431886590d86343411b87b507260e3c1c49293035a007411988311a2b01343da87bb1a2e1ee468c8bed1a0e14ec25787ab05a61c8c48087c91a2606443f68b8b00d22b7c13280bc9a2701343da87bb1a2e1ee468c8bed1a0e14ec3db8d1b0f56345496d866515be01b46844d0d97da343400c92529a1b1edc3da8d1b0f72346468986cd0f76345c5f68d07046e289430185f91a1a3424231846d00864b9c76b866725ba31a2686c66507363aea61ac01907752fb630192c5003a2fb41cc87b50f76345c61a8d0909561edc68d86650b2628943d58395072634340268443112e1f1c47386ab04ca2b7c8ff80d09a1b1ed461a8d09258a00743018395072634325f6c7b5186a3424962801d0c060e541c98bed1a1b034c96c8ade97db4b1400e85ff0c06100c97587b50f76345c3db8d1b186a342433292c5003a08dc30183950726010401f928901a238a45f68adf010634341e58102986b08dc3da8a250c0617e497287b50f76345c3dc8d19259a30d416882370f6e346c51287ab0c0617e468986cd0a6e163c39188ff0f8e227c976866718d2138c1cc92dea5db1edc3da8d1b0f72346468986cd046e3b5c973c61b25dd4b36966823725ce3b5c30185f90c8a4bbc1d292ed08d94bbe3dc87b70dc54bb611b86030bf20e94231804325d71ed451292e98022001a973c2370f6a1ee468c87b71a36289430185f90d9a344c972c3a508c611b4971c01125c3010c00352cd846e1ed43dd8d170f6e346c51286030bf2199c63492cd25bf118c236804325bb01bc00352db8f6e1ed468d83270b2e1eec68b84b304ca064c3dc8d190f560e5439188ff12021f1c3e488030fda22ec0ab80b90bd204640b5807f25122fb2966c7b50f6e346c96687b91a321eac1cc83a51a261b3429b858f0e4623fc3e3889f09c54b663da87bb1a2e1edc68d8665046e0e4c1c48dfd00a608bc63452cf82ca4b2e0248006a59302f43f687c90ff20422963c065000d4b1611b87b50f76345c3db8d1b0c0617e496586670cca31a468492cd25924b1c236804d00da01c456f8b8b032609942cb8327258a1fac3e3880302b14b363da87bb1a2e1edc68d86651a12199c63482370f723464512839307120b4416982cd186a2cbc67781ad01ba08cc0338006a5931ed43dc8d191a261edc68d86cd2592374430d86e2a5931ed43dc8d191a2614dc3db8d1b0d9a1eac39189010f921fb43dd8d1725961994684866718d208dc30185f925924b141fe846ca58b01340368adf03264b12965c2370f6a1ee468c87bb1a2e1edc68d87ab1b9e0fd41fe92c9259623a43e48901259e4b3468986cd25af14dc39152cd8f6a1ee468c82371b9e4b3c1fa83fd1d763b1c1ec84d7259a14c496ac3c725a70e84968d1a710f14b3e16882d3186a00cc59752cd846e373c1fa83fd0f6a1eec68b92c9259623a43e489010ff236cc3dc8d190f6e346c3d587230d9e33bc0848830a59708dc3da87bb1a2e1eac30185f90be21aac25584a5096634246868adf08da02fc24d52c984c6099461a803115bd4b1e11b87b50f76345c3db8d1b074a342433283fd1b9d4b1625980bc846f186411b52c384ca1aaa960c7f7020d47ce13284b30d55473e19087789a2b0c9c2cb87230ef219e647f85e7923624621e7d16f040508de3da87b91a3208dc61a82d10f6e346c3d592c11a2647cc1e785e70cf120c60708b2e8ff7180c1ca8393258519e63dd87b909e6473c32845e78f6a1eec68b82630f72346416886630f5600740f0882f10621f243e588e90ff61aac2f384af0966042c6838adf005e2cba1e7c7ab0f6e1ed468d87b91a3208dc61a82d1258247cc68987bb1a2e098c33c86870cc6289430185ff0bc214c429d86ab1a2a341c47483a50f92185c41783cf03c2007420152c380da034a960c6cd0a6e163c39184df24b223fa8f9c2370f761edc33c86870d12081c8f952b9a55e0e8a8f9c7b51a261ee468c842b0f6e346c3dd86510c6218b432c83d9074a4b0414786cf0dca3a4c8f992b8a5834b0474491c723e63af47609207118a1ef440c81aaa5830e74957c877104606aa11bd1c7046d4ab690181c8a4e72084659c8b510e908de3da92ad0f761edc33c8689071e49cc3da87b91a32341c29d87bb1a2e12bc3db86631a361eac1c983810d9e0b34391864f0c62240474987c911d21aac11b824719654ab633c87b5144a4a763208616a4e7491c6774d0580fe092a421c90312391ffe3e787fe8cf3183433187b50f7234643db8d1b144a1eac95681a1002e210c67781bd0d9e0c841668679053e342442985930f92)) (q (ReplayFast.packedGroup 6 0x1b3429b84e3113e22843e387c9117224743bc836f064e0c943718474a39308a434444758f563b247688dff08ea102c3ecc88b0f7a1f6402d447588e211d42f4465789ae468c30c86569a9320643de88c5918a182232bc8530f6e1eec346803109ae1ee43da86870c22185432e8d490d9a1b4c67f87bb0f72180c2ff86510c9e492c20180090cae03b403180069a93180c2f884930f6a17fc7648ebd1da20e6c23b8d4908060864749823b23d9468e3118c34a30b00649434d77923a35ce3e488a109bd23de48688f69adb01049444d638f721ed41c78381057a18cc8d14d5f821a0402665c5ff0c06100c3dd87b90f6e186c1f2929b165d2cf63dd87b70f6a2cf46658da89a8b49cc1d046419d563b641c783810c81349e4438ca49a33067431481ba9a2f0f4c008918f0931345675f84331da534363dc87b701b603643734d098f721edc3da8dab0dea366a67bc5e90e46498c45d4ccb8cd23292646cced0d2e3622622c7b70f6a1eec6d48603072a0e4c1c480d304662c2c65280530cd237f259ec7bb0f6a2cf2603c7bb0f7217fc301840307c92e863dd87b907c92cf6332866b19412cbe3dd87b90c0617fc1c9838f03f6100c318864e95eb1ff4083429d8d9e0c8414e872310a2246c47f40318f6a1edc6bc80310d221eec6b98af50cce221c6464af580621a443dc87b51aee1edc6bc838f0712214c1548b2f1dad214e30d91c690830ff41db480587461efe93981a884331eec3dc863103de19420d8c7cf0fe505a61c980310f6a1a443db8d790f7635cc1c48233191a199c95840318f6a29340d88013006205a430f81b883674614304416982d20a9c3da87b91aee1edc6bc82190d9a358c0b481b303621eec6b98031188a098c168804d0d220e4c1c783810e3a1944316824719964aac3b880e7057a2e8411b818f068e48aa10cc71d1a1905a63da80310362004c526927a806306c402681a10f6a1ee46bb87b71af21eec6b987ab0062351429d84af02d232340d68cf70d9e0c84166872311fe1f1c93f416984be199c19282190d5648844204031836201340d087b50f6e35e43dd8d7302d200740188af50326099425980bd0fd61f1c42087bf19ee06b46468667064a08623dfc7b502d200cc59e803115ea1ee46bb87b71af21b3c3df41698362004c3da87b91aee1edc6bc81690d9e1b3467b8d63035a039c3018395072601f403d803f01a105a60d88013009a06843dc87b51aee1edc6bc8603072a0e4c0b48af501a200fc4028ba100f6165c19381ad19ee0b340c79248900b06c400986910f6a29343db8d790f7635cc0348c8d0cce3b5c314920e82d31a443da87b71af21eec6b98169035a323433382a71dad05a63dd87b51ae612cc1328193036201340d087b91aee1edc6bc87ab19ee0c8416687bf167a0a7c42888530f8e1f243f58861100a02e41bb8169257a2e820b4c07f0f721edc3da839502b6036c94486e7180e05a472b47bf8f721ed46bb853f059a1edc6bc83210326068414f88510f8e4b0214dc629054e005c0de41b18d221ee43da8d770f6e35e43dd8d73053633dc3df8d09035a06c46468ba10cce3b5c07386cd1ac534263da861f0d2229341c98389002e08bc0dc47bf8f6a0a6c1538cf683631ed414d8cf70d221edc6bc87bb1ae6180c1ca8393035a06c40fb8c8d01a6196457a471d8c3e1eec3dc863103d21942320cd091d210a6e3dc87b7051e187c37287b50f6e35e43dc8d77059a0c84367828f0c3e068452687ab1a2a0a6c42888530f8e1f2447f891d0e461c742ef853b0eea351435e80170c1206ec32087be9a2b1ee43da8d770f6e35e43678d130f7e182435f91991db9344e1c783810c6218b47498edd1a130af4413c2b1046d1efe46387bf10f6209c46287bd10da1ee43da8d770f6e35e43678db50642187c3dd8d730c060e541c986510c9e07640fb81e907b2034c7498af5038e0724132839f251e3af41e383eb1d912cbe3678cf695bf18248e4840a8d231a4459787b70f761a343dc8d09035a06cc34386110ca11a4659786910f6e1eec3da8a4d0f7235dc6bc8603072a0e4c67b8c690d9e37fc68486250d0e06ec32d865d1dbe2b7c68681e701a6374457a80af253e38ba686c7b507260e041238e930476332a684c7b70f762416482868c9a0f0e7c677d273034d31a63dc87b70c421b925f6c80312361fda597c7b90f6a35dc3db8d7917da1b3c5978cf697db1edc3dd868d009a198c3da8d730f56180c2f8839307021864343865b0cba2fb45d0806915ea064c13284b30d5623bc3e687f1017201fc1258499199602146af4bed8f6a1edc6bc87ab0bf217c41c48381031e165c193877912421f34404815702320c342c08d27024a35b25c5c7cb11d52cbe3da87b71af21ee46bb86cd1ac61eec0738ba1064e198c2cb87ab031e01340ac88090f9a24843bb8691149a1864343865d24ee2b7e39987b50f6e35e42fc85f107120e0418685811a4e1cfc6b646918f6e1eec346801115bd1a36348860d0d192b7e00b890587260e24114488787260e241154659829a081c333804f00fa37f232bc7bb0f721944019864e87cb19643058656846f1ed43dd8d1717da341c25787b91a321edc68d823718d2199c3d5825f0d5623a43e487f917162cbc16981910a76041a11bc7b50f7234645f682370f6e346c1c9838907ca) (q (ReplayFast.packedGroup 6 0x329c122928919d2308c0408b0700c2017c018868d167a2ea47484ca78f6e1ed43dd8da90bf217c41c48381007e01040218e1523260c342c08e33187f34f460ac73f1b3d2ede30e864e97531eec3da8393070201fc11c824519d12d060c892c895eb1fe448187ec8f9b064448387cd15e92bfe6c780e719f924062ad8d9e914b1f3445248758c3e193a3fdc0110f761ed453c8007007e01043fd8bb511d6214c43a48eb8f6e1ed43dd8da90f72369c36686cf1b1e038467e48758f6a1eec1ca928918460e241c08e57023a0c1c69e47fb8f6e1ed43dd8da90f72369c032806300621a344298ca101b619ac6c786cd1dad1f2e3358ed686df1eec3da86030bf20e541c9838908ca10640238049082a367c06781652512360c5838bb51846020c08f8e0a86db23043fe429d84b21aaa06ec23b1d15024e3dd87b90f6e1ed43d586030bfe0e4c1c7838101ba024c20186190c9e0f941b786110c6218b43439293048e1fec43a829d1b4e2c2467f8ceb095e064c13283210d5623ac3e58865252a0af411b429d8bfe180c201863110ea0e041c982470f6a0db429d829d194e23a41ef823b1b8523a611d8e88853b1eac36782cd1a260a7243ac3810726091c3dc87b51aaa33cc66386cf04763a4a436c047000d1c6e0ce800681270064049869189e6494a1b6c3810726091c3da8ec91d161b3c11d8ca68127024c3dc87b506da13cc6c8436d81261eec3da87ab0c0617fc1ca83930f7a21b4348845f24f2034c6c78d8b15fe064c25982650d56239c47488eb0f8e1f243e589190ff22404432887519f20db438d8ba905a60b1c5a080f9046d2ea63da87ab020e2ea238dc7b50f5614fc38d8ba99682036407b80f91752305411b832706920dda1b6c7b50f5621d467c8c3f0ef20db41938723175214fc5db4c3f8f6a1eac2ef85970e462ea41698bb781b22d0243ac6cf059a195c2ef872290db10ac279918490670aec38847c3864e05623dec4f30a02134232bc6cf239d03763dc87b70c424acc66540938f721edc26b86570126037436687bd184e17fc30184030f6a374475e8ec907be1f0c4198c3f0c322cba419c7bb0f7207641f247c38f6a290c3dd87b7002e189400387c310da20cc344486d8f6a0e241c0886c8f7b037436680930cae135c3de486d8cb60c2495d8d1e8f87180c2fc838901e606f4038920f24c11ef63dc87b70c321b8c30c800b08561eec3db86030bf23af476487bd0c22184c344810d000e019c5db47bd84323a4c6da87bb0f72193c32883d903b207dc73d839f10da21d43de87c3104a21e441081c9038e0f1c0d481a704a60c849474d998f721edc613c6210dc50dbe3dd87b90f6e186432786110d11037604980dd06dd301e2f48173108711d445b436f8cae0dbc00588430f6a1ee453e84d70c0617e45dbc465168f17e41ca8389259e03b2472c7f9120622ea1b7c7b50f722d1c3dd865709ae1edc30185ff0bf20e541c98403180e3554421846501a6197458480210c324b9c3448b2f1ba220cc1b748438f721ed453e865700224b1c406c4d701d9037640687b90f6a29f404986570b1e180c2fc839510862edc19388e50da633fc06e80071b32309c0868dc108ca019c0309269007e4a22907c04908c936663dc87b50c0617e41ca8393241e007491584650092366420a80471c16361c0678083161148ae3da87b90f76369c026806700c205646518b09100e097c25980bd0fdf1f2c3f7520f8f6a1ee43dd8da70f56180c2ff85f90be2100c6aa8535095e3704232804d007e497c24a85c11b0d37063dc87b50bfe180c2018d55009236647238e4b07be3702900c7cf116523963dc87b50cae024c4218bb7064e203453e858f09ae1eac30185f90ef224843e6880902b20554026846511ca03740038d9982321ee43da83950832011c6d09289023e309a472c7b90f6e1ed430185ff0dce3af476480f30016100c6e883df1aa9210e3dc87b514fa180c2fc83950712035c003806508ca01240b2480d8f721ed40c78191176e2d1c68680d91b6a0dbe3698cfe8127195c26b87b90f6a180c1ca83930032188c22f83b906de024c0c88193168e2c2401780d281271ee43da836f0cae117c04985db0bc214b429c8d99168e210c08c87b50f721eec6d387ab0c060e541c9810d01f203dc0698237184e2c241a4880c90871ed41b787b9012614b46cc8539168e17842ed87bb1b4e195c22f844d0b1e1eac30185f90be20e541c9838902ca2edc19388430b021ccc3bb89190f8e239c90080d325862c22421c7b90f6a36843da87b90f76369c3d58603072a0e4c08680f901ee034c11b8c2716120d2408f880d84ca1aac0b884dd91ca11d6493880c81271ee43da836f14fa1eec6d38657089a00641cc858f0f56180c2f8920f08ea024c2f444758cae0e6400c844d06de11d422f85f9072a0e242ee884302ca1372421c7b90f6a29f430185f1108636849108c270b82124c6c35221827a001a421c7b90f6a29f430185f10b6616dc6c38c27092a027400344dd8b1e1ee43da87ab0bf217c49108da10b021ccc26e877710862282910c4d70f721ed43d592390b6e366461380f701d9024e25284b31b0e2c2424a8093000d483e2c7925c88eb1ee43da8a7d07120c9c18d8325176e34fc651813524c10dbe26b86230cae117c22683990856163c3dc87b70f56) (ReplayFast.packedGroup 6 0xdac3da87bb0c060e4c1ca87c901a62c1c1b785f9071202c45da81650bfe37440578e2f008a1f1c5a280211aa6200c00c846508da100c32e848d085204cc05248038f6a1eec1ca87c90bf20e240588bb502ca011453c80068f8f1ed43dd80b1176a29e43e3436b8f6a1eec3018393072a1f240698b0706de17e41c480b1176a059453c88531ba237fc0578e2f06d60114629801f168a1f1e06b800686df1ed43dd80b1176a1edc6d487b91b4e1b343678afe86d71ed43dd860307260e543e480d3160e0dac1c485f901622ed4429816514f21edc6d487b91b4e492c67e86cf1ba237fc0578e2f008a001c00b822886d700c43e487bb0f6e1ed4650868d167a477214fc68d167a37f20b4ce4f0872377a074c537031e0b4c0858bed02a9024e3318092816b0e241c982290f761edc018868d167a4ac2058c7b50f761f241c98389016a02c41148ca081631edc3da87bb1b52165c0c780b10f8e200c3d587b91b4e24641b586630cae33f419387790f861b346c780e902d21f2453c8603072a0e4c103804f160e033c003829f07560dba1b5c0b10f8e200c1b588510f6a1eec3e48389072602d41198213194121463da87bb0f920e241c980b504664ac46504169816a1f243dd87b507260e2401881690466328459e87f780aa37f20b4c0b50f6e1eec3e48904816b02c43e3891910061edc3da87bb1b520c9c2cb87ab0fee198c3128777016a1a1c32e87330f6e1ed43dd8da9064e165c0c785f90be20e241c081550612046469e8581182902d63dd87b50f6e36a43dc8da7064e02c43e389190b2e1eac3fb86630ef21b346c78169016a00343e48a79074a1fee1b780068fef05a405887c7113e1edc3da87bb1b52165c3e487b91b4e180c2fc87f708da0e641d28d8f0d9a49423fbc7b50f761edc6d480b10f8e00c44018597031e1f241c983890f8601541178ca082d302d400680b10f8e246444f87b70f6a1eec6d483270b2e1f243dc8da70f56180c2fc8d530a7605a46c786cd0ef2198c3e5846d00620e6c27147cb8c560ee221fc6630c0617e41c98389009208bc2348b3d00610a7e3db87b50f7636a419385970f921eac30185f90be20e241c08045008e11a433186890eee196c2c0830d187d05a605a800d034202c43e388510f6e1ed43dd8da9064e1ee46d3816919fa07dc070803a82d31b3c166829e816b02c43e388030f6e1ed43dd8da90b2e063c3e487b91b4e180c1ca839301a62c1c0b486cf19fa1f0c0278ca1035a2e843da87bb01621f1c21f80b51b1d05a63dd87b501621f1c21f8d8f1232200c3db8da9064e165c3d587790cc61ed43dd860307260e543e480d3160e1edc6d48597031e17e43e1805102d213cc236443f8f6a1eec3018393072a1f240698b071232227c40187b71b520c9c2cb818f0f72369c3d585f90d9a14dc3bc86630f86138c028839908da05a21b5c7b50f761edc6d48369864e165c05940b58e3a1ed43dd860307260e543e480d3160e02c43e3889710061edc6d483270b2e063c2fc85f1016a0e641d2803100a212b40ab8de7087e04648c984051c0a160448040b58c3e1ed43dd860307260e543e480d3160e02c43e3891910061edc6d483270b2e1ee46d387ab0bfe17e4201862f0ca202cc0278051194205a40d6846d19fa198c32b40b3831e0562058c7b50f76063c3dc8da70fee02c45a2853f05a6041a058c7c90f6a1eec3018395072602c4583810d01a502c63da87b90f76369c0588d970a6222e440787b71b52165c0c787c90f5602d41b482c7046e03d40868c230b7a17a40ba80b7016636e205ac8ff0f6a1eec3dc8da70162365c29880b51172218440787b71b520c9c2cb818f0f921eac1c4838106ee23ac086871f0dea08dc07a8c230b7a0d0c2f48d3d060e04645d4816f016e36e205ac3710f6a1ee43dd8da70f5623ac39140b18f6a1eec0588cfd11fe1ee46d387ab01f208dc16388eb01c24b5c6c740b190c2203c3fb87b70f6a1eec6d48327031e1f243dc8da70f56180c1ca8393059a1f2c5a287fb0bb614c46cb80f701f2308c11b834906ee05d403f80cf160e02d43dd87b506d602c40ba80f7184502d63da87bb0f72369c3fd853b1aa614c46cb85db0fee1f2c5a282cd10c2203c3db8da9064e063c3e487ab01ee03e4611823706920ddc0ba8261016a314c0198db8975322e440787b70f6a1eec6d48597031e1f243dc8da70f56180c1ca83930dea08dc07a8c230b7a17a40b7807f0166033c58347fb8f6a1ee43dd8da7059a1edc6d486cf0f5623fc39147cb859a063c29f81068f931edc3da87bb1b521ee46d3804d0ff62d140c8853f05a6332c3da87bb002229e400387b70f6a1eec6d487b91b4e1f2467e86cf00c60194650868d0062214c3e547c98f6a1eec5d48c5300221ed43dd8cf318461ee46d387fb168a0b4c29f819114f21edc6d487ab07120e0408380070ff201043e4830710c634f418d834306ee098412d8b0700be32825d4c7b50f7633cc6118ba90f72369c3fd8b4505a614fc0c887b71b521eac1c78853248e3284192810701fa1fe40e687c919d2218c1a6825306ed344e3dc87b7256533fe1bb810910c633e648187f899e71eec3da8a79194e4ba2665cbb50b2e1f0c5f68106998f218c1bb4ca7872a00fc6b64ba98f761ed453c8011000e1eec3db87b5072a0e4c1c0803f0082)))) (q (q (ReplayFast.packedGroup 6 0x1fc400585f90c0622a414f8465087e011c416429f887e1fc43db87b514fe0e542fc8393071235e4474822f194a0a7c05a8055001a2ee494f816491d31edc3f887bb07260e2434682290c4a1a1c30881f70f721eec32847f18f6e1ed41ca860307260e240698b0b169223a43f8822e91d31ed43db8d79194a014c14f47f18f6a1edc5a48d790c060e4c1ca80d31616064c454843f00fe02c43dd87ab07120e04331868d0c3247cc114868711de1c7432e88c1048e1fc46768ba911d210d45c9c23b1d1d2d263018393072a034c454843f0f6e1eec2fc83890702119423680470cba2d2424680a7048e186438e91c89693198c05887b50f6e180c1c9839501a62c2c2598265032622a421f807f0f5617fc1c08403188a355c8f9871d11de091c4608ced0fe223a406e83df017522a63da87b70bf210fc00c882d008a0e241ca803f02ca2ee430183930f721eec02388a901a62c2c058818f00fe1eac5c3866323e623bc46087f11752013c65280511af21c4c30e85ff0d222d243289279249603ca5c3c6030bf20e4c1c4822f08d20dba5a4c0b10f6a1edc3018393087e006441680470e2617c41c08631048e124c646469180321a42454c61d07fa0f941db864f03ee11a430891c8905b1edc3da8a7f000d1fe641681c88fdb0064003443f999610fc389c7bb0f7218bc1f58bb6887f332c3db87b5072a180c1c9843f161603441fa87f88b6318cc8d2443f8b621fb46d780b10f561c4c454843f18a601343318ba9182a47ca454c4d70fda16c47088e1d0f6e1ed4005801101be03946de8ddb16922ee4010801f009e33bc1d0471390a616c471787ed0f6e1ed43dc8dab071e0e246c986d10552340221fc7b70f6a16c43898c2914fe376c21f8e29000e16c46ed87ed0f6e1ed41ca86030bf20e2445481651c162ee408f80511b4635e420c846491531eec3db86030bf20e4c1c4804910eb08a4232868c8e2716c43f687b70f6a29fc1ca85f107260e241c0818924ee001c6ed812f177208a45c345b199961edc3da8a7f0f720e5430185f107260e043fc83f501a22c2c2d88875031203dc07a8d1b0e2634246ea80af1c06221e008927690eb332c3fc83f5072a1ed43db860307260344585838118520204676824d0f6e1ed461487f91996180c1c9839507ea034458580831b120f2c6cd85bd0f7236ac29887ed07d60e3c2d88103010233b405884b30326214c53f87ab0bf20e240e682a918ae23ac680861910ea037c06d8007110e2ee426a8ca5063e1074027925f08c616546bc48758fda1ed43db88530f7236ac6c986d11cf6068c69345b18f6e1ed43dc8dab169214fc1698ccb0ff20fd43018393072a034458581930c5e0ef42f883810a3e46d40838d9b01fe1fd40c489271152141c2d88da30af612623fec01101e11fe6665862f0a3e0f523f6cccb10ea1fb40828d0d1996214c3db87b50f7236ac3dd83d90e3a18bc30f83eb0ca207643fc8e2f1c3a00a43eb885d10ee0e7c1d0842b0da234040d6851f17262cf434686408ff31eec30f87b9199618bc32883eb0e3a0f643f681050f6e1ed453f8017000e34343018393072a33f40688b0b03420e0405787f9194e30a4122808119d91fe60ec88530f6e1ed43dc8dab071e0e046f88dff00521f5c42e8877073e0e8421586d1053e493468047ed8f6e1ed4686860307260e5467e80d116162d2400f8c5703d21ed43db860307260e5467e80d11616064c3dc8dab0a7e0b4c08387f912061fb43fe88c111de34340108d5714fe005c00380b10966099466587ab0be20e041f586ab087e2ea41268ced187e08fc24c80431bcd343667e8ccb0e3a147c3db87b5071e0e045c98dd51a120af468d443f809a1edc3da8a7f0c0617e4331843f08da2ee40288d7899fb332c1fa8875199533ce021849890eb1eec3dc862f10e9332e1c983810c0617c424d824b187d31162ff860308061eec3dc87b70f6a17e41f28b2f0c3211b46228d78994311dc7104889889e010c03a47f38fe621ac444443f872a17e41c48165087e001a629ce110f6e1ed44438ca5041e38a261fc7b70f6a3624058869719d930564778bb191821fc25d4c265096602e2084c19102112e4e3dc87b50c5a1c3a5c3c04f194913fe27f801907712de60058006968f477c3714b458c362c1e316861695ff180c2f884988f87165c3e188ff0ef12b3e28f80fe853f1eec3db829f006124663138d12920b06748f449018b2e0c9c3bc815511ff2484404c8c1101123ae3dd87b90c5e194244fc3ad08d91fee3fd8bb1172604ac5b047fb8ff62fe408f8d3890c3218417f82f91d69225e0958e668f9f1f3c40b48619cce0bec72148518d2e31921b7c7bb0f6e00c43468b3d06dd200e91386aa8ff7049408e8c1e8f8f1ed43e38b868f930bfc10147c78f6e1ed46768ce3257e32fa3b2c1251ccd0dbe3da8393071237f4117836b86d62a8c02a8ace86d701440298b78826b13fc6cc40e7854e08a2071c3ed006d02c642983890f9217e41ca87b50f7602c45da80e300160dbc0b28a790f6e36a40038135087e4a5c69e8ed71b3e1cfc76f865b0ec9038e1b787c901c61f1c6ff40e386d61f243da87bb01622ed453c87b70f72038c07386e709fe1fea073c7b50f7602c45da87c90bf2038c686836b14f2180c0738b471b3211a2071c7b90f6e038c07286e68f8f) (q (ReplayFast.packedGroup 6 0x326e6c1840a970f02d403f8393072a180c6b68041019e35041c0840504962144308860b0f761edc1c49297028236243448b871b1636446ab8c9b1b3707f439c8cd49b231eec648869518b9362e23e80b49b1335b42aa8041016a184430587bb0f6e0e4c1c48207045e1a1c215840d1b07224445a883d1af308f41004d6d816a214430887b70f6a2e0c3b0875f05d635ae2aa8d6988fa103c44888b5107a356611e820497070e4c03f838104960e241868b8308fa326e11e8cb6970710142fc85f10b020e5403f92890f6e1ed411e847d181e335c66a8ccf112f1ce444b40b5816a21445c18045008e354c74791931935354e30185f11a8718dc2494c9b9706011c01f86030bf20e2402280b510a2393c1ca8165013a1ed42f88381061a160476a87fb09261e4c3198ed2970702d442886110c161eec3db87b5072a180c2fc839307120e0471280430092105420e80cf1bb6059470586870ebe08bc7148e33061a0dbc1098b3d85fe326c39b8c7a90a3180c2f8840502d318bc24940b5816a05a402286110f6e1ed41c4838123ce011c0228e4f0bf20e241ca803f02ca1ed42f8839307020c342c08ed50fee091c04d8d788fef393c76a82ff0bf217c42c087b70fee1e4c76986351d1e08ec65c873719791fde3da80b10f8e1a5c6974169816a184430587bb0f6e1ed41ca86030bf20e4c1c48381049638940218049019e376c0b281690d1238a410987f710a21d7c20c836f1906321a428ce0b0f6a0e241c08e33061a0bfc62c8c7d0d3231ba3fbc7bb0f6a0dac63186990d2a32420b4c0491c160e5494485f90712010c0b286110c161eec3db87b507260e04117868708321d7c719830d0ff61e4c3168e30816b184430587bb0f6e1ed430185f9080a362c3448d6d007e0114234816923261d843af82eb0aaa02d4018840d112222d441e82050d321a546ad40b58bf20e241ca81650c1618443dd87b70d120e4c1c080b5046a091c8fd863708ee37e421c8ec6816b182c30887bb0f6e1a242028851016a1fdc8fd8c630d2637f402a8b828fef1eec34c8695241a2e9433587f6816b182c30887bb0f6e1a2430185f908d20004309839507262e1c59e80b501a63a440f381b890a31eec101883d116a224420788510d261a6463048518f6a214405841698bf20e241ca803f008a059430586110f761edc3448603080a11a400085f107260e04186858102d200c46ac8d430eca1a641238091013618d46a94d438c1618443dd87b70d12180c20285f908d200c46a18d569ab300c43dd8d690d2635620b4c4050bf217c42c087bb0f6a360c0b482ff0ab634a469986931a71354e20285f907120e540b28b870c0611a43db85f107020c342c08d531b1236446b587370e8a34926b5c7bb0f6e35a45cd8d6b0cb22bca6c8cc6d0e8a32126c4c4050bf217c42c0860308d238147338edb22ea084c636812b1791354e20285f90be216041c4839502ca180c23487bb0f6e360c6a9816905fe156c6998b8f1a6e1964572416982d2394a6a9c4050bf217c42c087b7040220e447c88c91936101c6a9855b1b11326e63a87391935360e70284391db535b630887b71b161ed41c983890702092c6c1804123ce362c1c984050702092c6c180411c1617e42f883891ad9360e30586110f761edc3448e29080a180c2fc8d8308d2376c11d82130872316a6c5c6110f6e1ed41c483811b1601048f38d8b007e010470584050bf217c41c483811adb0c342c08e331ada0bfc2ad8d289b17081c308860b0f761edc3da8393071208bc343842b1b1636443b0875f05d615546ccd2150405364602284050c0617e43dd860b0f6e18441c98389045e1a1c232842b040e0e046c88235048e080431b8635107a20e445a88f911222324206840b1b12156c9544d918bf201141c48381061a0e540b287bb0c161edc3088393045e1a1c21582071b2e224445a883d1b21365e20285f90be21604206840b0ecb1d946c9c6990d2e02c23b2c7bb0f8e1a4c65d8b830e8a1d926c8c8610405362e202804b1a8238cc6c5840b1b1f11dc3178e209b17224445a883d04060bec70d4d899cbe462448c8e569b07180c2fc860b0c221eec3db868908d217c46ed8e251c2a38a431b84390932388423b8d3c9af31fec31a87931da535b63da83930702382c71984770ab6388431b8633049a38c43c980b10d2e338a6abce050c22182c3dd87b70c0617e434484691db610e469e4c0f8f761ed46078c0b0d2a2f626a9c55b1bbe1edc30185f908ca391c21a80311a871cdc6ae4d418c221edc3da876102821d7a69ec0310f761edc6ad8c838d26320c3338d5c98ff350c63f86671a81349e31b824695d72fec575410b831e0b3c0854d1f8f66098c3554d1b84e2033a689d1b911c1336e2e487a8996332c48e18cda9a1b131c13c80d09a130cec3c64d01897a166c3034cfd8c1a13fa677c4c5019d332e37085a30f15329e3db82e10dba1cc2652c3270eed323630c85d706ca1ea43d3862d24752106007861d1081314e31183b6988b188c1dd4c3f8a86173425b8606976f0e6c2548442908717a4421817487c314d41cd83e0902f05c42af9201102d2d26299810691d3005c93d4159832601442ca815891cb063c191804f02b122a627a84d2905b0b4c29f87f18bd22394083443f8086108a14fc29f002210fc01f882c853f) (ReplayFast.packedGroup 6 0x335c3798cd29b5f1edc3da85790ebd23ee46f88fa9223237c4884dab800e037c07f4da783b2475a6d1c7bb0f6e33443338cd49b3f0f246cbd183106d364610782029b1f11f42408ec49b171db47644d89886646da6c1cd49035535fe3dd87b70162367439c8d329afb0f2434f8d2f10f9232635c876d0c121d2c90f88c88277243409d4d6da302072a48ac91510f934be47c88dc9033242c40c81a6921f1af43c9890e913f180c2fc889e9a5b1af43c9874c9a5719940184cbba56a0e8a65ac55b238132a62ad840e921f1d348bc890e98c31e4c48ac8f911ba1a8a0b4c169112f1ed430887b710f71d7c3b083890702209e2be83068ecb22041e44169922a05a4032839307021d9431b8633048e225c43d8381071e0af470a8e311c361e4c413489780ca38cc43dc48d19bd1d960b4891507120e04184887b196a18d4630889707260e0412587651c6131860b4891507120e041848cb5112e180c2f8849b1c360bec6564b7b82ee040a43dc62d02d224541c4838106120e4c1238cb510f61d9475882fb16f6355a3b2c7930af61d9243dc3810726091c1c48309122a05a40328c6104761e4c70a8e8519520bec6b6841110f532d671988978af6225a656cd930f761ed469586951a5d24563188cac907f20fc3a6885d122932b63168cac918f231c8c44cad87260e041238389061a05a44308cad1ada2dec11d8d2c995302c414f86110c161eec3db8687006219949554b7b87020e3c15e86110c161eec3db87b5197e32f465d8ca90e6e32e42088687196a19945bd4d6d8f6a355c63087931b2634ba6abc7bb0f6a32dc6a9ccbf0d2632ea465c8cb0c1134b671e80d51d0932b673380d51d692bfe8ec81c882d305a457f8e250c6232b257fc62d15fd33763db87b519ae3354658c7390e6e47ea57fc16915fe32c466e81cf1a5935063c986a29a5b0e241c0830902ee019430980070286349e06b80fc99bb354c0328cde8deb1ee43da86f4996305a457f8cad80ca180c2f883930702091c317849319bd1bd665886f50de61bc465646f58f6a1ee465882370dea337266fc1770155333644686a311b7243446d4c6388de103a630c23b1d29317e8fa81ca95ff0e4c1c08e3315fe38c4125879318be08ec3188e1498bf1ed46c78cd692333b7448c8ebe98bb47640e548cf919e18225ecc8c70c112f1628083c896f73a4476c82b11d552cf635e86c11d612b463a2873f053d225e032887b82ee052a41cc7430e7a0a7a0b4c169107121463e38d7f0e7235f241cc5f90be216041c48381061a20e476a8393070218c4316824710f63b4a41cc62f10a217e42f8858107120e0418686030926225c10287c7107223e44648ad10c112b6623b8ec695a31ed41c983810d7a3b2c31a824719721d0465f489787120e04186839305fe18c431682471cbe21ee3c9876490a30e241c0830d0c22182c3dd87b70726214476d86870d1210ac9308207040220f445a88910816365c69392a890a30e241c0830d10a2081441e88b5112218bc3dd87b70c0617c424992a91a5a34ac332840a90a3399c2fc85f10b0218bc3dc87b50c0617c41c9838109264aa4318862d048e3b8c6698cd7199e1bc4379812b199a32ac07d8bd88cb310ac20643959b261ed490687391afd05a62fc85f10b020e241c0830d0c060e5432c8d9302d21f1e3db87b51a5234bc39b8d2c8cb30bfc11d86311c790e5611d86311d2d0dbe3098006827721ec1e240b585fe3b52032c6110c161eec3db87b5072a180c2fc85f107260e241c08001016a01fc12580650ec21d7c6a0813b06de010c20e8419019e0594343822f0cb10dbe0328d41232621443188e8e80cb0e4c05a807f0702092c42886110c161eec3db86030bf2019402080491bf62bfc11e836f0d1211a4767920904261fda1b7c85100ca012405a823d0726180c02086110c161eec3db85f90712081c11782010d0e20e423288f911920dba3b2c7b5053e338c39f8cbe86df012476a8919240e3b42032c393016a01fc1c0824b0002184430587bb0f6e0e5430185f90be20e2418688970d12019402180cf02ca1d9424d8415083a18dc1b78b3d047a218456847658bf20e241ca804302ca01fc1c98603019e0e04186824b00021eec3db8ad9083208f43b287c70fee2b545bf8cb71b36013c7024ad98bf20e241ca816500fe0e4c30180cf07024a2412587bb0f6e19661b7823d0fee2b646688cd515aa19645bf4ad98d262b640418bdc8fef31843498c5c80cb182c30887bb0f6e225c344838907020c341c980b500fe092c4288e4f15fe3b540258ecf047a1fdc17f8c6300ca32d244bc0b500fe184430587bb0f6e0e4c1c4889715fe010c20a8b7a912f2f141c48381061a0e5405a807f25120e4c12587b70bf2317c02181651aae1f1c3b28c0f19aa333c44b8cb68ecb1f1c3dd87650d26337a6abc23d0169317e1c48381061a0e4c05a807f0496214402580630fed2f16308860b0f761edc2fc85f107260e242c0841900862dee343822e95a332ec5bd8cbd0cb22b425c3cde704263a4259ec39500fe4a2459e823918b6317c5e28c5918c604ac7294b3d8f6e3a5c59e8e3c90a302d403f87b70f6a0e4c1c0840510a2092c6b680411a822e1c6c18d8b047a355c66b8cd50e6e333a6c1cd6d008202d4308860b0f761edc1c98389040e08bc343842b1b16))) (q (ReplayFast.packedGroup 6 0x2d2623c8b48a6371f0440e5319841e47a2986c00307720eec26984d10a864c325a4cb4907894c262199308a62f134c1d985550cb14c562199313a2ee18244478cb326231034987c55526114c362b88d00a61714041e3530989a6135c1d1490b9216135240bc5b7102d4c1e2be84d2a60b102c981c46f23694c0627784d2a5ff13c41dd4bb787b22eda97ec50125d54bee27983baa46b083c8bb917d040615f491a52f991a2231292ec61d077613c492e52f78ed21d9c26984eb09e21e3c1bc87a90b9e135297ac5650ae2181a979c54309a1380e2378e03076d48d691a904aa5e31d9c3c783790f514bbe27584d2a5db13c426852eb8aaa1352060c0c100e507b631881eca5d3084c7bd42b38c1211e43b241ed83da0acc0ea52e7833e221a972c47715bd4b7e25f86b4a5bb193c96dc4b90d694b5e8bb8bd922fa223c46188f70402080c11a82eb03ae0aac38087910d321a5496b840ea5b322041e352d78aaa1d8c3b5866ea59f07ac0e952cd86761d9a0b0c145032e058430352c98e620f92963c61b0c2d4b163f2883ca3d345dc8f488c4a5871f7c43b52c184d6091a95fc7c504014af61f383d2a56718bc1f583d2a54f45dc94dd17d23b54a5e0ee81a6a52b06cc9435293847a3302947c00f24a54a262158439076e00547bc52658c5e4992943c47707914a0e20586970ce149fe40a8376a4f715542075279a2ce0802939d09d0562072a932c3eb07a949860d983c6a4bf49441e490d8a4bb433492390e6a4a310cc56f524d8ca6193c17292498a8a1cc2923c297035548fe30e8616a477043491cc00b007548de15e923185b203fa916d177047245f4100522b84720802913c2ab243707640ea51b188f246c4205521587b20f1a907c04502ee028a182c3030609483626080d0860b0c141cb52098aa603c2903c2a30379117622e83baa40302bc02c51f387be0f1a5dbcbb707a547b615581d6a3d345f48e69198a3cf07640e951dd8fba20f28eac3390f1d474e0eb81d5046a076410091cfa3c2069a8e4c821107a46628e1c433237b46f420551af90e2230c33951a58f8a46660d391898402076411a81d29b7301048e94ca5917e24b2646c62b0775318e10984390ce52ede237840a9693102c1ec842b076d249e0ce921a923701040ad8148921b10e4205490b8aaa318a481c479079124065c588ba91f300bc0684817831a205a0a9c18f02a523d61a29282905b064441647c3831e1f0a074c59101d123ce3da8c8c91db063c48048df80ca47b2469c0491b71042e29c810a87c312a41f048c183222d2245ac58d176d21ae3d78ca48caf1ec432b429d8f660a72049c093053d217616e923e8e471ec439147218f621c820abc18f02ad05560c781548f371eb43cd471f8f621c7a05ec193017902e60c980b88d571ecc35541078322041a3bac7af0ee91de63d787788ee71ebc3b947778f5e1dda405c86b101520564608814909f217442747df90ba1f7a3ebc85d0fad1f7645a87dc8fab22d43ea489b91da226a455c9031155228648188a0910b240c44248af923622ba42bc91b10ad22b649388ac919b237c47a48c391f2234a3edc8f90fb51f4e48687d2917b242c4794609919a18222f4c8c30bd122ee45e85e8917322ec2f448b7917217a2433c8b70bd10dde433837690cb21941bb416f831a05ba0b8c18d02e105ce0c681728177064c05d4175831a05d28c2c4af1a3d336e3da8cda99971edc6654d098f6e342268dc19b1a3533be0cd8cee9113005444447cb80361f2a474c19d11d12ea60c98ba8a3031ecc8f951798a9249e28bac197252d45ae16e92929d971edc91b4e93802e48c2733cd932419034e0cd80d2819b066c06640cb8336032a068c19b01a1033e0cd80ce82cb065c0b246b58f761ad20e8c19f03a1074e0cf81d29cbf19748ea478f8f6e1e3a0eac19f03a9075e0cf81d68f531ed43d447318f721cc20dcc19d037106ee0ce81ba836b06740da41b7833a06da0dec19d037906260ca81888f4f1ed43d347a58f6a1e923d1c7b50f451e363db878c8f171edc3c547898f6e1e223c3c7b70f0d34360cd8d0c9caf0cdc930486383be0ddc431882f920620ba434c3770bd249944344e4b841e38ba42fc3770602215442f4e4790be0dda721c37710d621a266fc1770149237601f80bf00ed12760228cde892f18248b588dc849f12742f78496849309241be824e965f135c1d042198e3a01943dd87b90ca208645974d8b8c32186c6c58ec69c7b14045bd4e31802211b2717cd49034d38763af89138aaa4702448c74d1226224270dcd8f08ee3892708d2d1078d382e8d7840e9c0b4b4c1e24851a5a20e7a3e3c7c715a21edc3da88509c0710ac205439595a20e526ffc177254d37c6057808a9bb7002493b4dd580ca46620d2c2970349374603287b90f6a1c4438782ab0a02317a6e0c08d0fcf21743f34dbda45a072a3f2c8b50fc9355e4308897995a355a0b4c00b03f5019631888970c5e05a411e85f10c0601fc24d83930702091403286110f6e1ed41c78389061237046dc8d8f19ae335465b87390c5a36f47714dc187120e041848169047a17c4301807f09360e4c1228861196e05a46e084811d9937061c48381061a370417f84811c95370611e8393070201fc1228d538f761ed46a94dbd857a32aa6dcc57b085132ae65587b90f6a) (q (ReplayFast.packedGroup 6 0x2e0c0fb91a107fa333c11d81c719ae20ac4128eb71c4239cc65991cd1b1e0e84632937919ba335466986cd1dbd333e30c87bb00ca1ee432786510f8e2e0c30185f11cbe124c8d081411d1611dc70a823d19ba4de474b4b838f761edc30185ff07260e3c20181fb08be089434647c782821eec30c86030be2397c24987b70432117c00a86870776196c70187c71c423b346c7823d19b91f1e30185f1092611dc3e3819f1b711f1e2f8838907024d9418687c7170638ca0a0c7b90f76019430c865103b2193c1ec86030be2397c249839307123b146678141045237ec6c9823d1c4a46848e28dcd015a009c1e28e1b8fae220a6fdc3891cbe333c1c981410452081c76287b90f76019430c864f07b2180c2f8849319ae3a3c10c8e031c360f146cb820099af1ee43dd80650ca20e4c1c781bf11be07ec8d08e1a8283397c6678e771d8a1ee43dd80650c32193c30185f109261edc2ff868d0d12196c76a87f7041a37ec22f821908063a3c8d080090476386c0a047f78f761ed43fb4ccf9d8a1ee43dd80650c3219440ec864f07b21edc30185ff0e3a07dc74784030476071c4158829110245f41e38501199e1a341d284d0999f081c1004cb788561a320a0c7b719aa1ed466b89f107120e0439c8737196e333c1868141000d4dfe31193798f761edc32d86870d1210ac103937904014df66c987bb0f721ed4672869319d54dee8be86c522ed4de63db87b5107a46e420685550ebd4dde39d8741053d31963dc87b703520a3c37248758f761edc30185f907260e2443a47f7a6ea1fdc63253759b261eec3da8c910d2a325a9b9c65d0086115421253718cba01943dd87b707260e24344868708aa08a40ce86169cbf397c32e80650f761ee43db86030bfe0e4c1c486190c9e1a243438651080611540fb8228a6df0834717536da4f2071a72fc6231cbd4b4696883c4a6d7067431286168ab3197421244438b261eac39b8559016212ac22188bf0a7614dc1d04371832622ec45c87ef19f202ec1b88108a6d3059419980f0a6cf16941968164a6cb16642c05363a6b6028404d8424a6c3006c1db535f866e08ba9aec26d0d692e7e602811d173d4d6e1b08188a6b30f64329525da2ee45f44478d2f24b94d5e1ad935585b20af29a9c26b01a54d4623b90faa69f11dc20547c18f8221f29a6c23b23ad497692e8200998308e4660534b810a02ea9a4c213079d4d1e1ab8306a68b14049a1c4d709a14d06280933f8afa135299ed0cb01aa412a99dc55511514cbe2199310a62f0ca4183530d8afa45ca984c33104ce0e5a982c01703714c0e37087668537067414d4da78402081c8cf81b89983369c0dc820719814bde21c84331f2d4b7621c84331f114afe13986b4969345dc304888f11022d2292fc63124bd4ace7e883df1de94a2680083df1df5487690e855ea507081c101527388f2102a932c10d006d497e0f481d2a46b222c8d3918c9cd3004c8c7490b842601621f3d2bf112507ae1f38609196645dc44781eb121639a4205840d08ee155498490a69cd30f9c304888122ee223c0f5890b08664ce485343e7a2ee34bc447917d03d6242c1f3819f1cd20804109923524bb102c334869ea46b11dc23e92349cd30f9c0cf91771186223c0f5890b047a39a4205928308ee084c91a4e69887208f41f3819f0c1222048bb888f03d6242c73452359fca47fc7bf4e699cd247fc99c8f7e9cd34ce47f243e797b245948bb8d2f111e45f40f5890b0cc61bb41f38201040a084c1758e690816103423b847d0aaa3f947bf91ff0c2a4bda734c6690d3e11dc939909487cf18244409177111e07ac485823b267242520f5c1eb07ce18dc8bb888f260a45dc8be82011a5e19a4981869e83d70f9c31b823503ae0aac8bb8bd9111e23dc92e83e70c6e07ac48584331cde39c403e41eba2ee223c734917722fa07ac91a525d881611bc34c83d70a021c020f5c6ed07ce18dc8bb888f046a074c0eb86630c3a0fac93292b3262e132c31b84d309aa139427883cb264218740f592dc87cf45dc44783e7081a15548b943e787ce242c2198e6f1ce218bc03e43e7a2ee223c1f38e699cd2102a1f3d17722fa0f9c91ac2011a5e19a434f8e6988de4aca1f3d1771186223c4858235047608f47ef8e6b1cd20f9c205840d250611bc2aa821309a63de427584e5238a030c99743e79cd239ac21c8f7923fe183c986928909d613941f34e878f8a238a701c19f23fd242e701890b0c624c64485c90b22ee223c10788c322fa080494184330476182444090d9246a11dc26a850124bd242e8bb888f041e230c8be8201250610cc11d890b0c5e3a24743807c9c07380c8bb888f041e230c8be8201118a4734304888124ba18c48bb888f1186182444088c5239a083c8be820123d249761079283087210ac11d925d267311dc20793378aaa135496bc501250d49767c5801524b9380e8bb888f1c05242e31b92d70a02242c1eb4e038c5e006470143e787ce4cba947c3fd251d01f628f91b507aa12dc03e533589ae134a999c0d5213901f61ea84d507e64bd203cc07d000201e2998c4d309a2143497a532fa5ea181c28b84d4a65b1d9c3b0835f19b54cae3b4875f065e1e3a994c00900754c9e0e691d2a64b035487d5323866a1e3a990c2db0e614c7e2aa84d29c0718741f58e0307a54c761ec81d91a0d) (ReplayFast.packedGroup 6 0x319c63b8c7918da31ec36886651dad31ce04980111bc52dbe33486671a4910760498ec71d760f7c6e743b18c1e1354268841d000e0ec45b74c5989ea13425b7c60f09aa10743dc8007082215ec268860d1b5e024c3dd86030bfe17c41c983890702477c6d580170016004406f80e503124d8c11980d3091a100c1868de310c2319c5b78c73164a31dc63c8c6d158631ac62c82cd0a5e0964257805100422d0264ec0930f761ee43db8393071208ac739820f193e4dec64e538381261adc6a94c938f721edc9ba8c93040245f48bb86c51929368e11e8da2a7031ae48bb91b722fa2b44102537ba6f60802710c7b70f6a45dc710917d0aaa080c1758ad10ec64dda9bfc66b04014ac600b823299cb024c3dd87b907260e0412392ab19c939fe0498393071e0e241c08edb041e39fa6f1d2b1041e084c6f1537d8bf20e2401f804502c904d600681349c43233c30487c52372388410053779daa10cc76052e78dc63b428f4c157238b200476fc47502e117a63e785e89cbf38cc8bb4e2f81261af46a9c5b11db132de45e88c498d306b41154c658562317a5a3c2fb040919663db87b50cb121d635c8d528cb31d7c3b0855505d647ea09ac1e70371037600d80068127024c1ec80650f761ee430c864e812703743dd87b707260e241c086590c46024c344868708be08a438e82468127196431187bb00ca1ee432783fd0ca2397c38980dd0f6a0e4c1c0865b048e073438881351da63b543c98092826b1ee403287b50f761964311865101ba0e4c1c08247039a1c441cc813525ce47a209ac7b900ca1ed43dd86590c46194406e83930e260e0412381cd0e22196c09a8edf1dc64aa443a4135826a196248cc87d078921d635b8cb68cb303741c983810c32196410c82468cb321d421587b90f76019430c865101ba4ddc0e6871d1cbe1edc3da86591d7239c48e982070d12196c3888ec118d224648f446598f721eec03286190ca203749bb81cd0e3a076472f87b70f6a2d1c10386890cb61c44717839f10e221dc659917d111e208c63291c50cb24dc67698ed123f31adc30451c59dbe47143044e2f9cbe0e4c1c78389070239dc73f91f91cf92d1e06e823523fa080243ac7b90f76019430c865101ba4ddc0e6871d03b21edc3da868d0d0e081c32d871110ea4df472f8b471da639dc35b8e2e968f037411a8393071e0e241c08201106a47340d38e7f168e39f2634ce5f1d723afc7608b478d6e47a243ac87501ba0e4c1c08619049600fc3db87b926e22d1c634537d80ca474c73d48759cbe21d438e9376a407480c0e34cb781ba08d43dd87b7119e2b7c3e28cb6a6f3188430b43e787ce102a9bbd1a101b94dc61c98381033e091a973c6b912314abe03283930702075412352a5910e1602941d16f03fd47e635e91e892331af448c51e98c12233c8dc87c50cb3037411a87bb0f6e0804102820715a2196434651cf90724ddc8fd51a187260e041234e5fa342397a74dd2471d35468606e806507260e04125848d2369467610682009d5b4abc1cf483f907e081241dc9111075354e3608eac81bb18649b880dc99af16c475f4b83847e071a475c6bb118921ee4ff869313f103763da87b701ba196c43d40dd99ae46745c180dd00ca1eec3dc8393071e3b0476a8e810c3223ac32783f503f6354c75a91a0a38b1adc6a951a180ca074c0ec87bb0f6e182446291e91966473410381a918ca1a3476f842b15be0e8c368937ca33b2e0c06e8065033a189430b865b1d9a233c8fb88eb1d2f1c740ec8e97232f08ec0e34ecd9aa63ad635f8eb49c6745f444782051c43364c2074e03a39e080a3e8c1a710421f4440e4dfb87120e0407d92a4996f32dc10047c78f6e35fc34a87c7197132de1038cb69bf3179c45b4dc9a30230545d44dc389ae338695a83a08f8f1a543e34b838e660e241c083091b92370c7588ed3167a0bec6708b829b9b465c41e4dc98e660e241c0830919ae037403287b50c0617c437687931b9221d46e6919d236a147c51c849916f621826e6c7330bf217c41c78381057a147c26a92e70b013726376838f0702372438e82bc9b930374032819d2339354e2d88ee29707354c5c14dc38b620372670cd931705335e38980dc999f1a4c6734b838c1246e446787c50f761edc56f840f08562b44941868c8fa346e48be840f15a2080a3e3c73919c1105620a800682834ab40d340dd8c321eec03287b90c9e0f6472f86030be2124c3db8393071205043e380dd0e3a08a434687f708561f441cac47707291f46739820d1bf10e568fc840a81bb18643dd80650f72193c72f87c717060ff40a0865103b20f6430185f10926335c06e8ccf04761eec3db8de71b860f1443c887d0fa245f444780270816103c21580530aaa1a1c101865b072a3a5a667c0dd0c321eec03287b90c9e0f6432881d902821f1c72f8b8307fa335c30185f10926237c66e937f1d2d037630c87bb00ca1ee432783d90ca207640a087c71cbe2e0c1fe8cd70c0617c424980dd26fe333a66bc7bb0f6e364c23b8e8b1b9237e40e3882b10521f548dc917d004e0804102820700a61a24206865b15a24aa2650c47d1941334e11e823b1c29333e06e8cdd1d992e0e3dc87bb00ca1864328864f0c0617fc20181f710e91f1e0a087b90f76019430c865103b2193c1ec8e5f0c0617c424987b70f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x2645d48b0898b7183404986950d2632c462d4c79842a07641d886030126187430f8e790c363b5c30780650f761ee42f886c51a9e33940f78d1708391b1636286cf075d310e3dd87b90f6e00c463c8d71188635ba63cc60d01261a54349938118b7196476d4c438d9e1b344024c4180621eec3dc87b71916322464386c50d262b7a5d0c0931cf21ee43db8de31bfa069c21a88211916322465986cd074521d60188c5b0d2a321a1d7cd4903510eae21a8ade874f1eec3dc87b71ae235bc3678cf4873b024c1078ed6842b1eec3dc83e519ba0eac10a8669075e187c1ce84330c3a186c7388ebd074e1b1e35b8cd6874f10cc46788231d350e761ec8cdd0756085433486c7073a0ebc30f83b10f721edc73b861d0c363ae47688c971a5618244678cb310460e840d586d11b0a0f2c26842158d8e0a7c1d5869519ba1aa41ce83af0c3e0ec403287b90f6e1ed43d586030be22e841d38d5d1992310c6ba849907960284168870f1ace301437885310b7606341a88e7d0e42186c47e8909124a390c3cd821510ea31e21d3c3b10126180c2fc83a708c50eae363839d075e01943dd87b90f6e1ed46c083ab0e1e0f2c1f243ab8f6e1eec363839d1b020ebc66e87bb0f6e0eac6b8861d0f6e1ee43dd8da5053e0ec468a83e50de20f2c6ca43ab8762024c30185f907551b1e1ce83af19ba0ec404987bb0f72180c2fc861d08c6310430d83e5193202c42d886c71ade356c1e58d650de23b743b686c508f63b8a363c3b10866345475e87930d6e1b1c9bb4c998cce199430183b10bf2024c2318031192b1a541f34c41875e16c430d83b10c3e39dc30e8eb9075e33743dd87b91da24dc41f28c9719660f6464a866b073d1b2e6e682028d8f1ed43db860d1c3911ee3da87b70c1a1d84175875f0aaa397a1cec61d073911ce1078c86873b180c1d885f90126118c64e83af19ba187c3dd87b90c360f941fa83d90d8e327c30183b10bf2024c231847308f611bc1c9838f07120e041ce92551cf610cc365439d8c060ec42fc809308c61eec1ce8c99188231342198cfa873b02c430183b10bf2024c23187bb0f7233dc2198d6f0d960e7267bc60d00ca1edc3da8ebd0eda3b041eb84cb0ebd326604987bb07260e2467b8d610cd608ac64c4cf78f761ee43d5858f19f610cc6b7936305a214dc6da8cf69b17498c45c4cfb9d7a4d8c36486d30cd6360a363c46f00ca1eec3dc87b7053e1a4c6d28c511ae20f5c21984071ce23af46e38d9d03ba132c7448d8d0d8e4c6264ec46f075e187c1d880650f761ee43db838f0712327414f86931b4a0f4c1ec861d0c363b446958d8d0da20aa467d4d2b87623ae41d784d7074216c46599370993b187466e83b10126180c2fc8463193a327e3498d2a993b0ec430f8e771d72180c2fc809308c60ebc66e87bb0f72186c76883e507b21b2c3358c95192f1adc9c24c95919e231441191a703561b4c1d046cb8f761ee46b7839f0d8a4ad21d7ccdd0c3e024c1d8860d0f6e1ed41c983890456325c3af87610aaa0bac1d78d931922083c64f81ff107a20d48be91b9239a32548bb81ab0d9638ca64ac3890726024c11583b11922083c64f8d9308ee103421986651d6e189c64e8ec8992339dc23b8e72875f187c1c48393012608ac1d886030be2124c66e87bb0f6e17e41d78c951b0219a41d58d5c875f187c1c48393012608ac1d886030be2124c66e85f9239e187c1c48393012608ac1d886030be2124c66e87bb0bf2324433283ae992f187c1c48393012608ac1d886030be2124c66e87b70f6a0e046c58e771daa083c9548c95192e1ce41848c6ea55333741d88d8b0c3e39dc1078ed507120e4c049822b193e1db4719c61b1da1327e3dd87b7193d362e30f83890726024c1158cdd0f761edc7198477255239cc1078d8b193f0a7c3498c9e9c67187c1c48393012608ac1d886030be2124c66e85f91c664dd473391cf8cd60ebe69e83ab88c60ebc1d383ab24a538ce30f83890726024c11583b10c0617c42498cdd0f761edc7198e7f192a324433283e69c67473c92e8cdd81260ec430686030be20e4c1c08ecf1c66124c56c93890cb23b6c66e92af048e4e2c15d8ed8a717350435e8496a713024c032823503a64aaa719c0930b623b649c58edb271238cc8bb538b8a3e024c2d88ed925d6243c04982fb1d5538ce04983b11d9e18343db87b50ebe1d842aa82eb1c654e2604986bf1d554e1e65983a0a70b16c4769537b8b6234521cecebd09ae0e742d88cb31dba1bbc30453638f761ee46b786cd1ac14be6020928b82b601ea8ecc20f079d38c630788869b9f4be43394d259db2083c73e4ccf853e1eec3db8ccf19a931f6461867098f702c4332829e8dcf0a3c26b86e698f3231446886730c361db476e4c77a3b246523fcc1dd0ff131ce307800698e30814962808c913f083c68348978e6e2fe21d8c60d1b5e0e4c1c483810762234c186889f10c231c4125889698e3183430780930c0617e402384251c62001a44fc60d1b5e0ec446980930c56227c6f183890726024c1158381061a1eec3da886118de31f43498c76913f010c22784248763183c30183b10a3e227c00380472515227e1d8860d0126000463884cb084e004444f4c7187120e043068daf0612024c3dd87b90f6e0e4c1c784d30af61044430861b0c3e0aa41158c7318e2) (q (ReplayFast.packedGroup 6 0xe3e0ab8ba9049b1fbc40342198062024c76d80dd1d5603549868e528063037404986030bf21c4c2318219049a1f44018424d81ba1c4c10a87bb00ca1ee432783f507260e3c328926d016a1ccc2fc85f108864a9405a80dd0e26110c0498219042a1eec03287b90c9e0fd41c9838f0ca249b4126855b0fe5093604980dd0e26086475d82150f7601943dc864f1c5e0f6432881d9049a1c7473c8d5301261ee43db87b50f261824462829f1b4232cc8e686c5074206a43738ed6849b024c10c824d1db21e4c320424d8b62037210cc6030bf2024c06e871308c60e9c3c9937b0432180c2fc809301ba1c4c23183a70f2608543dd80650f72193c1ec865103b202d412685b11d7e3a541cf886f10e2459444781c71b261022126c2190c0617e404980dd0e26118c1d387970f2a08543dd80650f72193c05a87b70f560e4c1c085570ab61cdc6b88d750d2a1a9c3498cc91aba093405083cb00fe30146b3818d02e614c42f442198c0617e404980dd0e26118c1d387930e3a08642d88e7c874f31ec018421981ba1c4c10a87bb00ca1ee432783d90ca207642d88d15113e3afa06ec219037e0e4c1c0824701b90c2e17f820481bb10742f883b1074e037410c830b0c06124c6ab43a787120e4c049822b043206fc10a80b500ca1eec3dc86030bf20e3c21786510c9e07ec1fe8463074e110c6f18874885f08640df91a0883b0ec410c9193037e180c2f883930702124c123849c8763086405a86030be2125420e81bf07260e04122821501261eec3db8cd311be334466a8ec70cce0ec220ecca101690376022819d042a01943dd87b90c0617fc328864f03ee037420142198c0617c424980b5042a024c03287bb0f72180c2ff86510c9e086420e819d03ee100c2178b8723fe3a2c0498e9107260e041228e1508f2368a217c2191d16024c7488381072602d421782451c2a11e411e8ba0885f086405a80931d2210bc21c8de70f721eec03282150ca210740fb86030c9e17fc201819d23fd10be10c8e8b0f721eec0328215016a193c1ec8394883b024c74882150f7601943dc864f07b219440ec8393071e39ac0fd820f07fa1074744421987120e4c049871d045608543dd80650f72194405a821915b2324410793270fed086605a82150f7601943dc864f07b21c7410c83890726024c115819f0be20e042178ec7078a21f48be888f081e2ebc6f18db923fe0624729824b0252303a217c21504320e6438e87b90f76019432881d9085e21f440e88451ce6083c0d34845842a1eec03287b90c9e0f641e2442f87120e4c049822b0f6e1ed48be888f0816103c21c842f0aaa21141758ad10ec639fc5d7d37504012116102820304a6399c107884497431eec3db8cd507630f9c3328cd0846f024c69240b58762085411b80b5003208621d8c237042a02d410c92fb042a02d411b80930c0617e4234871d1cee3b3c1078389072608ac10c819f23fe0ec211bc7131d7202d438e8e77042a1eec03287b90c9e0f6432881d90f6e08dc41181a9051e1b9476882971d4d2e4e17d917e816b468405a4b09808a337a37ac6bd0c1108de10a87b90f6e21dc46783a1192e135c97340b597263a3c11b821500ca1eec3dc86f50ca207640e3882922fa12747279193016a081237ac21500ca1eec3dc87b50c0617c4249864f07961c3c7698d630de908de7538e8f1c4a08e41c98381048a180c2f8838f093208dc15e85b11d8a363c6e8423780ca1ee43da82370e223b4a11bc7bb056232ac11b8693195d237629482bc913b34dc08e8bae9073037c08047f3910e394a363c55b05fe47ea32cc09326ee3b6a239c21307cd110e1c9838f07120e04221843924ea10cc221c0931d7610d46fe439d893246d210ac39d0c8a085220ec4331a0d0e7610a809307260e241ce81af04550e7630f839c8763180c2f883930702126412587f6874f002446e439d81260ec41ce8ecf1cee083c10a81d90c363b440d3881d239a45f41d38c9711890e9e1d8860d0f6e1ed430185f109264dd40ff88c505d620e43b08ed4873b187c1c48393012608ac20e8603076217e430e84630c3608540ec8065088610cc23983d308de0e9c73d839d034e102c23dd1b910410e9e219861f07120e4c049822b0c060ec42fc861d08c6310430183b10be212642fc80930c3a118c018861f07120e4c11582150702378c01f83a70d2a199c9058247014202640e680791a4e01da239c0310f761edc30185f1092634f464184731921110e30f83890726024c115841d0c060ec42fc861d08c6186c2f8838f0702495475e820f1882110c2498eb708ee324a221c38f07120e4c1c09255041e3af41d886c71c410f8e3f983e2874f180c1d885f901261874231860f0f761edc1d38d7123be4d8a20ec61f01260e4c1c4822b042a196430d861d07621edc30185f107260e04221847b0926351c733841d199e07bc123447b853e024c76b938308f63b6c3e8c7931aa51966049806508de0f4c56c44438762024c10a81d90c3e180c2fc861d08c6186c76b8ebb174231e462d8e791886013430787b90f6a0e241c08443255607bc3628d55194610740fe93831a7e11ec443830c8887024c62d842d1b6608540ec860d0cb23b6c3e882090d5623bc5d8889d16121b3c0d48821196646e4221840e96131ee43da8393070233ac6c3824b00fe) (ReplayFast.packedGroup 6 0xf46db411f833205a464e8b2d0576047a0a9c001033606542378083014a376208fc199032e2c3c0ca8b1716ca2cc40cd8a8302d232745968b371656073458f82611bd6047c6d6837f1c021afc07f8501173a2cec28f83511bea0f1c43f884b051a035418f82c902a52d960008195032e0bac08e81431bb9070e0cb8199103621bc5b24169803237bc1c6819b032a0e1c1c8837f033237940b4803d1b6e005c6f081dd15762ef459b8c9f16fa070a64fc197033220ac4128cb3239a2d961d081a909ae0a3c0774b378002066c0ca8b64823f06640ca8b170002065c0a28b37023e377264ec19503322df615580fc96cb08d404080a31bb105a61c68391002e05a25a8c01d071a066c0cb839103322a4c587801f16ca2d445be81cd002e07ea5bec199032a03f25a8c197032a2d440cd8a930002028c5be80811bb1326600982250379325e1fa83d2846300d401d84c51a3508b611683850461325601d80350a8613141884af582122bd405d4c9381020d340ba4c91895a163445c4c8d86ae062428d85cb09a932262a4854107a9321e28b83d6843b088c10e830e8437086c110830e99070d7c2e78c7b8e1a1ea263cc3351995316e023848d0849310e3188652988318d430b4c3f856e075a607c1e7001a187c318925f037604d4602c1d506b60b540184bed81161f8c48c4ba197422f2e23e8481220d2f1e1b285d703112ebe2ce878c9743400c23b9004973f18c40f482db03a92e762e4875b0f49157643388ad0ab92e6e1af87a49723006c3158c8d084e4d842a485c70b3212dc18848458b8a21125c3c435073d2dc62e8935a96df1db436c4b3d9bf21dd256cc00d03e606ea3ebc7d7004d2b460f4863103a911ae25a849888cf11ac2fb846691bf4bdc7cd48c98ba61e9a3ebc7d710ed227e1ef839e90eb1e443b448618b8e173426a485d8af21352429c1ef03a521162a1839c906711f4207482788fa103c3f0808c8fef09bc195830e8fe707a431886548fa3066c0cc800d03ce00d23e3c30902851efe00c80ec8f7715043dcc5cd06211ede2bc84268f6b10cc20547ab8e124c823aec52109a11c7619f82c122d91c4e2cb85e724521ddc17f81568cb3165c02a866b02ae23fc3bb4645859a1b3c38f46078b9e0d7c38687a48ab311342ac46038c06014402a8ac48c072dc40298a928bf3150c2a881008be3191494e45e997da041a24bc213121647741004443802e06f20dbc61f036d10be309860f0ca1107e2bc84d28827166c2d084d287d3196c920403180624c2203ec03100f905860188160878300c499843a780624bd2182c03106090e760188d00872f00c461f439380620fa21c4c03110b90e06018927c862300c4303430f80620e5a11bc30f06f20c42032c00902260ec2018c03100ca197c6d742158df61a8a06ecd97078902c6215846f0849027644e8c1c8127047c5c8406580ca024c058809d07120e04755830905f632b404980b1013a3aac17d80dd22fd019604980b1013a00c410a806507120e04755830905f608dc0cf861708360e4c11e8e2901aa37fc729439380620854032819f0c2e107c20d846f07250a7e14f8cbc872702c404980d51ca6027417d80650f721ed4102883711b6350476c870f1bf61c4214fccbf0e6e32e211bc0930062085403287b70f6a0e4c1c08247255632fc4f58cbd0e6e185c20d87c68433125c35141c5a63606aa058c09d042a024c03287bb0f6e0e4c1c48381038a2b440588617033a08ac18489d11466199c51b40b1813a071456880dd00620e241c082190e6e02c41d3866708260c246569282843302740e28ad101ba00c41c98381073a08dc12382190826482c1039282846f0e7404e81c515a201943dc87b51066027414f879301ba1c7411b9282873b027414f81c515a21eec3db838907021a541848d3a8433399c66741c5813a08643b6829f0f260e241c0830900ca1ee43da88c905f62184758870f0e220e7434a8693042a1eec03287b90c9e0f6432881d9013a0e2417d82ab0a02037404987b70726233c30491f7110207141e08e851d461c740e683cb0456366c3fb439d813a00c42bd8d7e8433085403287b90f6a0e7438791c704310e7629088530433027476e92bb121d037604e8dd51679027604e8dd51d6a3b8a05ac7bf0741027610a80650f761ee4467882323ee19440ec809d1d0239fc0d3409d8f721eec03282151d2e1942018c0dd013a00c405a87130cb102d604e803101ba3b3405a8219256e3b0210cc71301b902d610a80650f761ee41ec864e813b027405a80930c0617e4234801508c502d604e8011013a024c1c98389256202741ce842f04320e9c05a87bb0f5510be04980171bc50e7606e80b50e26110a04ec7b70f6a0e241c0809d0c2a10bc4138760813b17c405a8215000e0e7401f809d25f6110a04ec21501ba0194003839d008a185c1c98389012600fc117937d043217c41d380b50f7646d48b9809d0eba17a46ef82130f571b1464345f181ba180c2fc80930e26118a1cec0dd0c0601942f8839c8dcf170c1a892808d8b1a4c64a46419736300408e8d208bff15f40a245e98f761edc2d885e916de348a2f4c7bb0f6e2e7c3338c03023a2e722d8cc6d16e604745e4412596962f2c0928bc6885f1edc3da86150ebd1076041808107cd102630a875f027e1d821d8c0bf006d))) (q (ReplayFast.packedGroup 6 0xe4435a8bf5181619b43b587670cbe23d424c466d9ca206540cd860507221ad45598791032e1a6c46c88d10cda19bc2158051040e01e46ee489d905e024c0ca8197028e17cc0cd83870c0a0e443b487630d6a197c3b58bf51816126444e8bdd11eb028c0fe803f045e2f3244ece4d1ca2066c0cb809f113a10ac2198ce519d6391244ec40b2422222a417c1e1012606540cb81470c0a17ec1c8837f08de227447a87690d6a197c60c8c230d3239345ee8407049620bc60148f58c0a0e4435a846f033606545598c210e9e23d45ee810b8152042a47ac19503362acc60c87911ca208d4237819b032e1a7446c88d10cda19bc2158051080e081c21080791edd22762378093032a065c0a386050bf60e443b586b518321d9c32f8e4d080e11f46018e07105f11a401f8adc905b48a40aa41e1832a065c302839103c21ad45ad41e1832a065c5ac8b4f028e024c72886050bf607845af873f0cca199c7318b5316961d9c32f8e4d08d2019c416846f08fa2b74703482d8be6066c0ca81970c0a2d541f38499046708d405141e1832a065c0a380931ca2066c54484b304ca06645868b59169e25bc6d8818b070e17ec3c6878f1a461ccc5b08769068a16d434a86930cbe393492e816d169a1b743708b5d16ae14fc37788f482db0c54165828110bd042e0428e068127042c096809282d32d143c787668217024c0ca81970216048c5a7410b8252024e6908605072207840cc8d211666024c69a853f05a608cc0cb8b8f03362b940ca8bf303160e1c2fd839104ca12cc085889d0f1a1e3c0b68169063e0c8c0a78cf118ea2d0400f8c69186d05b6518819517e6065c1a88d230ff505a613281688217099429f82d3064e042c0b681688217165c259882c812708cc69081991666065c5c7819b15ca06545f980930c020e340c583870bf6329c08582cf058a0b2c61b8d0319e2192469f8d330ff612cc2e1882f0f1e1cc4326889d0dda34742cb853d0dcd20be0cc8b33032e2e3c0ca8bf303161b0c36f86dd1a6222742c88539167908ce690860507221ecc0f0c6b51a65042e6908d61194e355c0cc8b33032e2e3c0cd8ae5032a2fcc049818b070e17ec1c8837722da331c5d8836d1a56179c4178d1d1aba30dc00f810b1a62356c3c7889d0c8e165c43581e11a6606842598667017a31d402682329abb34846b08ca71aae35726b0c19517e6065c1a883490ff634fc6814ca7832e34845c7819517e60e1c2fd831f064e33c4653889c9abb0664599819b15ca062c1bb8d2b0c9a3472695c36d0a7a34aa6adc6c30db622742cb87749aaf066c572826104ca30dc3248d329aab0654167864d177d34ee300838d032a24bc491879b0dda1cc436186db1a75354e2f9837f1a9f1c143d44d25859e3492653c6dd0f1d1e660ca8197023a34fc3fd819b156212cc18c86010316329c9908d15183a1d8c3618ee10eea24843cc88be9a7f17cc1bf87070f5134f630283910d6934ee3ba8c1c9a5700840844d2182423482692c01f04c233fa691c5f306fe1d3c5a287a89a4306540cb8d1b824e2d6268bc8b9183722ac28447ff8be60dfc3d340938e6617cc1bf87a70125041e3ff8106975b2eb408e8c1a9a2b04742cb8c1c962306540cb8199163604745884d078f620b4c29f8d8b0e41024e0ca819701261fea680c7ef10c9024e2fd83870e661e3467a8093032a2fcc0cb811b171d33ee1628cf7a4fe05d267ac195032e1d1439c809c812706540cb873701262fda675c01500e933967268ddd0872394266fc2fd0ab632a43c9889099bb1afc35d90c699af08340d34cd3831e064c02b4cd1847a1a7a667c1331997167c0b24cc9819e4ca40684cbf84e2034a65ec44d084d32e61ea84b707ad32c619c8267045132be32d8768995b4b4c1e14cab884e12d42144ca38cb61dec3b34ca1801e0ed264fc59b08d1327631584f318692f9e26b80f297af08b44ea4b9d80024a8a5bec5d70f492d962bd84d488bb005422e4b51889e108a59dc65f26551eee25a841309aa1eec2694b3789ca494a598c4e90a22133a596c5591657171c2134b1f8336065c1c386050bf60e442318b1780f208ac587c19b032e004c03a48dd871a06541bf819901fa237407f4add833606540524adb83360654567c48d01492a4e0ee9203252d2a0e0ee8d06909339241ef8dbe908f0f7c01347d7832a066456746e58e4a1b923e9c76d0d72373a2f4d1c502a9070e0ca819901fd009e008802682d3041c67c8cc682a70c9c3ba411f840e06aa013c19b032a009c5558169193a2f9c08f8a83177a07345eb80010146376404280191bde070c8c18195033217a2013ca93032a06640058db716a22d9401381530bd303fc28083c30a3e37d2013c00b1b6e2d4464e8169002e047c001800103361f5c56d91df15da164429c8deb03362b741bf8391071a0e1c6f08b0f1092211c3e991cd004e06ac16783230bd202ca562ccf9020d1f5e0058db7003237bc00b819703320a3c07784d7158a1f5c1d04ac586fe0e441c683871bc2066c0d1822915892c3e14686bf05763802549c11f003237bc1c6819b032e0e1c0cc887910fe469c4258b0f03b22a0c5498169193a2d9400b83a109ae18c4077828f055237ac30d828d0caa1afc3928e00961f460c00c8def03870e341c3839106fe005c0e18de09507066c0cc81d9003e) (q (ReplayFast.packedGroup 6 0x1ad454f88970d8a1a9c3548cfb1546219c54787a90a661c3454d436b812605c404f42f5813e0d0c2db813b009a024c0ff42338276013405b8093032e027c0cd8ac315962a2c1a185b703ff162c0f0c31923d104ee05b8093032a065c0a38e5103360e1c30285fb072237741178213027611a46728ac6827706540cb8147012602dc1c88387045e39446ee821303362b0c565813b0e662a2c18c858b013e16dc202874e8277066c1c385fb0f1a398c39f8acc816f024c0ca8197028e027c728819b033202dc0f08e4d04660004021804703fe37747038dbf042610f40408083006e391410083d901c620dc09d8e48846710ac0cd8197070e17ec1c8837f084e108c32f878d1cc6232458b8e510336065c1c383911bba08bc028821306d62dd439b8b7683ff010c0238ddd015e381a0f0c42b1ca2066c0cb8387072210142198ce51c8a01e400a8207045601d4315803f076e381c0408201106e460c01f8e0701060f641f58e49078614040e140b7832a065c0a380931ca2027c0cd86050bf6066405b8207041e084c71a8ddd002601e4039803f0086381c726923d0102020c0dc840b111a223c8b281e101fa38fc0ff82bb1cb507fe35f917683c307640f040b7812606540cb8147013e394430285fb05ea02dc7268469083a0134703803f083a381c0cd819503fe103444987c5046608020ffc415083a16dc0ff8670882b235446b91b90f8a102c085820083ff2ea43f4847502dd02de17a8195032e051c0498e51013e36c40cd818b070e0e442028415045e013403388891c8a23646df88e10b6e07fc7038081016e080441e8835196623441d1839f0ce6163c29a855c83ff101403f882f15b6392444f887122fa230c0ff86730ce220b45d481b1116523860498195032e051c46c8dbf1ca2066c1c88387082a08bc4448e4505ea019c026806f013e180430288e11c0e2b6c72488490806227c5cb8871118619cc3388597071e0c6468e48e1832e06640408201107a2036659880d074523661c88387082a08bc11582f500de066c0cc889d83ee00d2336c24d0179105617a8195032e051c049809f0c0a17ec44e846d11b219b44e888e111c6381c041841518dd238e4e8886c91c30664592800f075236fc0108c6a91b322746ee819916522364470800f075236fc0108c8091c3011c4ee800691b3277470380af010636fc647800f082922760cd81970086004403940279c8a180430288490806009a336c09f0b6e0d0c2028195032e051c0498e510cda381c0b9880f115e20b44179213040120be023819b032a08ca416c5890e7e1582336c093032a065c0a3809f1ca20204100883511a219cc39f866d0cbe398a377c1f7037119b60ca8197028e398c3b5876685eb024c0ca8197028e027c1c3839105ea08bc5b98c8518da162c2db8343063219b437787330e9f1584459880b02a91bbe1c385fb0f1a398c39f8c8a8cdb10740b9882d101d0bd60cd8197070e0e4403c822b161e00fc0218e07083a39320f0c1c71c7105b630d87250c9d027e0498195032e051c17a809f02da1d3c2fd83870f1e39442f9819507220dfc3d4862d1a46249c71a822b041e26420b6c1e102da0c6417a866d032a065c0a380931ca2066c3b3865f1c9a1bbc4178665112e381c44e803f15ba11bc11983e6913b06541c386050bf60e44234822f1791225e23e8c9a905f17cc0cd8195070e18141c88c1d156a2f3c2c5822f009a0e3c03f847d09323032377c319033606541c8837f0cce07f41098c1d156a2f842c58d05071d16d6169853f251905b60f0819517e6162c4cc819b1552027c17a866d032e051c0498e510be618142fd837f0f5205a432f874f1c9a2fdc19386650cce2fc48dd846908fa01341c74169870e17ec0b4409f85ea19b40f08093032a065c0a387690ec6197c0b68bf90d2a027c5ea416d832a065c0a380930cda0bd41c387690cbe183430887630e6607840cd839106fe0c64417858b02da2adc2da824b00fe0e3c026804f045e2f422dac195070e0e445f1823b03fa38e45e8925f045505b62c58e4d1ca21aa435385fb070e1e3c6d88195031606641a285b50d2a1a4c92e809f162a05b45e986dd17be1bbc683409f8d2639340cd819507220dfc125809f155e2b7401f8ddd19ca225a04fc39106fe092c2fd83870f1e17cc3028493013e22741f58cfc913b3934728819b032a18142fd8e4508c62c7c2198aad1bba225e02786c4905f394472686a90bf60e1c3c7876b0d4a36c42f98195031618141c8837f03322c6c60f83450d2a1a4c92e8bdb1812103c0b6824b0926222c5f2809f11a21b74631864f1bba0fac58f42f5812606540cb81470be60dfc73182f50f231e9c350c6a10e7e1ce460f46a1912e2fca17ac195032e051c0498e511cc617ec1c3878d0cda07846d88c1d17ee162c3a283190e8e30a4350879105ea38fa3c8c19503362ad4132818b06ee20240ab804f00a2373a350c199032a2c7416282d317d634fc612410b846a066c0ca846f021519be0548e068cdb024c0ca8197028e0e1c30285fb072219b43c68e630d6a2fd460c873f184119b60f08195032e051c0498e51105e22743c8866f046a19b43b586a10ece2384471865f23721f14726937f081519be0ca866f1a7a2f7234dc80902a919be44e882f03c2024c0ca8197028e17cc0cd83870c0a) (ReplayFast.packedGroup 6 0x62c0cb83870bf600f42ed85df0a6614e429f853d182e304409d8bfd1aa635543fd8e431a761ccc67a86db0f1500f60ca80b70b12047458880930cc6065c0a882c505a60b2c5f4813b17ca34fc3fd83cb013a34543b18cf510d6248448b8925083a16ec60b8709007a1e640a3441d8336065405b8589023a2ac40c588bf09661e6c0a386ed00790f2e04983870bf61b74657878a82a3066c0ca80b70b12047455883191622024c331818b032e21948b68377113634ac3548151079621a468a85950c8219ec20a8146879702dc2c4811d032a2ff42ec807f032a02dc2c4811d134a066c55880930cc617cc0cb860506fe120c60484990936101432e83cb079a305c2dd87fb0f4e1d9c20e8c0100a211020a8c18b0b120c648b686a91c86248c43287ef0336065405b811d1562024c33185f3032e0dfc0a880b90bb2013c02881250c821a1404e87770e661e42354c19b032a02dc2c4811d15620c640498663032e12b42598641028e19ec33f809d024a013c389415190ca21a43f7815101711a9e2cb87788b1302dc0ca811b17e5105613284b310050fae2c4877285eb12cc4809180828f06540cb8bab023a306201ec195032e02dc2f9837f0f4a1fec588819b03321924323803d05ea051c00f802515dd0bd60ca819716d604745df41479bae1e4c6e9413b816e04ec69a409d816e06540cb809c827706540cb8bac816f024c0ca8197028e0fac6ee80b70cb6105409d8e4d05ea1354280851d252a3922337c043084d0fae1f582f5032a065c0a38093016e328c72a865b0ed219bc31a936b1c7e38d414b8681841a360a337c5f306fe1ea220ec65b0d02185a1f5c41d032a065c0a38e3905ea024c05b819b07220dfc1f58e450cde091c11d860919664cd41d1805300aa2a32337c195032e051c71c82f5254d0fae30c865b0be6181465e844d0002011c21083b707d6126a20ec195032e051c726841d0cde0bd456f466f832a065c0a38e4d03360e441bf846f048e11f4337441d832a065c0a38e4d009a024c05b865b070e0e4421584351c8a188c35486a7080e1074114936107d611dc72446a98c46081c106868b1c6a006c0dc864b26c11a9e21588411b7e38e4026838d0336065c1c383910d4e38d411481fb03ba2d8c0288ab88d4f188c9b083d907d639241e2929b10f916d610391da883b066c0cb8acb00a22dd220ac5f306fe1ea40498caf016d0bd60ca8197028e024c05b8ca31caa1aec71f429fa2ca0a140e5410b8a42135205bc415032a065c0a38e630be60e1c2fd837f0f4e02dc454878b02160bd42da829f0e8a10722dac5f303360654302823d1c0e02a441784930abb147426a42f5832a065c0a38e5b0f260bd420ec29f0e7e33b217ac195032e051c2f9819b0c0a08f470380a9105e1f5c249410b832a065c0a38e550d720bd472d879319c6042c11e91c11c0e20bc72642f5832a065c0a38e551b62062c0cc86ed1c7e0bec14f8b331a6e34e41a7825702161a5411e823b0ede34a46998e071c720bd40e985b50c9234d220ac8a9032a065c0a38e63032a065c0a38e3f05f6395435c823522fd0dae3798c5e85eb17cc302823b105e350c71c42ed9d0e1a8a119c39106fe092a0ffc8ff02ad07863c9870082d3197409dc04308aa109a05bc0b7032a065c0a381ff1cc502de0ca8197028e398c0cd83870bf60dac454878a813f13c426940938c0a065c09d819b013e081c0ca8147012639441078e35002601cc021803f0be605a424c8197013e081c09d819b032a051c0498e51041e38d400980730086393403c842b081622348f8803f1c0e02dc57181fd011505a60ca8197028e024c09d809f040e066c728820f1c6a004c039803f1c0e010c23e8e4c813f04ec02680b7013e06540cb8147012639440cd8387072208cc115816908562c3c0218e4d086e078454e8ae506320d0c176815715ee20042e08ede83c3024c0ca8197028e04ec1c38391046608ac0b4842b161e010c72684071ca210dc02680b7013e066c1768a9703c22b8a176c387072208cc1158169027610ac5878043007e17cc302849883c30d0c2db81e082d302dc0cb819b02d22b8457982f5152905a61c380b7012606540cb8147033617ec0b4878d1cc60bb43ff836b86d61cfc39b8ae886d72b9c3a28b0a85db024c0ca8197028e398c05b81ff83362b9417d8e3e82d308cc1c38391045607fc176836b033a17cc1bf865f02d21ea21b5c1ff046604ec0338195032e051c0498e4d081a224c3e28201046a066c0ca88970146381a176c0b7012606540cb8147033618141c8876916061ad432f836b160107fe09d804d016e06540cb81470126027c0ff82ec86d71b1472642ed8336065c54887331ca2080c41a88d105da0c9c33942ed8336065c548858b0b6e055c40088ad0abd07fe04f85b70276013405b8093032e066c0cc834305da07fc54042ed813e16dc399823302760e1c1c8822b009a02dc0498195032e051c1768e4d0cbe1da41b5858b0632055c2b088ad10010dae1a185b70e6606741b5856111661f3c0b8436b8336065c1c385fb0b122a84691878e85db0e1c05b8093032a065c0a3819b0c0a17ec202846305ea0bb41b585890b0a2a8454c84f10f1d0bb61768e3e86d70bd404f85b7013e0d0c05b8093032a065c0a38e511b6217cc0cd818b0c0a0e441bf836b08ea)))) (q (q (ReplayFast.packedGroup 6 0x1b9268ac61b1a2906d600b81b48fff19743ff40e3801e038a5fcc04917f12f360248bcc951718bc545436f808e0dba6aac15b0285354e16f82a89a8702342aa82eb02ce052a69fc32b060d12363bd875e86df0dbc2464d3d89864afa69dc4c30a86100a602c61f180934e6318819f0cbe4b1a69bc63103de0752362c1f7001a06ea246c047091a1b1269ac19f10d91a7e34f8d309a671dec9274401846a0742032c40100c934c68c19165078a33ec0e34bf98cbe2fe25e6c65f179934ae88a911b26e63e82694c3d90e321952692c5410e29348e25f8d1c9a43195468ec2770d69346e32e8b44980b18c46024d158e4a1b8a684c65d0d6904ee0fb813a9a0f1dec3434d059a0a196c32e91169a0b447432f91109a07173c3d14cff959e3cfa67ec793107d33ee0ec935899eb0b5c15e4cf186ca1ea234fc6a50d3d33b6103868a98eb1dec63a8ca299d71dec3754ce583b20722671c1e90371337e21a820d1b31331e90c850a997b08ec3634ca784e22d5a40ec81d034d326e17f92049933173c3d346c587a61b141eb4c97852e238a5f4cbe90e1d2cde1478b3699231c940b6865504ee4b6a0f0c8cb11f607823e7c7cf125d236639286e88d8b1b1424688d918b5323e153829b0376081c0ec936c991708ec6d34c858e4a1c3a640c2fb20ad301692f81e9037630140dc4c7da01a1ae48044c758ebe31be1ac87a898db11f42054c6b887a0e8a634c65f0c2d30de85186bd214930a680586bd2019309686b86bd21a9308e8318c1f8d7a419260ec6192281306630f9044982f0d8c4644c118f4e1c5a607c6b722292cbe1ec8b2e981b485c338446188b21182605c20f0401302691a87b49807186c8854bb788662eda405c80b114d1246248848906212ede65991b9176e0e7a600c37d04552ff623e91c097f315fc2134bf783320e1c0cb838d055203ba5fac20f23312dde5bb83a297e71dd447f8368891710a4245842697e30d6c1224beb841e2e5a5f4c71506be23225f2c4791c16240a5f1c76b0db12f8630d861d225d2f7e30f8bde97b7187c5ed4bdf8c36410a5eec6190c3e42f25edc61b217d2f5e30d907e97ab084c1014bd3a586016a5e2c46f17892f4601a8cef00752ae645e8ab891e3077c41888f0979f48bc1e24bcd8afe10a25c8c3df17212cde3b58b369793083c8e44bbf847a12046be4bad8fc602320f9d07105f2441205fc0bf006906d60f982a103692eae056808a972f0be41014b91a5a2227a5c7c3df07892df601b931d0069207640e867096ef31f44384b7587be38125b9cecb0ecd2dae135830e96c70f641da446188c20c425b0c5c726c92d7e0ad80ec96bb09cc13c80768917122c2294b5980e6483403d4b57866208aa5a9c2a9066603b25a8c197033601ca5a7c32905512d3693484c108c51d2e3b6874a968311dc8e04b3d82c603b259bc1ab0ce62076461881c966711bc8c34b2d918a47348c54b2988b2031c03b4b25836647ca58fc353061d114e2248452963b0fc401b43f38c160fca58dc823046a479c0d44b1788664b9258ac55b236d1ee62148cab0f712c4606a8fd508ee3f4a586c075066e01da585c47720492c0e00884ef02c603ca580c199032e03aa57bc2bb03a92bce1b187a695df1e3c919876095d316743c34227844e087c1874ae78976126a572c1ef00752b8e06a900495c311dc56dd2870a02244c26a4acf85fe458a566c50d15592b1e1ef83a087e70fcc28983d4958720840d44ab98e321b5a55bc5990b42109a55ac0d520052ace1d091a9081d2ac630c902e955f1444556c4e909a12aa628884d095473f34550c0d51fe12a761ef92d495373f2c06a8fe0952b15e43b187bb8f7610a2548c54b09a12a3e2cc831095170fd41ea4a81852e249e46588cf1976233441186d90cd606aa491c8cd103d24062198cba91c70bec47148f585f6080a476c0d51f99238e10791e31b2123861ef81dd0169114e229831091b3211421448b3808615e43b1816908a62cea444c26d048921ae0c88cfa85eb1ecc17a40938322024a20ac193082921960c98d248dcf0634373407d8c5e01f20b0c04102c120be35f8cde905b064c648471d862a1c72401cb9108491f0e19387c28fff113459647fb833a2f5a32cc3250cb10ec600483b08fe71ebc476416d8c5a05b20a9c59702a51ede32e8cbc89ff189c27f47ab87f62cda3ccc047159d1e4600892f88edf010c5a847638cbe1eda3a7c21304011cde30f87f28e27165c435413b8c4a04ea362c04715b51aa63178c968d43189464c467786ca2df2320c7d1181d16262a287aa890716ac684441d8a0213521e5c481047e317a0f0c6bd03c1062e31a82bb03ad05462ce878a828f099c122413b802608940dc412384d20d6c0e68244816f17243d3409d8be60dfc31687a8807b02dc01e812d007a02dc09180b7007a06540cb8129169d024e29f82d319fd00f60cb803d171e02dc0ca8d1a807b02dc2c4809d01260bdc01e4125839a091a049c19b032a02dc2c4811d1562024c0cb87b30f5e051c60e867b0cfa300403c80511b5902760cd8195016e162408e8ab1012617cc0cb837f04ba099409281470cee19f404e87670f4d02760cd8195016e162408e8ab104ca051c049819704ba049433f8c010cfa345404e83190cc61a8443589211012056201ec195016e162408e83191622) (q (ReplayFast.packedGroup 6 0x736008800b0af215ec3188003000218041c386050722100c5648bf70c36185c4248a97082e106c1148c430f122b740e681ce959318c430f81e90c2e21246214ac19cb62a32553c61f19c52a5e32e8aea909318141c88d0915d5073e0e780d510923912546c38706fe00f4183838d032a0dfc0cc80ff01fa148415e8631032a065c0a28199071a03f41bf80ff0a420af40228391151a092c0e94a8d832a065c0a2819901fa0e341bf80ff0a420af4000838703d22a3430d8b00951b06640ca8197028a03fc01e838706fe0c2400283e900021f5c3df838d01fa148415e8a8d0c0a18041c886b50c9e22a43984a8d8c02066c30281991c5e100a544c38706fe012418347bf832e066427987be8f9b13cc3ae47c7889a314a1d6c3ad09a51a0e24083c48c6f081c95346038a7e0b4c3e6871e88e710e411c84728be3066c0ca85f10c0618dc02a8aa7010e2b0231bc19b032a065c54680871511180e0ca819700a6020c0288b4a8be30c3402887c6861b066c0cb8ac900aa2a5a0e7c6830336065c6ec8e270c0631fa037ce1f00de0c340228aea81531af467e406f9b96387c03785f3033606541c386050722066431b803f0be208bc27d84930152073c07e46379b96387c0378e130be306741c383910c6e39a42f84e51808a0512727c23d2715387e6e5806f046708cc92f4dcb871a06541bf819901fa03fc29082bc96ff48ac5aad16723292bae365830c9557051401e838706fe0c1a3e3c195032e2dfc0408b54861b17cc1c385fb06fe0c32365c195032e0e1c1bf85ff0f8d0c361868581007917c611784fb8cb64daa037c387072208ac114806f013a188c00a92fa813b0e441c3822900de066c0cb8e5f00ea00fc11580411c9e196c72880050c2e2bac103838d0be213ec318809d0aaa07ec555876105d618bc6e586cb08ee11f470f4e238d6e4a9a555c77b155517c60cd819700ea0104727865b000a066401b85f10069372e7618e230be6181424a860107220dfc2018dcb07be092c3414e5f87220e1c00882289b9b37341004e5383f6194a27dc391070e08ac11485f3071a13ec32d83e9160e18c404e8c7503f61d7c555c67d155539460378391070e08a40cd81971ca20e441c3822b0c4200041c6838716030aa45804aeb80de0e441c38229040e39bc72980011cb600f41758203106a47345754e5b832a065c0cc8e5581fe132c0764e538336065c728c01100e9393e2f985fb0b0213ea717c1ef006901be1c88387045201bc1c68197070e066458080ed09ea0aa2406c197033220345804e0d89020f226ddc00b1ac52fee1ec8c42901b0a3c0d5880d10412bae0d5828f16012aae300838d0c0a2aaa542c02515092b4e0a283068d07066c0ca8682955718bc3168403259113ee01e86010be606541c3860506fe3832033c06f00ce1c6c27d468397f61a0c569808715551a0e0cd819515d513ee033806f1b7610ac1c3839104561154341867f09f536ee1cc86050bf61014232806f00ce358c6dd4e138be6066c0ca8605092602920b0c6010be606541c3860506fe00f40b083069c1b05841864dbb8bf618141cc840508ca019c0378463044a10ac0cd819507220dfc12380a3040e38347178dba9c1b225c7064dbb912e36ec709823b152538be1038a8296fb08ec23b83e689f7081c73a8a831ac613ea541c19b03322df227dcdcb1cea0e341c881fb1d1a2a0c1ec83df1c5e3b0a27bc4f709f60c42362c61f0d8939262a592089c730f6432a4e33886a46aa717c62f0ca521461ef91f3087a2142714c04701551e263c48baf09da1e32712c5470a9a1342710c27501a5075e31881d6835f3fdc23b8ff4835b06b40d786ea9c3b0bfc17d90388ddf187c3774e158a82168c1884e0b8cb64b6a700c35d02010f8e29d802307c602ea6fec4070b0e22dc45785609213002c2d248318c16184434341df83be20c44844dfb92be001a6fcc33704512dae1ad8b6a9beb09c41144def826e001a6f3c999000d3796135824a9bc70cb41834daf80d636ba33cc6790e4537863d3870e9b4f131c6d34ddf84de4d7a6eec521267d375e0218b789bab043407544ed89da134a6e9c34d02e52c7e16a8b1e981b30341004dd18faa32cc01483a1020a135c07842318016043411845a581d603c42d281649b8f43b486d843d1f1936e628d84d49b432adc6d04db78b3610442c04db58b3616026a0c8db1a8121665c588589b671e4c8224dad862a36b26d8c5ab02c936be2d481649b5b0b247234da784f2033a6d2c35b04da0c3a6d1c68b0d0e0ce42d1878a8f7718443dd84269b4315043dc4d9d8b3215042e283109b3712ec1e94d759aea0ee2333ca4b0ff6199c5244d978a8a1cbe393872e9b2b10d42064d9382b601d26c8c6551b1f193c13b926c8e5f1cbc2a9810101fe362e1ae82bc9b0f08dc6c2c30906ae05126bfc00502b605126bec5cf0ed135d61dd884509a535c62e383109adf183c30982dd05c21952491c21713a51b5649186d49acf050c2e58148889f113c1db4d6593f2272c33389fc9ac7067c0034d6185f63c626aec5d50935317611d8c5c9ab7010c0248f649a330a9c68c4d5782b62d623fcc3df0ff132463168c9090d70d24435448b8086122a17ac19305e910563d984148dcf1eb43734c41833e310254ac65f15292ca60048b288f871ebc3e146e58c36) (ReplayFast.packedGroup 6 0x25ec3cc8b1f1f8a0bf47ce4befa2720bf487f479992fa18545f7810d12de17dc2fa819f01a6100c499879900a609147af808112e92fbe2fb85f50bd606240868c5b08052e365aa931e96c30674844820f208d2d2e51b8a350d9a28b22cec59d26012cf64c0839b12f929be106820f1ee11e0e11d89ea806700cc93645ab809e01444ea45a9833a29bc2d485a70b561e0c5b04a6f86622d54001819d248a0e2c16f8b3d045116a65aa931f0b5122664fe8a770d2e295a2d4ca6f113216a42cd898491330cc45aa860f0dc61b0c5c685830c2a2dac0b18b4b130225f433186870c8e22644bd4a6f86622d5430786e30d862e342c18615029a29bc5388a630b36292c5b58b4b0cc61a1c3238a41113314d41cd88b509c6228444c4b6b8c1e18540ce8b6b045929be0a68b8d066217ac002819d0f860da43318807101208b45ab87ef12422d2c1be827104ce09cc0a9859b129627dc537873317520c2403f8081029206244d24b8d866201340ce822d045209cc1c582a90f06185430784130d0d22e66b988b896d71a1c139822896c32d2c1164b558b324c025a8c5b3094237f25a5c003000a067403a8ca700f52c7e0ce820d163b42ac21a90bc961f262c335897c96030d5c98b4aeb800603c2390c2d10e412b9e13280ba95cb0064279802695bb035483e915305f6140430488cf11021f141e4820508de08d424e848120492b561ef8ce081bf067c15d85210eba040408184d501be4882484c5c70621017e000810d0462017c01a4063800204340758063066e2422566c17701fd2ace1ef847915652b2e1069246959308340d54ac1828a0cb41844aab8c5e46d48b9851f00fa2b342e38a8d1972159c1884aa7821a03fa41fc2ff107d2a5e8a8829721792a5625a8a8f87ee0eda546c4d116c21352544c4f1004d13f62ea8097097606241bc837b06fa0d7406880cf1abe33cc27e48dd847231c227ec4bb01a2033c5738905021a002c46e816301d603b427e82a89507287400348dd821a002c2898b790622184c1f88d9b163922762aa84ce804f009c2684849a3ea071a423c0030c2d009e0138d74908b009c5b544f7804e13da406c0271c29200e0138da48fef009c6d047b9804e1ee23ddc0270f751f5e0138d9c8fa3009c58f4461804e11823e0c0271809124601384908917009c24547bf804e2a52229c02708a5089e01382268437009c10d421d804e0872377c02719291b2e01388448c87009c3fb463b804e200a018c027006101f6013807c8783009c1e043a7804e0e9a182c02706090e76013839c872f009c1cb4393804e0e4a302c02725310e2601383888623009c188430f804e0c3a300c10d15c90fce013860b07ae171c65c84d107e62a3a2fdc60b05760754321871487db01b465f43d19a5e45f4240823d19a208043528cec879b009c00783ed0a3e0f441ea860b079a0ee48b98413096a13946b845f38a3615cc26a45f18cb631021e6c60b079a0eda2d8c623089a156400083b6883711dc6544391889a1974343438d8d721d2a1c3c00d0ddd0dfe36091b6861b18846994233840e1f020e7c00b01d9066e8f1922a8333135c8d5419785d6243a0cac83d11aa080c339873d0c11058608d805681c7224c205406f8af601240a2406790424a5a01ec1dd0351009e0138067007a05846f5403d80ce00f41c3837f00de0c1c0ca81971ca101be0138e1701c60e44119838d00de019c01e82eb004e17cc0cd86051cda371410680af04062b2c41e87dd2402101c24c830c81c70e440e7823300de009c2f9819b032a18140cc80fd001e038c07f8035092a14040918e171d3e17c48d843918466009c75241cf8bf61814119804d08ca0e340378067007a009c0cd8195032e0e1c1bf83071d4a3a647368e17028a4a8421a820d0002073a1c6c23300de019c01e8195032e0e1c1bf838d060e05140008aa6871b066c0cc838d001a22721c6c067032a065c555819d000208cc033803d004e17cc0cd83870c0a0e441bf83071d4a058474188dd1b8a4a7c6f584951d3e385c1228479047202bc56a423380ce00f40ca8197070e0dfc1838a890289073610681c483872d5490240678aaa009c0ca819900ce15ec75281cd1c2e070c07f41cf950637120e1c501004e1f5c5f28e9e80cf0e1c1bf8307004e38fc2f985fb00ce37ac0e1806f0b021efc7528deb032a065c30285fb1d32119421a85b1041a084c7368ea909f6189432d868b0c764c120e1c0270fae3a7c71f8601032a065c30285791d660bfc3df8e990386371420183df17de046c5c641c3804e0e340ca837f033203f407f85211d5e0af435e87d11cda083403cd16f0f91019e01380791cda1efc0138e99038601bc0338043161d070e00980270fae3a7c2aa819503322d44021803f01fe3a9470b809d8a022f9203cc04d004e1f5c74f85550c0218140e181cf1b8a01e400a8e990806211a03cc1a10f7e3a6403c842b101901e60cd819700f201d4021809c839f06540cb8199001239520e1c0270336065c103820f00f23aa4215845508be3a9474c840d1116469c1cf83d907be371400481c2839b011436541c38336066401b40279582002c3eb87bf151a2b046e58195033203f40e184cb039a00047098631002208cc06a8aeb0bf61814232800303360e1c1c8857d07d2009c7038dbf1c9a38d4722822f2541))) (q (ReplayFast.packedGroup 6 0x218a432c7ad0e56367417e82db05ce0e0c34c869312b227a44fc834b098e191c356893b13da1e3c29e89fd06422192395c19f05ca0e2c1bd872b1b8a26f467e85ef1c0d371670082e50c1e184c16d82e71b8a387e25b8e178972194a70ac5190621384e4e189bd0d262722703c2470f5226c434c89c899fb0b9c16d81011c020b9c16d8cfc9c030b9c16d8dfd8a8a04026f5c4bb096e24dc6ecc0211371372e4dd89c3126e000c30780050c2a01dc4d7868b00a619a47774dc585fa0c442ea80fc9b7f28ec26289469b4b008c4b04a1f8856000c30780050c2a067410381a300a619ac03b868f1f0517d64ea85f51495283650f8a0d04f628c26d0c01f004a250a6cec00305c20b9c27a80f09b37173c3af4d879362068c4e54a19936a009450c4cfd85fa33f41884d7593ae0efc4ed4d7392f6260c1df897e9ae3255c0e089589a67040467ec5d101f933d60cf8cf48f9f05c43e7879a8e3f1ecc1318e468da316f42e18a6c859b1b44166871e99c7338c2ea85cd0206338c2e385ef05fa17b430285d50b9a33f411d8d329a8b083c1f34d33833e001430a80ff17ee0b6415e835313d6052c3b482f905f6423a67ec19f19fa342608180ff06a64d52671cce3030a146c671800517ee02aa67ec0050c2a1da40a58cfc9583001411b83551581338e0cf824919c533f689187f320c5338e67e8ce319e614948104cf3847233ca67ecce30c260f5c810823919da33ce23e89f099c7338c676c19f0491338e11d847713e132fe1f78310994f2e0c412c82522ca473464ac1a905062f6263fc1110621316e17e861307aa310e2898490986b0b641af82bc980b15249794bf7833e03fc9ab8102936713442e284d28a2f184c28b83d70b8e13523f5c021003e281432689b2895b12b42c980b90eee179c3f54bf39a8a06aa5f7c0db09a12e3625d807496ab29ec53186d114252d2e3078613097a12fc32741178006045c0764b3d84de49b2538ce0103112766197830893a728e434c89ea91ff148433b48df833a38740ce90a505f2411a189c003000a0674116832b06251fce2ad82ff14610c4e03a827104550bf618982fc8d371a6c490467d833a0cac1144679800603aa32bc2cd0cae1b3c33c45ad8672067433e8273045512ae25586aa8b53067c13382468b3b08347c74583840615b641a91cd248d0bf617e800309de03ca17ec41305f915a64e387f312e111760ce820d208d116e47f8152877700141948d8685fb0c4c2ce85a916aa17dc001860f0c2a0eec2d6868f08b611744ea89e312e6274417e8051127215a433289df0ad709e435a45698ad22d2c21a856d223a444417f856b20bd15b617d82f9211215ac8a945698ad215b42c1879905f241ac21a907c8f3343fc21a91108b0710f421c90fd05f241a217ec5a90b3a11744f1831312e60c9c22d89d116aa275430a860f0d1e000c002807b0b5a0eec17e86c30b061e643998bf28f330c9c2c189850ef204642b58157101224843ba82fb11bd1de63bc8fa305f23dda3bcc2ff05f63da222ec45b0c2a183c2d4859d0d1e000c002831300f62d542d683bb08ba262c5258a3700aa1de44bc856b0ad21e6417f8bee92f306741078f7d08663e023ccc19d14de3d923bcc985129615b43cc445d88b6185430785a90b3a1a3c0018005062601ec0ce8779145225e44e9898508ba0bec10690a093a725e422d87790626000c00285a900f6084c5fb8a2892f3116c3bc8a29062625f42c18b550b3a0bf43618003000a16a403d86150c1e1a3c2d689d3064a1ccc2b68153124220244bc8213016525e63cc811d133a2f1c4a585ab128a02540fe89ee92970be47ce47798b3a0c4c5aa85ad0aca160c17e86c3064a19ac3bc892110122d542ce8313000600142d4807b0c2a183c34785ad08b60eec4a58979130a2c7c2b582ff0f31274e19286150ec217d43358779124220244a589d3131a28e402a898493a70c9439c897992f20154059494b88ba3f1402a89788beb28a4526873908ba084c5f7445d833a261410690c488b716741898b550b5a116c2b3823688b716745aa83130aca16b2189cb5506250bf65aa82fd0627167c26942fd833a16745aa80030c2a03b416f82a906520bf42b2876685fb0bf45c6819d16aa000c07682df05520ca418983850b3a16a42c1860f0bea49c422e8c3508b629c44ee8a3113a6252c02788e5130a20245f7892113b117d620985f493a717dc59e45f5833a2d5400180ed05be0aa4194859d0b52001403d85f513a630141098bf797ee2fba602ca370cd628a25fbc19d041e0bec7bd49d98eda27625f7c19d041e3e124ecc77505f63e7a4e9c5f50c2a183c2d4859d0d1e000c0ce8b5501da0b7c15483850bee27544f186650d6a277a2fac6150c1e16a42ce868f0006001403d82fd033a2d5407682df05520ca41c285f70bea27544ec89d1130a014449c80d3005e274c1cd8b4ba2720bec87f45f58c2a183c2d4859d0d1e000c002807b16aa0bf40ce80ed05be0aa419483850bea2fbc51480551f822d2c3ae873097df17dc4c2804f00aa251459ec10d01a52c3e0bb8142930b3f1417d8f9c85fb2e340ce8b55000603b416f82a906520e141bc859d0b52183c002861512e626144bc859b24e201ec3478b0f0aca0bf42b3879885fb046417e4799833a29bc82042fd92fa000c0768bef167a) (q (ReplayFast.packedGroup 6 0xed430d8e99267e4c1c28084d7074621bc8c1890315613a6e1da861b0c1e01140bb929f1d3617fc74c4e9b876a186c07293071d334c4c74bc6c10d76457265bce95076a186c307931508663a1c36086bf0d76457499f93070afa14048d88cb720613a561f983b50c363a2c7188e81262a18647d84e91886a32cc8dc93109cdb32cc7364e8b8d821afc35d914d1bba452a743c5211d221d72741d2ad035131ce1f983b50c360a0c7418e871d1631cc7188f7f052e3eca639c3f30c1a182c9b58c73262a3ec2745c61f1d153a462198e8f89ae13542aa91aa9d173a1c7418283076a186c74582971d123a3c30c93151f813a3e1ef860f1bb6186498a8f4a9d173a1c7418283076a183c74483df1d16376c30c93151e413a2e30c93151f053a1e74182830e960ed430d860f1d0e187c74582971f02376c78f8e8d87be3a22745c74b0c1e221c7dd4e899d0a1822743ce8307e61d2c30d8e871f5e31ce00b8c729d0b22046598e8b078d3a0e741828304fe3a247424e8b8a024d0c1d04e89850609fc73f4e87a2860a5c8594e858e964d245ee4e8385060ed4740c435262506662688555033139561ef8e549cff08341e74e7d870a0e2c154412f8016043407680f102ba04bc1548e6385aa03f2064c1ef01912f961ef8b03887a2c0a5f0c6bb0c112c0e10b8eac8163220465983c501620e7a0d9c1b3171d2b7611e917e876b18641da874b16062f8435d8add0c3a187c8548b63852e2cb2581c61d07e6449256ec74b076a186c8a8912d0d76488c279857d15ba13423a5c57b1cc613521dac3b50e962c0c30d86230c1e006491184f3253e1554268850117ca40b435d8b6295b718244408ada9cf7183c73d4b038c3639f43a58ae18c12220457040c98c16074c307800b021a03223a5c3b50c3a0fcc30c912681934a7c01a8bd101921e921dace811cfe1d2c58188212372473400c861b07e6488c27985550ae6159c268840d0a2210ac21c8311076a13144758fb30082364a740ce7f0e962c0c8e68e81118a1b0435f860f0032488c279929f0afa1d7481a4e818e962c0c41091b91036460c23c8b4d969a103a73fc74b1606473430d88c51cfb1afc35d8e791bba44ea73dc04502ee36aa2fdc5210bf51d2e30f874a9cf31b0435d913c969b4bf448148bd808a2de23a5c61d0c36101455590a7215a1aec30788c50c1245dc45e8881243e2d3426b874b09aa14044818fe3196f4a7c0728b9c8e971aec2aa857d21621db43a5827f0db12d3630784d30aaa46dc21c88871ef90fce28f83f29607186c8c5828f05060a5c58180190c1e488c2798def01e52c0e202860f155644a45818e311f5610e446291b715be472c2aa847900b640540a68b9c9607198c10382171f5600440ad879116062d3236bccb70dad2d8e30491b7110210ac5b183c69cef13cc9834e758d821afc89f4e738a42147c8a24e7189ea4c1a737c609234e39b68dc932e9cd74da40764e679bde03b2731c60d0af601243fb84d29cbf151c0764c73808231ca72dc289118939561cf8871111e4d3a1f9c3f309a929be2dd8a6e9c5f16ec71748e584ee0b5c187466d91ca013c3364e51845e13ec11447f18aca4bba390c1910b221fc20efc1df0e4123c68c2802311e132c617181fa82af165c193815695eb0d242e081748a7b0084162853d0211092e1bc838504951e9613580ce86eb0d8c3d243738d0e32c4345437186e20dcc1ba8af48d4f0c9c3534e4d8a6a0e6c92d4e458022463a71fc51f099d29be378879a910b1b6c398453794de3d94109904088870e0c22142cd8a6e0b32416c5c110850f86416888507c12e765ce929e9c6b168425e831085cf154c17387309c5f1bec3cd4e27877e142a710c70524912b9e2598ae69c3f387c85a82131efd387e107820d1f61381e215866b07361a341da8fa89aef35dc3ba45198a321352221c385066a0ce422181fa9c030ca41aa830e8727156431187b707261f1a6d2c60d0c2249326d0c21318c61cfc1014d7188ee08ec8fd4cfda4f2072a506c4bb1c41009616d82e71a6600924b2c54f05cb12dc1884025804a0bf4307861305ca380470f83108fd736846d289308e5727c4529869514b1148e5d0827b13a50a5630a8005085229445068ba0804b009467e42618a460f5a012c72b05c20b9c130896512b61fac012893d098a2812130c2e50c1e184c7138261098e194a130c2e705c20b946b8829512b6389c502853d05b6280424f872b057e24f4703826122be01fc57a4e2785ce0b841728d71052a0b6c500872b033e0e2c1bd84c5048e381e49e8a09033e00144f380a70382021477c4dc586f6091a6b8c003006a131401d4a1992b2007c49d496585ce0b94395838b06f6067c12382db143235c400286151c0e0f6426284bd07de029c21289651b7e09f45d04965833e007c4b28dc512b1381e307819f000a1854309865307a6131c25f8da1014e10944b289591262371604281ae9433257450c801f098a24fa6b8cd710382009400f89ed098a24ea14ac2db05ce0a540804865847627a214ac5ef06f621946a7819f07160dec14a824713fd36765108dc9127d21960ce819f1b3a218c2f7872b06f607046a782db052a2892431cf271e5a0a5c78d42958f5a3674395819f05b60b9c15f838b06f6091c43289f1143a25941a38255038206447938f2d052a) (ReplayFast.packedGroup 6 0x13442b1850f06212e4e6bc8b6f890203725a9c43d113d2cce25d831096070b5415e8adb86f20aa2561c0171a312ac617d83ce892f02bc21c8496856b009415a8714950310d48de49278fca022a480c10d01f913de00c83b7077212d427b468397b2460c34148eb847a1802471c6bf118921ce40d8c948c031b045c944ef8d7e0fce1588c5c8193187c06441418a42217208fc2ab19c9032647580c90c3603541f9811f09de0044300814120ee40f47b682971605050606a861b019205042fd880511d6047c744460189de004406a861b0192047c30c83f311d641d48209085052e3a144108537035513be307861b01920504475861909de047c0f683f30c16035443985010c020e8426b83b5020a03e40ea81d911c641d478983c71c3600a2471c1410c1e186c06488eb10e6047c2808601073e001c06a85fb100a0fcc219843d24c241cc0218f6c90e7050406a861b019217ec402811f11d6370c26848058d7e1aec84546018c320fcc0a080c90c160354438887722fa208c300903d17ea41d2300c86f2306047c1e344ef80162de4086887303de00d401d84e909de1314428851b0621047e0a083d90c02201426884d70c320fcc47580c90c3603544808927150223ac08f83f30192035481e907311c6217483d48058c320fcc47580c90c36035440284d310e615544808927156241dc81e86bb11c641ec2bc8d8920e52ac606a861b019223ac1f9880510e6186448084d30c1e0f7c7848f150d764c545ed92e31e21201630d814111d618640f685fb2492144428d83d907e60324306860b01aa135c27784cb062220140ea83e501f212fc25c9239084224045619077156241ca561c8eb0192186c06a83df1e2a3c44558c6bb262920160ec81ef1202249c4028a8187be2d4c7844805a07a2014215843d08663db43379072924f249c1ef9077052e40f2493cf09052e3c52480d07507be3c4a428c10d09aa2a9c04785cb14e11fe67428821159118060058600825f03c407681f9025d05061f988eb0192186c06a8619156214042908b6f028241dc83a904d20f21aec14b82b1124e4c5426b9073083e078483d414196de214455885210a22146c280861911d6032430d860d01aa0504086887309ae13bc26583110dde0ffc0ec8037098212ec2108a8111d6032430d80d50ff206a41418297210a24045eb47f9903647348b28e5b0391050647580c90c36183406a8adb02822f943fc8f150d764c54788804308a62ccc21247f991d60f7c0ee87f91d0a09f45614b6f90a22ac4290861911d6032430d860f01aa410481b8c1919ba0ac498a903f25c221b47e5853716fd214655885210a0218641f988eb0192035400580110282410481e8f0910a23d920a0c3f30192035456d8b6f20ea3c3c7b6907903ba085c158814096df23ac064861b01aa2dbc78a8be121152dbe06a80c911d62f9430d86bb052e2dbc5ed933497cb3c4c8438be185621fe25edc5551b123a347738f11087a085c2bc87d31e312b6e1f988eb0192186c06a90531e162f748264ab18c320fcc47580c90c360354558800b00222f6c56d905320a23c2c8268f67052e2f9256dc4d109ae23ac064861b01aa2b6c1418297210a3dcc5efc43d19752f6e1f988eb019203545ef4ab189a213a426a85990c320fcc47580c901aa2ac45ed8bdf9e122f7c81e8bdd87be1aec7444bdb89a2135c47580c90c3603545ed8a81a0a6414435d8a8097b70fcc47580c90c36035456d828f05060a5c83b8f150c120f7c0ee8dd095b7134426b83f311d6032430d80d516de41dc56d907496df23847898b539e2a2b6e35d89269563043455385cb14e20c4406283ff006d23ae30e80c90c36035483686bb0c32187c8358b63207521ce086800b09a6134407880ed0a360ccc2cf82a905ba1bba1dacb5301e104be19982a8823f1354268855509ae46b2064cab10e96047c086800b019221cc56d84d309ae2f741da812f087a1d2c0648ab10746469c4758bda95b7183c2658e6690e73a6426a412f8192183c08f8ddb15621d2c30f8f808193183c08f8b79008a002c0868ddb156231cc3a583b50c36068409784d710e603245b783d90076076456d4b6f841e2fca56dc663073206a4402881b087a371c8b28b831eb921ce30d860f023e2de40d0812f09ae0114005810d1bb62ac4639874b076a18640648fb9204a43b4106823903562fcc40d83d922ca467c01d481f841a23d208fcab10e96047c30f8f1f15b6186c558874b1e8a1aec63983b5124e135c98388e31e91047e40f811f0a022ac43a583b50c360f7c1e38e8510f2469c1d084d7260e32dc304481f956231cc1f9861b1d160fcc3a5881f0c3e42ca40fcc1d1a92183c0d58217110e3eba08fcab118e60fcc3a583b50c364cfc26884d7196e2dbc8a19147183a1db436c88cd103e21cc1d1842b087a3ebc30f8791023e42ca5b7c61b0e962ac499f8cb709a2135c63983b50c12232c74288cd07be2f847a28b6f1e9132de36086bb22ad2f861ef8adb8c323d0a558c3b51d2a32dc7188ab10a421d7499f84d509ae155473d8e9917c21b043048adb1d0a11e41ef86191e052f861da861b1d460f7c5598e8517c240ca751c61b1e9a3c1c74fc6bb1d3711e456d4e998c1e2de409ec13d154d38c635f8ae11d292ac61da8ab1086a32dc71886191f852ac665b8e951d36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x304c687818715f50dc636183ed01ee0d5c646830f00fe09443558ba517662ed45cc8a9f174e2c4c2df85350046163c1b846ab8d5623bc4738bb10bce1c8447887030d4d1c8654c8a8501751c0e3498bb887db1b0c1f687030d4e2ecc34b8b848e0723c45d38ba30d2e2e021f6c917123e11d45c58d1f174a2e245ad8a9f030f020c57a406d898209c41f6806d019e0c44187928f08ca061c71446a79a8e342c66a8af90d5e3602167c77b0cb6188434386e30e5a34542cd853d19d60a941c4829d06620b8433186c30c26314432984bd062216bc1f580310d4e0b3c44c46a7833a01b46fa43eb8ece17243b042cf8e660fac48f8b8b059e251c8c08a52859f1ccc1f5891f1716247467c82cf0d4e098c25246a7930e299c4a68a5f031e129c54342cf9cae03641828251094a25a453382cf1181129625286aa87d70fac47886a714ba2c644c043898e5a1dec32d86210d0e0b8433186c30c7e0e2430b924b009a01b423080710f3e1d8401887210f8625d4499897f0e06261a390ca5714ee253c4fe8703810a372229ec4b5183a1814246429d8c421dec371872d1a2a196c3438ceb054a0cc417086630d861ccc2688c510c2e18c431e8b950b361c0c3b0848d00622c642f0849f09820a7407b8357061e094429e872f189e315c61e8c3316da2c8c3d68535058a312c2df87208e5f23c43538b688a7b247448f8cf917161aac61d8b21157e14f461847038cc61ccc47987030b9e0c44983849f0982395c14ec72f0bb20a7447385e70ee6312c2e08bc2853b0a742e08abd2302312214ecbc1053a2eea397c72f16ce30e455e8c49188e312c2cb853505e91cbe552872f185d2a966268c2c8e5f2a94478872f122e14d423a8bbd1856324c55d4c518ef6196c31086870c260bf432984bd0d963aa41884c2f98a21a5c6174c4d8d2e3132552c18d03262a922cdc65b0b352e569968b3f86a60af2018c35500612c9e1b280aa963304e472b46af84ca1aba543c52d0e5d296e4c689750d3225fa478c58f0ee51cbe3d7858f0e5d211e1ab8d3e8953170c254472f916e179c3b9459b8bd6166c63a470386c600c2357c2c3038223c22f0c59b0b8a0c42270c5c502050da62708310854b196c310877b0d121b8c67582e1054a1234651835906521aba152c6210cb60da430b82fd033e0a942808847061a1dec34484bf0dc633ac2f0876106521c0c183923306ae040a381c57702720c442a980ec8bc3140432d8621061a1dec34484bf0dc61724397831086d3196c310877b0d1218e437142a58cb618843bd86890dc633ac17082a506d2123465183590d5d138617e861686d31c0c2958ceb054a0c3432d86210ef61a2425f86e30cc6166c18885c506d2296c7634369897e14ac2cd83110aea17142e58577183a17842ef86c30e6614d429c8d4d0ee6247448f892111421fbc40484e1073211940268369172a03646d78b2716322cfc543808304ba02e25cac647172935363238d4c8e0733ac1528ec9061a196c310877b0d1212fc37187030b361cb418847038cb618843bd86e30d861ccc2468ca306b21ea438287031d8a185a764c65b0c421dec34486e319d60b84764848d0f3e1abe357830e9d93196c310877b0d121b8c36187330b8a3b14763c6390c2d3b1652d8a6b13b60c946bbc58f1aed12be12f84af0d553b0e2408e4e9d834b6437a4ebf8cbe15e42104ebd9ea6084c7f44ebb9eda03547cc4d418e0e2e6a38dcd59047a350441b40138086004c38d4eb9854e4742092c26906b6049248cc15b24d11f1e5c191671af11df68cb916723b511a63bd877d08d10f4624080010cba1f1c22683d907a2246275bc10d1d613ad60008eb38c4e2a225f3d1cb234e016c1d1814d17cd319e49588ab0a15041e16584df020e229a190c32506420c6c6334eb1800200da5b8c09516e139360c988be8b4f169c72646dd866a1b72726c67b08c52cd650a8a090d32279a576cd870346279434c89d69137128c3d685bf113522ee12a801f269522d653880fe895312a42c68e4c9137163429a88bb113622d2542cb35150a2bb259ac023003e2cd2757cfb9041e3e02756c757175d1b7617086dd0551116e1a8879a82af116c0ab4eab884a15d44b24ea98b9e1232753c4bf06213a964469183250d3a8e222831099d718846754e998b8e172c0554839857620e2246c65b09193a563a58ae49d171874572460d87164924308860d1b4a09dc32a4e85808e1efa73dc4eb062119b612e866c8c67189c57242618c660982733c37b07060c2272dc4b7098a02923b2c60909021d921e1c48708490eb631384f107660eb41dc43a187be0f0c20785010aaa0e8426b84ce8ae715cc28c4e318c260bf41ea8cb90bf20c4270dcf1108663c4a700c2f923f530fe1218c3e9b8f17142c04d639c020d840a14d499a1a0344692c4c10d15030601f80c0978b12745e28b7a9a330ac41e54ccd999a20ca672c5fd24ad01860f78060992b172c9ad4c8989aa1344642c3d71972171c2cc8c8906211c7618a827b0e3a215c1804c7384b60c741bb464386aa190a3e8c3290fa1141e43392190a0d30762e384b5062130662a7873097e7187c0ce924297cb010c3df47a58a963492048c62d1909018631881d307fa003c42080390982358c04880610f492f8635b81ea8ce710f4109867297b711e41e24bd789a6) (q (ReplayFast.packedGroup 6 0x10443b48353060e04640a2859b142a27fc53c82c9069a1ecc0b8881518e6279434280710459039e17e861309721c94323878f07aa19ec0734123833a184c387832b0dba009438b86ed000a185439981230ed20cbc1a9830702320e240558371166a0634368859b14b227fc1a6808702e2205422d89c9059212942d689e515da383c639445b86a615d21c4c19f000a2114052824886e3267c4d686991325048e30987170572048a131c9e713621764131825b13f216b44e5412386561d5c0ce86130e1e1b7401287170dda067c399837107120634368812308c61eb41a8845b125a249440a817500fe092452d8b3506760c3c12885d90d3228ac6d689bc8bb327ac6d689b088c728e450a898d13920d0c18a833b0592118c2d688030b7f27942bbc1fd13fd118e52c818d033e29e438f847502ea01fc043824913fd048e1c4832b0c261c3c01287170e66048c4c6833b08c60c3a091c6d10c261c5c376835108b624b440a817500fe048c52d833b0aeb23942524389833a184c387832b0dba009438b86ed000600143998de7134626b44b7899f132a0d142dd833b0f360c3c4928389131e118e472826909490e2612887ad068a36b40c98693126a09e44d343718c261c3c07f832b0eae067436e86ed00060014399814d031e0dc41c487ad08c616ec2ba85bf1bce0d143cd89250aee03ca2dfc6ed033e1ccc1a8845b023a24b451588150d3205d44f5807f049115de070864d0c8e26544c789a704c636b22bac7330dda118c2dd83710c260f5c00180050b36379c18c83450f3624a49148aa702aa16542c8899d22f226821c4c32b0eae29b44d68a390b7a0d0c18c811d07120e762ef85e887131d5c51c811d068629b42de8171102222ac376850886e30dc453689ad1472296452185bd068604741df852f02e2142c455881086e30e242318371144e0e744cd4463934628bc1cec11d0b350dc600180050a5e0dc46f3899f068a0efc633879a86e314bc2cd845b023a24ac51588ab1c4d0cae309870f0e2e1bb417e86150e661d843af835301fe154c1958c1d06e204e41ce83890aea118c5208a6b1356295c29783bf18ce116a2bac96f13060e246b9897b08b614bc63341398272378a1c4c5d90711118e1b8861305fa18543af870f0e2e1d841a980ff0aa60cac60e86ed0e6605342cb839d08c60e262ee85bb0b7e0e2451e44638c261c3c30a87610ebe1c5c1a9802501fe154c19582fd183a05341ce8597064e063c1b887ad0dda1ccc231859b06a2116c494892d0bce20543bb817502320c1c69f838500fe198c307819f033a184c5f892df1aca194c34c808103f600b44a344639346267c1a5899a873b0bf460e839d0aee15d41838d3f070a12f417e80030c1e067c00286150c8e1a241238c9f08c602ac1d2928f16b10dc630982fd0c2a1d7c38787170ec20d4c07f8553065630743768a6d135a29fc52c85bd031a1ebc1b88307065a26342cb834b148612f41d3434b8a5e0efc251834a86e31ebc17e8c1d14b215dc09c839d06222634521849f0b2e14bc1df834b998e219a195c6130e2e1c3c01286150ec20d4c3af86ed0e660cac1b88385060e046409c85db0696166c4f2898d0cb229fa2edc99d149a166e36883510f9d14f6334866b14ed0dc630987170c2a1d841a9819f048e1f44387802507021d7c19580ff0aa6155417587330af20dc41d344a58e560fb643d86990d2e29e21c4ca4f133e14f452c43718006001403d80250dda183c5728aa724da0dc425d80ab01950dc63098cb9093e000c002807b0c1e185434780a3049e2cd41f6834707120dc42528699149e267c29ec52f0dcd12964e489e514fe287c4a843ed949a27bc34c8a4486e30014051824f033e0e241b883ed04764b747fb43ed833e40748128d711ff10e264d889e7139624ec50f89fc86e30dc40408085133d0dc64a886991b7d0da60ce8b4e869726444d5865912dd0cae69f832b02722dac1138312868f164c2ca898a854b1ecc3d88a7481cf001430a849b1656093a018c77b19d6188432d86e305c20a94198803104e60c3c1a38359091a039c2e384b90c72185c0cf82fd1b2e0c42073c0310c421dec3718639006233ac15282730c421dec37182e106620c3c1a387d106ae0d2c07383590cb60b3c33f86630d86185c728804d00d2296c0c787c314c6290452b8a4b113629fa1a5c6210ef61b8c3238030868f196c310877b07d61cb431c86ad06d10b3e1b183550ec1039e3bd8ceb054a0cc4018867f01ce00140018b6b00ea036407e40e7806218843bd86e30cb63b1a018c77b19d6196c31086e31a2a1a1c396803107d61d9c3b08cdb06fa0a94198846101cd0a762e58357027e06220c3c347069633a2036c5cf18dd00c63bd8d150cb61344018848d0b9e31d2018c4d10c421dec3718ceb05c20a94198865b0d0e1cb468a859b0a7a00c403682cf0c2e18c45ca863d07120a7433186c30e6617843ad8b19093e4c1c1b881870d4e12942c883ed01ee176c26f88a7114606c45c58d1f160a339c45d8b428bb714e429a8b38894b352c6c68d1115fa1abc66c43ed831e1b0c2c883ed04c6129447788a509be14d434b8cc487db30846a88b0519ce36a41a680830a6a1eb441641878cc6165c3898917123a247c23a88a11716211c68f818709be176c29a8af11986324c5ff41879af6) (ReplayFast.packedGroup 6 0xb6415e870707c60cac0ef885d0eba0e7421d815912de262c2de89890a12486447e864501c225da21dc53101b626221cec6131972127c21d8319088616f408e834302e22044455839d0a11110e0c7849f135226ac3d885310b2e345c2dc899f096a12e425d824f133a269c49a807f0cca01446e4443b831e266451a8a370b7a1ec429885971a2d0f8e019819f0dda040c61a80fe8713183c30a84b509721a1a135c26b04890cae195810286e3067c0028247049209ac052432ba46200cc1af82fd033e0af407f879d18fd077e01982fd033e040c07f835f05b20af43ce81df05a30dc418841df8066040c07f82d9154e0d7c0cf82bd0dda1c1c53481df033a0b440fd83158c1e184c32a84c3085d0b46168838513ea268c001860f000a1854472827504de299c4a480a313b62d2c0408a470d1601dc33480531ebd0b46359842e83bf127c155819f000a08d41248125048e09ac03f8e5b014a26fc1288949147a11bc16883e30a76008c62f81de84c708f4195403380660e22059c9ff0de227ea038ca390de228d2019c43b062a02cc3688071033e18540ce8bf7020603fc16c8123057a1d8419e837906fa110c3bd822b08c6138c13186dd0066280a131c4e3051e00cc4f589d30d2a28ac96d8a3280671eb40c682f902e2204c23a87ef1716142c13189cb24da00cc0168649003a27b449d89f9095e097425882130179142e0fe86990d2a275c96d89de89c716fc51c446388c6138c37885771471138e51a81fd13f5110e0cf8071020603fc16c82bd06fa0cf40918bf708760c5405986d1031a06741738b0308862a9c0fd850b0f5a1bc451a89fb138a0be4271450b831a28e44ff8a7d13920be43d884e384aa3b7c6d64443942a1bc4508443b80e202cc18a83890876040c0cf819d18b203fc16c82bd02462fdc1be84430c1e4cfc26884d7154e2b9406d81fb0a16424481c84e3147204744c6450b833e142c8698f27219647e41ef93868a17138c51c898d139204740ee8f0c89c71bc411d89fa88c7279437889e0888718543b08553110a134221dc389062a01c40cf8615033a2fdc08180ff05b2048c15e87610ed20de41be834d213a10ec4ff86f113f60b9c3bd91090456083c4e5443b833e08ec86642cb8c260f542a782ca871329b4038861517ee040c07f89f505b2048c3b08a2f03fa276c2d6869514cd0dc608880fe8657067c11d8ff0862b040c038832b033e4354059873317ee03fc16c8123062a049c3c14315833e03fc16c82bd067a048c368800520c6166c0b881431472203c06c8857142a0c54180434d8c260d32195c32b09a10d361ea855105950cae081861506561d840598071033e1ccc07f82d90a9a0af4442833d01aa1b442cd817114da29f4408853118350cae03880e6859b036c0a242cb85fa184c65c890907ad02ce05989a1135a268c2dd80710c2a1ccc5fb810301fe264c16c854d069e048c3b0888513521bc42988a6f183624aa059c0710c2a0b2c05980e70ed10b2e038861501ce1d82091c19f167d039e0cf8d088167268c29689ad0f5a16ec00180050e661d5c6f3834501ce26a43788a6f125224ac496922924b2498c166899501fe0cd417e819d05be0364154896f0d861dec0c783190b2222fc05984e3093e013421d839908da2672073c9ad000a000c3ab8de7134601c40cf819d004a039c37d8997057a2fdc07f837906fa264c173877b045607f44c840e78e6626b44d185bb000a000c3ab8de7068a1e6c496852d0f5a01c45fb80ff1326154c1a68699133d01c600180050c261ccc37687170e1e0cac0918071134626b42dd87ad01ce268429682cb0eae379c1a2879b125a116c1a6c5c705fa3074188899d093e12ec2c68e4d12690b2e29689ad0b7618543998769134a0cbc1a983070b0a04642af8c1b1161039e03889ad134616ec091832b0c261c3c38b86ed000a18540738769065e0d4c183814502b3036c07f40e78a961eb40ce86dd132a0bf400180050e661d5c2e38c1d1bce0c444ce8345062a12e425d879b134e24d4494892f04ca064c9148e4302b20b2c4b780db12a901c609186130e1e0bf403880ff0aa6039c2e38965062212e4012860f0c26194c553826924d9039e37686130e2e0cac038835b01fe4d0c00286150e661da41978307023205142cd80e682df067c243824880e3048c309870f06560bf4307819f0c2a01c4197876901fe171c2a98965062212e4329810d088501c636881230656184c38780250e2e1bb4002873300e205bc3ab8353060e0c3c08c814501fe0dc42cd8a7313fe27241a6827502e2028c407824f115e10142b0858501cd05be309870f02460bf400286150ed2171c4b283d508b60c4425d80a310ba093a038c091024600141b886130e1e0cac03880a3097601fc0ce86dd004a1c5c37682fd0e661e3c1c4816f195e171c188845b8aa603fa0b7c6d1031a0d4c183830f023209c42cd816f142a27fc53c89e5102a0b241a687b318e50e2625d82790e520c3c18883530b8e32ba1b8c6d10246184c38787170dda0bf400286150e660ef41ea89650b8e1da41a983070232051407f859b14da27fc1a68171102222ac285852d01cf036c53240718c261c3c195812301ce076417e860f000a18541278071084e3aac32940718da20634091819d0c261c3c19586dd0e2e1bb400286150e66))) (q (ReplayFast.packedGroup 6 0x1abe001854901e11a6e2a4810e8c7318542e585d70ed115de16e80ea830f083c2198b7c8183061c3598639098e12e42f7803305fa067c0028c5901821e3c1bc8247014e15da060c187098e12e4060813f006518e635681868bb306746a9413f8c2a1d841ab813e853b19940754187818200cc2ec8186827f067c00286150ec21d7c09f829d268e029c2f2c385048d14f60ce83791801061e0c384bd096a00cc060853c8bbb27944ef869313ad14f62ed83e30949061e01980c10bca00942fe86130e6618e438b87310d4e1a6c355819d0c2632e411680550a7a387c38b849f0bba129425b86af0da229e4533894d147e29245108187130e1eb42dd81930a5e38bc2ca8ca48da319a4526869513dd1abe0cf8fc31f1e3e7415888648bbb067c0028615033a09242f1807f084a3abc23b894714a629143348dc88a7b27944ef85dd0d26178c4eb40558a7a01544ea46ab85fa185433281650efe0cb43b0469b8bde000c3078005033a184c03b8075066e1994115837d04de099c0c48653096e029a31cc5e5004a00cc001860f0c2603d431c869b096e00dc59e86528d4f183c30a8d068d3700cc06085e506ba18e42d480f50bde000c30780050c2a067405381890cca01d411686870cd71b7407546658c2a04cc09887688c731794019835d01820bf4307819f000a185434586390cca029c0bb8247070a48cc3b0878f0db61342332c639018219660cf86458492129231ec33b01d518e6019835d0c2632e42f78639049e2fe40c44639800600cc2f2802506ba03d425b80370c1e1854345819f057a030417e819d0c2605dc048865303f60e1457745e3833e178a2dec4b7000612ec01c85bd12ad179606080330bca12941f1842e8bd307742f3c20d0ef9179625b85de8bc7028412445df8c1e184c32745dd93ca277c34a89ca8bb312ec25285bf833e0d84960459786ba33d21f1c19f06c20f8a2bbd33f0311030601985770b7e0304383933f178e10bc3078613024a165c30780050c26029c25b864e8b7b12d46f58dca8abf271449b89571376270429f855e80ab14f402a89728b57409480984351ebd165e262864e818303043a884d48a7b165c027853c8b2f24cc029897c8aeb24fc13d89408abf064c5a844e3928e064c271454f849e294c5108a33141e09ec5d040c181822fbc080418f8c2a04cc2af40c18c2616fc001860f000a067406081d90aea165c0c7822d00ea1314329418f8b7e184c06081d90c1e063c25b86528a7b01544a244ad83b2176a1c7c53d0a9d0d2e0cf819d1f1e3e0c0ee8eee831f000c39980330b7e184c0608597000a01ec2ba8cb90c2a067421285bd098a0e3c0c7893312e625fc4c58e1f00a60c9475784790959063e30a8005084a0e3c001807b033a01541a58615000a10941c78055000601ec399818f0cb219ac06a8f9c831f18540028425071e000c03d87331272277c4eb818f0cca1d6c7dc840713b901562d58055127116f630985bf0182076430786528b2f0764309860f068d15d60ec86130c1e18543438347897a194a060c0c10eb61352060c6130aee1c542df803306ca32e417e80030c1e067c00286150e661d9c06084c5096e12f4755868700ea0e3c0c7893707c615d20c7c6150c1e1a1c0ce822d068e25cc4bf8e1f00a6063a1a3c6150c1e1a1c0ce822d0b560d1c1a5c9e30696295a1a3c6150c1e1a1c0ce822d033e0d1c03f8249178e046432c89d7010a272a1c7c6150c1e1a1c0ce8003000a01d41168945148a25f43fd85ab0697387c0c7c4771d5d030630a87670b7e184c65c80330006001439980c1096a12ec1c48075031e01fc050838f069628a44f781fd0ff50d2e0ce8003000a01d41168575069625cc948898b00a612b21a5c19d045a16ac1a389e3146e14f44a58536868f067411685ab068e0c9c25689df13a20d2c332894a895b097429e84ac8aeb0674116893b128207f449c438f806603043098cb90c2a1d9c0bb818e8697277c4b985ab071d063e5e3857f049d030630985770e2a00942df86ed018213040808321138626fc4dd89bd137225c43d985b9068e063c1a54321833e067413a802d03f503063098cb900660d942df80c1000a029c5e381190066184c65c83650b7e0304080810d0641142e05e826504ae27e2060c0030c1e067c30a8247049216a413480c10d1216f2190c6130aee1c5401285bf00660d9465c849f0006183c0028615033a1ccc0538bc70bb20c3c12885db04de1c9448c86891cfa14b40c984e30a160c842cb857512e5142e0ce8a6b13c6142c52045978b2e055440388090fde24843bb8d65010a1a5c05c804f13bd176e30786130ca51766012860f0c260e149368652856b184c15a45bf80660d942cd8005098e12e4053933f178d16f60ce89bf135e26f428589b88b37067c13682468aef00cc2f78cf0821f000c087810105aa03c22bac03305fa18540ce878f1c3e35cc0b28ccf0abf04c43b3454f93be19944f1452d833a252449c89471286142e1df8e1e88c7286c5248a2908c6281a221c5e30bca110a271ca1d14a628ac50484638f66110e19f871c855f0abc680443b82a6165c34d43e384d2091a1cec39d1326021449a439d810e020c49d432b8006131c261803883bf001405184bb015500ce01984d482b327ec52a869714e900ce019875b0ea2040c0cf835f01fe) (q (ReplayFast.packedGroup 6 0x6741168685064619fc02882fd033e00141888389014a09240ff867d06fa34fc0a2875b09490c8e0ce822d012a1a1417e861504e2130433e83eb06210ba601982fd0c2a12f43658d9b06210abe01980030a8203ca04ac19d012a16b41398b6b0cfa37e419881ff8c2a1d9c019800303fd02560ce822d0066183c30a8373012a17342e784a4812b184c0ce822d0c2a183c34383391ca20e2c353803305fa000c04a8311101a151c1da4095833a08b435386130c2a183c34383391ca2025401940819332250404089ea812b067411686150c1e0dcc137838b05fa183c30983150ca6388404a429d873a08f44f841ff899603ca04ac3970949014614e80510066174417e82af0622131c04a81ff16e22f1c25241ff8afa07fa157c51100650a7602884fd05fa00cc2e88051012a12ec18881ff0afe0a720ffc0510066174417e800303fe12ec18885410a8e03b400182fd00661744028809503fe12ec13583110c2a01ac337829d8a263392135c3110a8e0aba0ffc0330ba207fc30a80330ba20bf43b4829d0622014404a835704d6131c25242af819e033413a86ee84d7067c135429d853a1994001803301ee1504076429d812a00cc2e8861503122f1c1ab8768812b00cc2888094852b1e046fa421f8a8e1504078409580a2025404b80330ba20bf418884c7094a00cc2e881fe80a300cc07b8050831f3e0c7ce82971f8104fe49e8dc9141d014601985d10c2a0674028813f0f3a1b74580818e827f04fc001803700a2055e30786131ade364205ec19f1eaa3d5c1588f6280a3000c078805102ae199405e833b027e00cc2e882fd101a087c3c78295004a388214ac60f0c261ab4327421f9ce2055e01985d1017a014419d8db10ffa055c30a84cb0ed207fe2908cf0817b014405e8aea831f1f0c3b0415786ae1dda05ec033031e1854265875f0ece0d943bb4051800603ac002800300a201cc03a82fd017a1a1437091d4817b013401985d1033a1ccc05e81190f3a1024394854108c22d5c73e86c319e2055c38e86ed0c0502f601980030c2a2c043b08767178e02f43eb80ec817b067422c84b50e422d5a028c03305fa000c30a80510cf22c0473580bd09961d9a05ec00300a2067433c813f006e02f430786130dba19520c9c60f033e067430980251ca5056601982fd0c1e18543bd8031061a1a242a08ea6817b0bf4001819f033a0b743b981fb1cfa1b7c7354051800601443ce80ea80a3046409f8003006e157c3998159043e01442bb877280a3000c01b8193033a27144da89b912ae24dc4b887b105a6008425880bd135e014411640bd833e0c8c12e804f017a3ba41578eea80a3198c2d6867f138e26ec2c983270e2601440ff421f827e183c30981d90ca905662ef813f827e00cc3cf80f70cf104fe14e821f0f3e00cc07b82fd0c2a2bac09f816526ce4b3209fc03301ee1e7c14e85d105fa150c18884c3027e0e5c25e855f0e6604640bc81770cca04c415281930c2a0014212819f0f5209242948159052a153c132846309c62d4429f895d12b6110c4af429d843e1e7c01980f705fa000c33c813309964da210fc79f006603dc30a800505fa17442a18311097a000c03a8077066e087c33293470ffa132c3b4421f8006001401985d105fa150c18884bd00ee158410f84c30c2a183c343866300ea0cdc026813f0f3e03dc24f83970abe1ccc1b287530ea20c3c174829d03120f8c053429d86ca03dc0c98615000a10942e8819f023205dc0a387a90a520a542a7826508c6138c203829c84cb0964132893a853b118c27185870b660a7422045618006001401985d105fa150c18884bd00ee01d419b8397033a14f4115872102b6062214ec561115a225209fc00505fa00cc1cb85d10a860c4425e84c30006067409f807500ee0cdc14e853d04561c840c48d4f0cc90a7601280330d4e1484924413f804a1e7c01980f70c2a001417e83970ba2150c18884bd0986000c307819d0c2604fc34386a70d160dcc3c08e211ca2029c1be829d031104fe3cf803301ee0bf41cb80030f5e0e143e7813f0f1e1aac07547cf8f5e0df401985d11a9d1ebe01985d10f5e1f0e1b28d4e8f5f00cc2e882fd0a860c4426183970efe12923cec19d0dba009401984090f3a38823cfc0330ba20bf42a18311097a130c1cb860f000a18540ce879f0f5e1a9c3458e7d248a0dec0c4877f014d1ebe3cf80330ba20bf42a18311097a0e5c0018005033a1ebc03b853d16ae1c840c447af8f3e00cc07b8615000a0bf41cb8003033a1ebc05381830efe39f4735877709964c0a3d7c03301ee0bf41cb85d1000606740c48bc706f20dec09f82a902ca1b8637080ec8f3f00cc2e882fd0a860c4425e84c30006183c0028615033a184c7388e7d0f3e1a1c34583351b2639423cfc0330ba20bf40bc8e712646102429087a88f3b000c0ce86df0dba063c076479b80a625e41a5415792d6055c4a9477f833e0d84123455f81f600ca060c9bd18aa157a019c0c105fa00cc3becaad06211dde0018307065a0ca407547738c1e184c6c7472f8a961c9e39383b48e5728744f4869914491ca600180ec8327064c0c889308e4300141388267014d1c7653d815713111c1e2a580ec8e0704440804639833e362a019c0330c2a172c2eb86390ebe0d5c197817b060d1b9e0bd83108da31fac49b8dd912ad) (ReplayFast.packedGroup 6 0x361c4f34069805a2f340028051015600cc17e8613053a0e740348263081227c41e981170b9e0abc05e8261065e1e3c331807b060a09e41f6407b800a0144055826300660bf414e81170b9e27fc4f8838b004a33bc4fd804d08fa1bcc695406980a20e7414e802d000a02ac001819d00f60bac13d814300d239f419985d90552056c16e8bd1019501ee016823d00f504ae01789cb04a2096c12f8305136227e40fc8d0c80f701444f889eb053a2f3401982fd0c26120423e807b055e045c1e99143023b1aec8bf407b80a20a7400280ab0eae1d4c2528d7f1b4d00b60028051015600cc17e80030c1e0674309807b017a00b408e829d098e343408b83110a8215142a3812f0ca90476016807b000a0144055802f00660674309811d1fc2098c7e789cb132627ac095820f041a27dc8038f5726e6102426583d309860f0208ec07b000a0144055802f023a087c4e5899313e227a42e08349031a0c5c0cf819d05f23f347e58e0902e60ab4104927e843f067c17c819384763f3208ec9eb0476067c476402d80f600b4252811d000a0144055802f0c1e18540ce8fe104c63f3c10f89cb132604ac10789f7200e1d44344411d80f600b40c98051005e087c08e89d703fa27c208ec2a5023a269c53a89df144227e40c685c106920b1c18b825319ed047634b89cb132627ec4f4831704be06342e08349058e09ec1bb886b13ce20544ac817301b204744ba421f946627ac34b8a2a832700cc0128e21094900b603d80bd00a200cc17e860f0c260a7408b802d0326009471083670ca609d4187419380a200cc03d82fd017a0a7408b85de827f176407e402d870a184c17e803300f602f4028829d022e183c2ef81930ca600b407e41178a86131418840bd806618542e28d7c80f7001402880ab005e00cc001860f0c26045c05e813f094a0d646a78307070a0cb403d821f19de193a10fc003000a01ec055821e827f00140558003027e01ec6d3821f853a01547ab80d51ea104fe17e8003000a0cb4183816506f601dc1b484c7043e0c4205ec11700a200bc01985ed0b9e0abc197830706f602f42938730817b1294002872b01560bf400186130e2202f40b280771a1a043469940bd800a02ac001807b1b4e0a7402a80bc822f00cc17e81170b9e0abc252832f0cf61e3a08bc05100660bf406884bf094a0d646a78b4a81a30c4404ac54701f901a64f38a09010e2652017c05100660bf40028615012a04fc1388069022e0e5c2a184c5062217142e782af0ed2051419c830724660d5405580d1005e03f21cec997143a021c4f44117812a04fc1ce80c70006183c034803305fa067430981170ca6193c0168545062219ac15744099742098c4f84117812a04fc1ce8033018e0bf42d682af062201a42a08116873b025409f839d19da030c0018069006618540ce85a906f614f41aa8363059e1dec3b492450fae03ca1cec13f073a025409f806900a200cc17e8003000a077c05585cd06220fae2a08e5e873b183c3098d0d0ca60d5e3078613167a009432742658c260f4c0cf822704ca0a441ef832384763fca148c19f04763fd2132ca3f0d2e28ea09fc0510066000c3078613027e15142a38543006e195459e82d701f9089e0cf823b1df1069630786130ca904fe028819f000a06740d2813f046a08f4051814784763f7a09fc1a50066051c2d6860f0c260bf419183970c9e067419c865304de08ac3bd8589004a388459e801d0cc6173418884b5093e1b740ec846f012a0134280819f0c2a0994321824902de1da403f84910aaa04fc6ce82271092425c1ab9090844f067485983572139069601981470b5a183c30982fd06460e5c327819d0672194c137822b0ef616240128e21012a089c19e8003167a00dc00e8663000a173418884b500ea127c36e871903b21dac026820700a2067c1ce81a507d60994321824900fe04fc6ce829104f60a4c2ba8415146509964fc893b13de09942558c150a150fae0cf8005046a08f405183e184763fea1cec2fd0066173418884b5072e01440028615073a1ee43b483550146093c06d83bd04c6264c4fc893b13fe27b44f789f30b861ecc29a83e0873b0bf401985cd062211bc0288501033e15543ab8367046a09240b78491073a21246e69106873b067c86781a708f6103a1abc27b23f5069635d82970daa0692191c1470b5a01440cf8005014a092425281470b5a00cc17e860f0c26173c18883230992193c342853d1a9d0c8e00282fd0c2a00cc0a387510f72173c188875300a2067c0528249053a0ce42d68095009a0ffc25e835706f631ec19143578066173c59e842f1c42353c353853c86470fbc1ff83d9033e06741c5802504560c54331916b0a9e372449e8dbf0aea2e82174cb7f05124a9a0a3c09505fa000c002819d055e0c440a384bf16ba01d419b86ad0455051e17e82af062202540288033033e0014174853d064612d405281471696353c2524323812a0abc174853d0066000c002819d00ea0cdc115826f0272353c21741398c2a1d7c09c876085d3183c30a84610d0d07fe001821f0065025604a924b03fd025604a819d045a1a14174867f0bb50ba6019854305d107fe019819d045a025434282af03fe0c8c6fc837d1a9e09bc33f842e8647067411680950d0a18543af8b190ec10abe01986150b8a366a0ffc2af012a)))) (q (q (ReplayFast.packedGroup 6 0x7fc11a829d010e13044ce41a582ea08f4028802f005a05d417e831102b2063c0c8823503be067c0d284c1148a19a411d8ff8834b01440ba823505fa0c440ef8147005a00bc0ac818f032213fc12c86a5093e13244a38467009a02e45d888ef1476083c25741918d2e275a0c7c05102ea08d417e831103be00b4017815903b200cc001860f033e00143098191043e094c32584b9098e0edc1e9829d00ee051c0c789d7047606ba0c7c1a5148a063c4a34253846a077c0ec82fd0006183c00289a713be2924129839709760edc03b818f1299094e3098a53010e051c0d283ef07a5087e11a81df0c2611ac25f84bd0982294c4ef83d3053a07fe0d28146832300143df4175800a1efc0ba802d006606440fdc5ef0b9a17142e7848d1a3a12920c8c02f02ea272c016805105fa184c188815903be064426284c1098e12ec4f789f913e20f4c33481f983f2120423e914083f306740d28fe88323077c4e5819d0c26064423584bd13e20a741e981a51fce11dc7f241a5834a083c80e41a5841e2c2a0c8c93b13960764001860f000a01dc4f78a8f031f014c0cf819d12f23d7c7c18f9d194e3e3a0bac05105fa000c0cf8005049209a408e824706aa02f41888e5b018a499209fc6bf03d503460c6819112a9013e0278b550d9a2842060c025249101ee00180ed01e60b7c1b440698c1e06741c78ae500d21e6458e8a97052e10d489a4069833a063a027c6d316a900ee157832f017900b60198003005a013c64180d106f60b64034813f01a20e2c0cf837b048e00b416c82d7070600cc2c4802f00a20bf4001860f000a184c3c7807b007619541cb8117015602f4067928b060d00ee0cf8247005e014401982fd0006183c0028615007602ac6a480cf19921bbc03586cb15a602f201dc2fd00060e5c2e6803b1992034c22a8c5b092501ee068838305fa1e3c09f838b033e0dec123802d0066320c027807b0cf612942e681ff062101ee02880d10716067c1bd8247000a028c01682d705b2000c01a813f070600cc641804f0b1200bc17e860f0c261ccc03b8655072e150c14e831100f6171405e8307023203040ba8a19028e07e412d86bb0d0204aa0bac19f033a3bdc7728ef91e0a08340b2c6bb254d04fe068802d05ae00cc2c483148273116403b40d1806600b4641804f0b1200bc17e8003033e03441be8385057a149c07c8515062204e43c780688273183c30a86b116961a2a068c02d0c2a034418783530ed200cc001819d099603e41da412f8b8605d2068c02d009e00cc00180f90c7a00b41bc803301f2013c0018069827203aa027c033033e18540ce8e7d05aa2c0c3e882a90e1a0cd43b0402d80d20bf4019802d0b9a000c0178005009e01dc25d83110a8e014407e40cb833e0264124406985fa00cc0168397033e067406580691cfa091c6b78ada80d300cc017802d009e01a4065800305fa183c2e68051033e001430a80eb01e6151c18884cb0bfe12e434580d10ece1da43c783630bc903460cf83550bca0c1a065c06905fa00cc016804f0b9a00bc02880cb003a034424f84bb03be015409589cb12ea24ec4f785950cd904ae0cf823d04763d52065c033005a032c2e682fd072e183c309812b09720c442a2865482570bf41cb85da819701a4001819f033a032c658857703f5032e0288005005a013c034802f05fa00cc1cb860f0c2a0df41c2838b04ee1dcc3458e210f1e1d842ff830680d3013c17e8033005a0e5c01780510c1e001430a80690196283408e80a302561dcc9368e210c920df41c281390d161e3a095c0330b9a0bf41cb860f0c260e0c01281650c9e2fe425c8498823b067c0ce82691b8a07ea065c06900060bf4019802d072e067406584bb24c9032e2e683110a82151c0974069806600b42e682fd072e183c30980690a8a385c188406985fa00cc01683970349013e0288033005a173417e84b501a100b6017805100660bf4307819f000a1854016824906e202941bc8355059e02f43c780d1098e3492016c02f00a200140ce80ab005a046403480cb0256272c4c989f113d224ec0c683490b82129c12e8173102611d43f780b9009e25d407e811d13ce0c741608e471c5a386414b8e0e8257032c034802d0232001402880ab005e051c12d812b060603f42ec8a09132a273449e85c104a6129c6e988130fde083405c412b800a02ac0a3825b028604ac08e80fc8257280c0fe89cc823b0ccc2ec40cb80d200b45e6800500a202ac017803305fa184c065814b028602f42aa811707a61024095811d028d04ae17e8117033a27a44f5827b13ce0ccc6b782a8823b184c17e811707a6067c0fc825b0d76047409581af23823fda095c1c1075d04764e781fd142d032e028802d00d2046418180cb057e009408e813f043d0476175800500a202ac034819d02563fac7f08147023904ae065802500d200b40028051015600bc12d89cb132627c44f4812b13f6361c18e85c10f620b8c435895884b7098c14b81f8843f014401789e71412265450089cd142206341a485c104a61ec46e984751c8e0c9450987530d322852065c069005a04640028051015600bc1b4830504ea09e403d80cb03f2051c14b8a0f0d2e28220a3c19f033a051a0fcc19f07c1032e4e5899313e227a44f389b113f206341a485c105820c7438f847502e501ee0ce8fe104c6) (q (ReplayFast.packedGroup 6 0x834852426784ce0bec17c908884cf447417f905e84bf12342e9825e8457099c12383790455169e5eb856f09a5165625c84c30b61087e31384f125da0e5c1d941518c46197410f87b702a21a2a2c9c3f707650ce632e8da28593121c1644151867205422bbc23d04763fda2bac4c7014d005600a8043072515ae2b192ee884313ac1528311084213522b0c22b161a08b22afc4e50549153e2a782f905fe443a2a7d05b05f641ea117c331045d14fe27984ce899b13c4266453d8a8239ea0ffc39703fd122e00a92e088db17ac2f785ed0b8a1734245846c8a73083c3e342e185c24922297d32b00da4bc2172c44b09d63afc17283b68a53126c75f444b88963a8a228c65d08a2111c2f087b88a171e4c8824507805a18bc1f444578a3a01b2210c5c50b9a10821e1c04707850fe622b83f9001e314a27fc80b02a9138e2898310899318ac57244c58c462b921d3c311074e36e2257c75d0a423a3a255cea5269d0c5e4498316833314740cc855c868708e48ca81c31b7a20ac1a191b9081e0d2c20544a9809215ec3dd446b887a11aa253c213172d0a962b782a489331144223831083e707cc249c2ff05f64162236c31108da1714210448f97a60e7a23dc0d51f2d11ae8fe874e88d3400411c90ca88cf3bec11c8f2688c7035481b445983c60794187444f919e110e1068823234906960d28b371a291106308870f1572231221dc73105ce37f2204c00d03710ff655b854906210fc61078e02839f04340e743ef89ae4b521f0c50118b10ebe2908fa0873b463421991ae872313541bbc62d016d0da62408d9f1ab10d4615882fb03850d2e2c38816868f140490a433580921efa195c01916910c9630c9050864708d48ce4161841a02bc94b8239103620848f887dd02c2022218ec0111aad0c5e43b932e862b151c2f0430d8a8a0c1e26085e082e717040b943058b720efc29785068607011405542e38d7a233a16fc0411aa90b3e655842708a20c42164c48f06210b1e273850f09990b16962808a85831f9430442bf8d761afc8a542af85d621d2156c6551a46193a154c23d06450a962b18310816f1c94048871506be02da14cc5d514e109e60ee8e8284eb0aec081427186fa358a134c24f0811099625c85bc820f14e4083426188fa333212fc65b18e9097630d8c90809f135c027425b864e10ea097c351025d0966008891884ab1afc74b42538a962212128c61d1529087e311839083ff005422741e18b8e36da0d2c61b11b105d61978eac82b3152471a41578c62214a0a3c629191d034635e81e081971c9430d86e3066a236205ec20f104220f40d381ab040608041648255052e0a641a0885e81731514188408389824d4a01dc0cb006d00ce068895512c2259c933896d0952258a017c2c505a6288a016c033005e00ec01685ed02b2151430785430c2617f403bcd210c9d014601b8156807700b401780510006183c0028615033a184c0a3803b02ea02e40ff8425061a02f4263832b098601dc1e983b7043e387c0d28083163e3abc1a584791379020e522899d010625120d2c2130349087e4c889d7010624e20d2c615000a10940ce8e1f12f23abc23c8a44817b00b401781ff061a02e40ba803b00fe014417e8311017a06942b5829c834b067c0d241ff817205d401d807f028e00b4028803305fa183c0cf80050c2a184c25f85e106221ee415780bd0b4e07fc68681a5053907fe94783fd0db6195205cc175007601fc01982fd033e02e418885cf0c8902e60ba85ef017105d601d807f02ea051c016802f00660bf4001819f000a0e5c2e6831102b212ec25c84b500ee00e412489b1139627bc4fc893b0cd2014c1a5403b828e00cc17e803b072e173418881fb8c26183c70b403b80a200cc002803b0172173c05e8659015607e61aa8370817305d40a3802d005e014401982fd0c1e184c1888159068e001405c8e5b0bb502e630a8005084a0bf40cf86130492272c4f889ef13f219a40fc92bd07a60fc408b818e807705d40a3802d005e014417e80030c1e067c002861500760c440ac84c70656130c25f80a5076e1094124818e807705d4016802f00a200cc002819d0bde16bc2e285cf017a00ec246935d0d6a272c4c980ab13e227fc1be825104f20d44183893b0232129c0b988130fde02e40268190834b0d5444441919d7a08341078f5e831f000c00280771362272c4f7879b127505d60028051046a05d4055823d00660bf430a818f062217142e782af017a00ec3dc8191094a00cc2e7802d0b8a123401780030c1e001435a8b5d25fe04aa0c8c02d091a08d4017800308d2129496f837d04f22464183418f800a014411a8175015608f40a3802d005e183c30985ef02b2063c25f8346831f000c30780050c2a10940c78077018e131426383b704c9063e001860f151e04aa0bac23d046a00b4017805100660bf4001860f000a0e5c2e6831102b2077c25d84b500ee0edc3df812a828f00b40198175046a07ec00287bf00a205d411a82fd0622077c016802f02b200cc001860f000a063c1cb84bb096a01dc1db823d0257051c095820d13aa16ac21c843d2021063e0c7805102ea08d417e831103be00bc0198003000a06441ec8117097a01dc095869713ae36fc0298a448323063c0288175046a0bf418881df005a00bc0ac861307a606440d281f90cd2) (ReplayFast.packedGroup 6 0x2cc32383ec84d703a40358253031a02fc01682fd0c1e171c0f084d104d627fc39c89fd0166152c36d831115d212e419c40b381d227d403580bf0c261c3c05982ff20c509ae129818d0b8e0bf40b7877c81d3094c0c680bf005a0bf4001860f0b8a132c013849301d207841cb83fd02de047628883108077000c30786130caa00ec08e42178c1e184c327867b055903a617e82530b8a063409c806b005a183c0028615084a1b2c07483110a8a184c215864f0caa1a940ec821708aa099c107881c842f0bf412983150006132c73540e9805a001430a8425033a112422384bf0ef208b413382170bb901ae129818d017e00b4001860f000a18542e483050996009c2498487084a01ac1ba85a70e0a2d2a035c0bf04a60bf401685c90c1e000c18284cb004e124c3098487000a063430a84250d960f4c2a789ed07be23fc71489f305fe0bc47e7829d098209ac186806b062a27ec4ba80e912b1121e17e802d0996078460b839707fb27bc4f9839b13d90c1612982fd005a17240c680bf0c1e067c00286150c261344642854f085a1094237830507fa0bfc82480ff1c4a0c4425c87a31a6205b45ec86b920c10ff60028615096e0ff2216c02d0c26094c2688c850a9e04e40c6819d08220564556849908a610b41338779045a085c6ba442d805a067424c845304ce1de41168922884f27c44fa83bf13d90ec60d18afe860b0d944644253831a091e00286150b59063605f802d046e0634123825305b62a3418287f320b50c162698541005a0bf40cf855d0922340c131824913fe27dc3a289ea85b700b417e85c70b01094e123802d05fa441c28b858105b5091e0c6846f005a0bf4001860f151a14042e683970b02134c26b8541062212d425d83b7048e43f465683df24ca3cda123c18d05fa00b454683970c1e000c2e6858109a6150418884b5076e12e425d84d70a0211bc05f8237060a0f2443c887d234e45f44478ca920b2103c205918d04a610d44a08a33240a37220c6c0bf005a08dc309824709a6063416d83b1145628c42ad840720b628a428b815907a50ec626a84d30a8200b417e86130a9e145c65f83d2860b02fc0168237033e1fcc82442dba2e6441a0c6c2470762135428084d309ae06341298a5108ee02fc17f905c84a702fc3a38609197622041e48407025a41720c6c24709a6135c1d8802d046e28ac518818d04a602fc8bb8cbb22fa101c567905c831b00b411b8a3109a6135c26a8501017e000c00286b90e821cec51c8a3711fe181c2e7880d1bce285c24f834925aa0f740c688a9222506360c685b308f2155c2ad8e41180d094e05f819f219e156c8244247876202fc016823705fa15542c085c90b96171428b89b309ae091c82e910705fe28ac51783bf19c21ae435e911301224452123c4d70b5e0ec405f802d046e094c5368a2f149e268c3d68743068a153c39c818d08f211c453582470db629a465d8ce1086214ec421425389ae094c05f83b1005a08dc048824705b60c1451b8a7f0a9e1d0c2434305805a08dc05f82db0762183c0cf8615060a28e439a8487219a442c3b691ab221210ac31b868e860b02fc016854f0e7a121a16dca2b14b21ce452b4247805a0bf40cf80050f160de41c28247015609a2129c4d7017e00b411b8427060a28ac52c87390df61bc452b8a1d14aa0b6c1294305817e1af41d884871d3a3a848db8ce1085a10c41824487877e3382213c19f19c643521d8c487017e00b411b82fd0926416487e8a2b0fe6160428b9350827300b446f40bf805a0bf409c80bf0bda160459840bf827200b405f911d084e3e8c17e860f0c2a0ec423085810622134c27a86ad1b450ec61d88139005a001428d8185151a02ac2dec1030b630d6c1b843b1805a40340168139222e419411b83b10a2e146c88784d5151a11e42e58a2b024e267a1d8c19f005a435c11c8139222e02fc88e8487220a0bf430786130b020c4426984d522e6135c280910f08f24b5442486ad19f504e601680bf223a121c88284271f46067c86b8003000a4dcc0b4856f0762403409c85ab054a2ca425b84bb040e00e40ec87c68b57389428888b4827300b42138fa3017e44740cf90d7090e44141d8900d047205a42b7819d214a0bf479f81dd02720d5e557831082734dcc001800502de12ec25c89b1027212dc1ab43b1833e00b486b819d214a000c30a836f0b56443c6028e25076208ec79f83df03ba27b408e89b8817f00b42439105084e3e8c016819d214a083c0cf90d7017e445c2d8900d245620f441a8cb3239a069c0d5929703b20a3c79f810d24762cbc3fe45b1955e16ae17e80050c2a0b2421284290ade114a05fc02d033a4294107819f21ae000c18b88230f8a069c94b922b03b23cfc806810d017d109e0168427220a121e3078ae4884f109c215819d005a42942d5819f21ae000c24384d707464ae44388877051e1f6c411805b252e05346ea8f3e890f00b48328aaf009a067c86b819d214a0bf4001800509a2134c735830703c203dc08680a51e7e05848064427809a00b4832823705fa000c0028615155e109c26884d31cd626cc28f810d0b020c448878f3f084a05bc25b848707be098c4f64427805a2abc2d5860f000a185426b84f50b6210f421a911d222e368c213842509720a922d8ca29074604845e945ad89a61fdc26a45ab833a))) (q (ReplayFast.packedGroup 6 0x12c401080bb0fd248642844087805a014c03582fd0c26021c0978be901fe154c0c4c2c9151904be0cf9236810f014c035835b03be03fc04384d4810300142d880aa80a7146c0168237010227ac17e8af3147214441888053145604bc26381c6825f00b411b8053145602044f58af3147201ac00280a5030602ce2cd81c680a70bf42888311005a08dc04089eb15e628e4035807f0006001425d84b9096a178c4a08a331bce014c5d487e908ea04ba029ca290c1e067c30a819d009a014c1b9822b13a10206035807f005a08dc0018005046a020430380fb1472379c054852b0a8e15146fd8a3505a604bc5628810810308d4035802d046e02044af854701ee02a617e80050156077c2e68310810300b403582fd020a03f4699818319321444188802d046e28e411a89d30d2a28ac25c8a3280d7020403580b3015201ac17e85cd03121214271418980d60bf40c483970c1e184c70b806b0b9a126a0c4c06b0b9a02040c680fd03120df41bd82fd072e33b4001819d24de13f401b418d80d60bf41cb80810006063425d84b9006e14842ed82d724da0df467a418d80d6173417e83110a26126a074c515057902ce14c80fe815301ac16d9173049d020603580810baa03d407b8e31049e02045e3806b0baa03dc30980f50e2e4d6c0b380e9016602a40438246815311bc016819f000a18546558555031a415c0709055047a02a20c6c03b005a08dc11c89eb1b7a023414382c0810333b404080e900d611bc01d802d05fa183c30980b30326038446f818d1c4a218418884b9096e12142a786531a6207644394193805a08dc11e89ea816703a401d802d046e067c7ee8fcd05f61e0a040c0e9005a08dc0cf8ced04d627ac0c98ced005a08dc135806b010212ec43080b284d701ac01680e919da09ac05984b501c20b6c01d82fb05e606344fb8993069627ba135c86100d5063617d82391fb9038601d802d033e3202059c2fd0c260c4424a85470aa20f52043c5c7031901ae13580b3010e00b4156806b00760bec46f89b301c213d45048297211902ce043802d0596153c059803b05f20bec7ee847921050b2e1568613190d0ab601d80d5055a00b405980870076184c17d8fdd210611e48da854e855b0bf401680b30b0209ac52880870076067c26984d5055a3f7482b8239049227c2156c02d000600143a2873f14b2295c3038c79150609ec504426b810e0be401d40b3810e01ac01d80050c2a067421280b302de06342248447045a275c17c853682df1854002856f085102ce30a800508521094043806b005a000c0cf861301660c540c683d70bda17242e5854f02060b6467684a5017e191c38782bd06fa4b7c1c98aa7080502fe1568699084d02ce30a8005084a021c016819f0c26112425f8447097a0f4c2a782490166067411689cb09020642059c19d045a120434b819113bd021e035802d046e001430a819d1456021c212842919da27ac0b7826b031a112422380bf016509ae01682371456021c0028615085233b42e489d2831b0bf463f40bf840e184c1eb80050c2a10940ce84490982111c25e80bf0a5905be002819d062a151c2288449098208b44a089d1017f02140c8408799da05bc016806b017e0d340028237000606346f38a2b007627ac0438b1082df00b411b8a2b00d60bf451884d50a8e05bc2e7831119da27ac3d1870504c6101c5a58a2884c7067c2bb416f833e09240b7418d831a01ac07b84d480d700b411b826319da01ac0ac418d805a0bf42e5858080d701ac0c64263805a2f1c129c0ff0c0e03f20c6c03b005a067c17c82fb2106415c6798fdc82df00b411b815993a628aa074c0d5007502fe01682fd1b8d01ae30a8005085210942b7806b00060bf42298e6b099622d2035c615000a10a42b785aa807700ec131806b05fa063405f8aad059102fe035825305fa00ec11a80bf031a18540028425014e13043be40bf800a3a62035c03b046a094c0c6800500d6104405f80a70a220c1a05fc263007501ae0c6825305fa171401d811d0c2a0f0c131403b84a606340168237000a18540ce806b0076171405f842501d21514228845302b103a6129803b000a063430a80bf084a03a45a585e081d3144401d40bf805a08dc035825300760bf42e284cb145a183c00180270a0227ac0c6819f08de078460b839702de28a451c8a270622169c1cd850d0a8a432c87d910306d628d201dc02d046e01ac4f58253031a0bf401d80bf0b8e05bc5488310817f00b411b806b01d228e401d8a2b017e191c0e3c6931465056611689d102b24ba48504159841e08347ce40bf80d600b411b8a2b000a063430a8425145e094c01d82cb017e289c1df905b061620f465984d10856135c2a583a321f6111415240e984a600ec165802d046e01ac51789eb031a001430a819d0b92305c2128a2b09a205642a58a270932114c1df8e1f016708b44e8403b805a08dc03589eb04a600ec2e48af2807700b411b806b145e27ac129818d017e0bf4309870f00e2418c1858837107a459465980b30b8e05bc1888c051c4a00ea059c19f21aa06748518a2f000a1854309842507ae28ac215910d077e071c513839f03ba440c79e83a5251d01ae074826b016601aa156ca6d077e290a059c253000a063430a8425085a172c2de406b805a03a4309826b07ae153c03589f1084e) (q (ReplayFast.packedGroup 6 0x1560358075000601ec043819d0cd601ec073806b00ea021c17e800300aa02641c48096813301ec073806b00ea021c00f82fd033a184c1168099062215141ea80a8813301ec0018005096a2e3202ac0990712015204cc07b01ce01ac03a808705fa000c04bc7070621015603d806b00ea021c012846f003e00b4001819f097212d425d9285006e015402984ad130a3e3c132809924da03fc07e837d0e1233d2049ceef1e8210d47a1407b80f6021c04984f50181024e00f806b00ea000c17e807b0b9a021c2a28311097600dc25c80250c1e067c0ce8613076a194c0b6926d06fa134c15e813301f901ee0358075010e009400f82fd0006001430a819d01fe04040bd81330c7201ec655872f062101ee0358075003e2b3430983d5049d01ae04382fd072e01ac4b24075810e154c00f802d05fa000c30780050c2a025c2e680f7062212e425a84bb012601d40a1807b07121a2c19780b280f7001404b80f7003e024c0a2814300060bf404385530b9a0c4425a84bb00ea12e407c8025062605d402984ad021a132c00f8119000600140ce80f300f60284361837d04e249bc2b44093803e057401680930906021c06c80970c1e036c37580c18a420302049c08705fa154c04b85cd062212d425c860f0c2a0674309868b012608a413786528127056c00f406b80d6024c19680e6812f043430983d5012e1342073c01f000a039a04bc0870aa6007c17e800501b6025c18880e782f6171c0a2409789ae021c237802d05fa000c3078005033a17bc25c84b5097613dc03a8097045a015407380530db61e1a073ceef1f522dd47d8409982ce05dc46e8f5e812f12d425c8087005a183c30a83890db6368a049c01f005a05ec035810306a60c22027c04f012e282a043c0870a22021c2f685fd0132007c30983d5012602a6566849a81270444043c60f0c26026417e801f012605ec043409381320bf4054803b00d6024c18840a981320bf43078613015201ac04340a981320bf4307861301521734043c087062103861be8385061102ce33e837d061102a6016861302062fa40914099803e0bf43098397096e026430283110e1e05ec073806a8133007c17e83970aa203fc0bc85f9005a067c309809905aa2fa415e40a1805a0ca418440998aa21aba04bc04f16aa1b3c53040938c1e184c043c4b90c9d01ae00f80050b8e17540a54065963e01a44e640538c2a183c345838f0ccd00ee0168e66803f014c0358065014211bc11a80e1003e00b417e803b07b20e5c08180ff055615446b684910a9d00ee035805300ca02642378087046a038400f802d0006316c2a780930a0221240ec81dd007200ea049c09300d6014c03280a1005a305c17e8613020603fc5fb870f0aa60c4409281fa812701ac03280530142183c30985cd02060d6c092859b0ca5019603580970126019204bc06500d6061428d8102810f04e400f403b803e00ec01682f91ac10196029806b05fa183c002861300ca09b42cd877f06f60d6c05284c70622025c0548655022e040a032c05300ca0dc41bd800500d60294040808701530c8407e408780d60bf430780050c2619443298097010d01960358021003e014c070803b005a183c30a836107c616a42ee8e1305f20bec46f845d16c207743bc868b1e320194230405380d6001405980a90156014c01084a4815311bc082801f00d600ec016810f0a9e062416d8a8d09a614042a083c90152460c07d88ff031a1a5408a8a24831b007c07083c9110200ec62f82870c11062603582fd05922aa403582fd09d20b22082c0b3003e01ac01682fd0006183c08281890592091c60281e1147e29241db81f3073613a452f4189803e00b4082810f0a9e11bc059806b00760b6c54684d30a0215041e480a9230603ec5108115850e2f62087c06b005a0bf4001861506de12442868a8c820b02cc03580050156294c029802107d902ce0c686130326001403580a701560bf40828189062202cc30780210e1e045432a85f90a92043c31c41158b2e040408a8320831b0bf4035810503120c440e385110319071e0358105031202cc0c982fd0622044417e802d0c262fa4188860f020218e42cb869b0ca9064e03582fd020a062408e40e1803e00ec17c80e0831b0bf4168418980d600140298861015502ce03580b3030a02cc012806b020a0bf4001819d0622152c2a2855302b304043938638820b001425c8574816701ac01682fd000a02ac04b80a90311025e2a2845a810f396c1884053830a01aa00fc06b00a6007c04380810205021e043802d012e1e8c00f8237145601ac0c18a390166274a04bc06b030a014c00f80970205021e00f805300d600143098087012e1c5c2eb87a106e202aa04bc06b012706140404087805a08dc00f8a2b00a601ac309802114721c5c040835d016600b411b806b003e0564010c02d000a1e9c5798b26803f00b411b801f0042257c03582fd010e0444164408780a600b454640718d8245fa010c053020a040200fc02d046e014c517806b0076000c0cf8005033a021c050809706ba27ac4a088c901ea095c51c8dfb0f5a0d3c01082bd19ea009416a89b7006a28d40388a03003e024c1498f22804300b411b8053145e000c002808701ea37ec299806b014227ac1ae88c9147216ec04b894104ae175403f82fd0c261bb45f48965144e) (ReplayFast.packedGroup 6 0x67c12485bf00f500be0168055003e067c5848644805b00942f7802d0f4e0d94010802d04a50086086802f006600842908025097e014426384c301f2001402a80a5005a067c1248d03053a001402a8615084a184c1e9819f049209a43078003076e1cac02789f107fa06bc1589016809f184c02a83d3009d014626580b28043067c01082490066015401685211a061292010c02f004a17bc02a801f005a0bf4001860f000a18540ce849d1612396c0108371017213040618379028610941db8373045a1e3406c80db00a61bac2fa806900ca28145058a131c0e2732019c02f020600cc01284c3000a396c16c85ef005a067c0ce861300a232c4326837d1bc20af2028c055033e092401285ef005a10bc6a084a4806700bc081803300aa184c1eb80250006183c0cf80050c2a067435984c7097e32c40528425076e2fc414e8051136224ec21389ed00463bfa028c0550c260f5c027c19f0552098c148822708ee0f7c51d4033805e040c01280550bde00b40cf8081049200cc15c87a7094900ce0cf80550102092401285ef005a2e6c252402f804a015400f802d033e05dc07a817901ee00bc35980330cee1912019c0250bde00b43098c10805f184c07b801f02f203d401285ef005a304400f817902ee067c12280550c2603dc1eb80f5004a00b433b802f00663ff47ff8ff50f26129452c84c3017d00ce00f817701ea03dc0cf8179048a00b433b8032805f00bc019c0550c260f5c01280050c2a1294395823d098612fc4ff89f113ea109c212847d0df64512017c0550c260f5c01280050c2a129439584c3097e109413482b1204208ec2134025804a043402780550c2600cc04b801f05fa000c307800500ea01440548311010e028403582df0296057404a85c90e1e33b414e802f0772191c252402f812e00bc17e860f0c2a06742328b6b0d1e064409589ca815304440124051804a0bf463f805100ea00cc02782b5004a000c050810301520e040794075809e009417e854d00ea0c42027c033004a007c17e804f0a9a0c440bd810305b2048c06d806a809f1344019c025005e007c17e860f033e00140ce86130a8e0c442e885c50296051401d80510702036401980c10dd6013c658852708761952060c2fd004a151c18885c50ba202ce00f80050599013e17e80250a8e0c442e285d1003e00140a58051007605141c0890080670bf40128547062217142e8802d003e00140a58ac100a2025c02a803311f20a72019c2fd004a151c1888087012e17142e8802d003e00140a58ac10b9e149413480b30076051406c8051070200bc307819f01b600cc37582e7009e3fec158903081670bf401285471c29025e0128055003e00b417e8005012e151c18885d10b8a0c0c560814a812f009402a801f05fa001405980970aa60c440bf814b060617245fb80550c26020438b40978166009402a801f05fa001430980970e2a1c3c16c8dff02ee127458485c902862114188815f0226025204bc055003e0014060809702fa02aa04bc0c106b6025a060c025012e0b6431c812e8173014402a83550efe0dc2059c0b300aa184c012801f005a0bf40bb849d17ee2b0438785c918fd02ce01282fd0aa602e4188409796f6007a028c02d01c1009604b805105fa009418885450a9603fc00f81310e51009604b8051004a01d405940b980aa007c0bf81f9060502ce0918d32812f007c002809702960bf4373809700a215142a5801f000a052c0128003033a056204bc051003e0bf400180b30266172c04b40b385fa014407f85c5017102860bd801e80eb15cc00f4051805e007c001860f033a014403a813301421b8c0788e630769028600f805100ea04cc3eb80fe812b015400f80cd26a60c0a03ac01f00ea00140a582fd02f60d5a03ac01f00a20574016813106120d4c07e4051803e00b417e800301d60144188806b01420eec0c0807480d7007c0028d6680a3000c07680eb033e06741f584f900a22c0c38140518c2617b4016870f0f4a0d7c3d3402f805e01ac028802d0f4d01462eb85c900a101ae03580950ba20bf408e406b80d6025400f82fd02f61c0c188406b812a00bc035801f005a0bf4060838301661e2c0bd84e7062103060cf8613057a03ec38740b3805a0bf4307838305aa1ba43c54095805e02cc035801f005a0bf4307819f000a050c19d878b019e0c44060880d0dd2025416a80e8812b0254060c6130181033e017805100d6184c2e280c18e1e04bc08140b3805a2762028c01f005a00140a2814b06760c22017c01f05fa001405980c1005e0c4407f85c502960d4c699403380aa1caa017c0c1016600bc2a080fe805f14ac06080b305fa00b41bc878b06fa01ac00f80030c1e1ba45af80e7005e033c028402f8166000c00f837900d60bf4016878b16be0304361837d067a015408c800500fe029418180d306b60d8c00e8217006600bc08487f506da11d4483872314aa05cc4d440e78a8603fa060c179003d02ce00f817905fa00b41bc878b00d60bf463f837d003e183c00280a90dd2036c0a181450b8a0d4c08140a9803e001406c8143028a1f44270408780aa05ba035c06b0db60bf4043855313660c4204cc4770755021e03586db033a1b74575407b810203f203ac5c501fd01ae0ce86dd003e00b417e8003000a1e2c19d832f028605242e58e490621))))) (q (q (q (ReplayFast.packedGroup 6 0xc5ce418d800637ba0c4c0032595061e0018e68830b000c436418180062c1a0bfc00318d105f6001919082eb000c9bc41738006376a0b7c003258d05b6001923e82bb000c94f4159800636aa099c00324ed04c600188868257000c30b40cd841e04e205ec23b08ee0492050c433017a32cc8dc918d073e1ed420684d909b6128c2d9921c804b000c09980b9000e0fa4012807d025603340508e87000d04ae098812b0866083c5be92a720ee1aec82d413180060fa40984025a076009400183e9208210cc11d801f207a11dc9a781251119050e32a84c30d6904e621981a509ae0e7495c876b051e1b92099c13301710156290805509a904ce001861b160e13d445487551a2904c683a905f08ee08ec092883717b204be14582048257419c11d8477181620dc092c8db0d3d048e0868e6a823b13c41d692ed076617146da40b99d1602e208bc1eb2109045611d919722ce302a089d1e123b503a62aa8501236502e607480b9000e00ec073d067209641bc0739070822307749a640e98172001c074908f155641e40849054821f000c74091911ee9042611d84770212043c3a187470d46344c207410f88ee08ec6b882050e820bb2084c23b22fe47043a28218820b000c8c88e811ecd040621992728153000c05440ff80062de2079c28f1ba103a605c80e881a7000c06940d984760362074c00701d2415c079904d01fb000c37a88810d7a3b0c23b8fcd07562e3c7b391911e1503ce82b86bd01e503d682f906101ea419207bc003207a41047e584332322227c78440f58866083c3e940f38c1246e48da851f08de0f5420783d90aaa338426b8e3e81db08ec5a340e9800e00ec07440eb84ce03b482f40e981d203aa076c28d0392068c10140eb81b63172074c2b120b64194073c23b08ee4e2a070c3b10519036e35f8c1e81b3072c23b8c611051034e7e98f0f23223db2067c6bf20910336064905e809f013c1ea40b9800e00ec05c907920aa41bc001904507d2061c84340b98076001c05c904b00060fa482890490d7e39bc47140c383b248ea060c1eb20bd02e6001800701720fa405fd0590d7e019205cc007016602d405c86bf20b6061c82f40b983d60fcc82f40b580060fa2059c00307d2410409f903881533f3c78691911ed10286064905881371afc35b906080cb07ac835406383ba2bfa00dc481047e2122003c0070036019426a4053800618d43ae82bb0bf6135438b80630c2d001e0298f110992001a04bc44100c717240314007a0d2006c0038c5920fd018e3ac9364800f001c3ae84d7155641cc1ef905d0d76338202ec0030c3e2c1a003c05300ba1904001805300ba0034003801b1abe2a9c1ae82bd0542018c0da405d812e0172048c0170f81017602e906880a7006c26a805300cb000c26884e90b322de4553810d10a2172c0328eb080a73c4400d84d109ae014c316905d207e006c555907318b23a2c83f9069052e0f7c47080b5209e076457b405580060e445a287590121014e0298054812b074c034c2350c01014e02e8053003607b40ab81ef1a6e002c6dd8aa7021a00d404d824b1089017600d908120ba1afc788934315562b548394053a07e4174840904f00a60ac4034907f052e006c74181d90006002c553810d16f2357c1ae803516060af404780eb071601745e8406b8b962a9a034c01b18b1014e788805320ba006c62c907f052e09e2029c2b120b9006e290806900361324834401b80d2014c320801b073201a40298501155641cc78883df25aa135c00b806b0c3e028200dc0690c520254834801b151102560348053012a079c5614095873201a43148aab20e6420404a80530a023c448f9887f11f6417435f86ff0e32028631881e90ca234ec39b4097a0ba01ee0648ae480d3148481f806900a618c404a8501155641cc840905d00f607bc0ab806120d2020483f8589010f47e444080c91c720f1a040c0030d7e186c30b8bd911ee1bfc38c86510caa0f641ff8ce126ba135c33a8c2680f73c44555907321024174280808100a901a603480530c62486c03d9069155641cc043907f20ba0a5c28080a080f7021c83f80531a6e3c44280807a810f186c0438ae520d1025604a82ab15a2014a04ad03f012a41a40298aab20e618c404b907f0556417414b850103aa0764050c1a91036460c03a83c6812f02543199068812b0aac043c0531a6e3c4482e8501155641cc03480818d7e2c9203dcaab20e61adc592407587b21a42029d04f20ba01d4029907f0d76317203ac2b100d101ae17382e101e1014e029862d21021404555907320ba0ac435f88cb0c122f6447d888122ca1c041e486990395014e02980698a424202032c3ff06210156745906880a7186c55590730a02417415886bf119e232c5ec91f711f6460c0e486ff078e076469440518c162b92027cc4307a500ee28f8c88806f4e2c58d88ce80670a8456c402fa50e11dc48a402d8006346a012c0c9207100860018dd6803f10cc0cc4005800e000e00280550c2a009401784bf084a007c2638b090042000c26180370c1e0edc0cf819d049200b436880330d5a1acc2b0818e806708f4113402d80aa007c012802f098e2c240028615097e109430984c307a6067c1248269005a0084001803704ee49b416b82dd00761cac59a827b0a4628aa017c055005a1294017802100aa) (q (ReplayFast.packedGroup 6 0x197c0df80c90302071a0fcc51103f109b607480fd20b509ae42e8ebf0a22146c24c4071a21201c479a4269841a07743e3426587be02c2131c50102ce2a9a074c1131d0a03a2129c04701fd09162bc922281d303a41228e8b048d093e75b80fe848f035480042459d1603a423d80e902c203543df885d083e13a4799851b0af24c04005810d03f21bbc87f81d90a7108ae22285a1089a08aa120c4811b3e476a116c7bf10ba107c27280010a360b92115c579013e217429e82298b9e2cea0fdc20f245903a60fd80e90282089c06a8eeb1e7a08342bc88a91c463cea113c85d083e140426b8a9c842f13d420f41fb8282107c27a85792602107c42e85410f7e197c28d852f03f302d42bc93010cbe146c1d3849907fe077c75b41e78072369c1f241df8c16369c3458295106105b611c8c0a822700440ce40e981d203f42bc88a90af2197c31681131166010c0b4866f0852174c3d4837906b22dca089ce85156a217428d81130bee104c294411390ba146c20f85410c5a15e4305865f074e14bc356849910621a2c75f8781040e08a413784b716fe0e2c1f282ab087503f62bc917281d3197c07440f7841a044c0d540e982de15e405a817f02da217420f80e908da157429785a30ece115c3af40e997ca046475d841f09ae217407480d50a424432074c0d5180643ec88486b717bd039e290902081b7308c06d86c1211d030623b80c081a713941d34051a5da03a404f4025915203a462c401f803e0144003801f01a618bc316863101ce18bc3168631004a415407e904c804b18bc316802503be18b4317802501ee036c1f94025a0f241ec11d802483bf042484740fd81fa415a061c0c319ad034e003801f0c5e18b431880d303be071a0f0c2b10685077e57080cf08ee1ccc0ef8fdb20c60a241a141df88ee1afc7e7823f06861be437b802e83af220499b41c7a09a41e482d8fd3036b1afc082c2b118ed034e316863101a6412c83784ef20b1034e3168631036a01fc06981c702fa00743168631020a075c067c0cf20a9075e0eb86bf05160a0c0e68f7483af02a4087c435041a2df2082c07f01a6071c0be862d0c6204140878e8107e63da20e3c6310c5a11dc08b8f0b1e1a13bc78b40d38c5e18b4318904d20f2416c35f81111d02034a0dad037208a13bc81c41398692205a097c20d254d045e1ef80c0806313d4018410789e613440749222803f3a2c00f409b8136201483140d18c1a382a014c241259d007e0148053003d030670283c509ae21f4269888f24f502ce8c18b8e80a7148402940818f8a0c5a032c565260100de7368bc880532aac03280b3003e001c014906720de41c40f990590d7a1e4c23b80b70aaa22a48368297006d00a655580650166007c014801f000e423c83c90630d820bec04040b9904221340d49227051902065ec917f230608d40ab8f1708ee2e3a014c007010202e435e80c10dea0b8c41187c5109e32cc3ea8bf520be099c5a3823502ae075c0e98f13055607641ef8ac7051a0e7c014858d052e041a060d05b20ea153c64b8433041e41dc99d8d98817f208c3e28bf481733984732908901b602846c4933b211902060408006810f11e45c740818102198c35e879305c62f64465882311ee2444012823503ae074c15581d901a21bf40d481a70a6207f448787490aae195a012c2e30f8a2d1c012938a810341ec06d8bd90c12233c8c191f111b646e4221866308ee4d3c5c78431017a240c11e808b19a2141428182f480cb020439980b3000e02d40328e591cba41bc84380a12115019605a808100fa001c043906d0d6e0192043c09b000e02d400f811717b218240f59183237241d49a7847723822e3c0f685551c36030426a81ef0a024924043408180fa02cc00380b5010241bc843907908664d3c23b8adf112604bc8314081816a001c05f8007016a007c04086bf20be416c2198477081646e45e44081800e02d400f8bd90c12460c8dc80c103d641d423b934f171e103c70d855503de34dc0ab84d50556140404040b3803e001c81d90450166411c05c9043155640f48fc888108ee4e2c5c7823502ae3c2205cc007155640f423b90471b66411435e8e1d267602de448840e816741140598006812f080c41d838c803f02e400f90370272415c05b90530d72412414b8c97064a025c09540b7817204e405b41a5852e1aec6c14139803e02e481b81391d16412a09cc0070e6638ec71b80b520a204e40509052827302d4066905081ef042483240f588be468a00fc01f0f9a02e2075ceb5001e001204bc75d0a42025a05ecfdd01d63c62038c1dd0229009623b905a803f009400f9071047607cc0389058803f02f4012801f017103b607a80ed211903d635c86bb20c902de29080b709a903ae0be8f76803f001c00f80eb01ee083c09c80f50d821aec846412f841e208c3e281ab0502080a07bd0890d82417a075d31522ee45f446291cd1196212c5ec91652112417c0758b4704fa07040d4401f800e411c820801f20721b0481e904124a23624462917708f2469c468917d01ee36847b240ed8d82418205ec0250c322aac003812f22ee45f45ec80bd01d9025e26b809709a904be0cf823b017a042441b812f20c9067e83d86c120b503b683d80ed20b5000e001848a833b000c970419980061fb20c9c003117906460018e44831f) (ReplayFast.packedGroup 6 0x1afc360903485cf1b0435d90328143035405042e584aa0b3216ec23d104d0b6e88182d98d7a441216bc2fb1cfd0b4e7408f5685a31afc35d9030859f08f46f842cd859a1ae435b9122859b447c35e91208597447435c91188583135c44e405f80be102215dc6bf0d7643d215ac6c10d7643da157c2fb1ad10ab635f86c121f10aa627282e4853f1394210411d8c4e04720a8c44d02a10a76020831c85331974167401b8342006a0a3c017028d0a5631183d08527035486b42918ab60bfc48742878e3642ba142c2fb15b90a0623e871a84fb0bec106858284f704c47e342798ace13b213bc47d1c9d09c606a826c84df035400f426d8492007a12fcf9902fa3cd2025c0450331006e025801b049315f4983824782ba03940c7423f841a10d495c422b85562f120d1c1dd022b20948cb40c597b20a7c8bf40c1840e0962025ce8b009600e400f801b01aa031479981dd0322179c7cb404b809600e400f801b022a03540d180c0821f06447ce40c18182043c1ef81911dd5068e062801a82cb048402d40c5955e031403283a6822b00e400f801b01aa019455783a7018a3cdc0ee8165022a44420b2c65b0c3200c40c0934d181e444a062c0ff018a0ffc75b40f7910232cc12491f281a314048f9407d886a4d3c1ca84ab111a0f642809165023d013e8fc8881171d012e03e804b0072013c00f407180624422027c0d51e6a077411d807123ae084488686b70062442a025c01b00961aa41fa8a8b091218bc027851d0782159427685a300da03446d2406d8ebe01b43b3404b809600e4992801e809700e400f80d500fa012c00d817d1f3210d410680f723b6002c1478be71069012e01c801f01aa012a0a7c6bb22a903a60a78d76809700e4115401b803601ec025401b834600e400d801f009603a40b2801b0072007c098823f0d7e091c6ee8f62848f08341458283038908fe304888125ae4cfa0d1c0e90346403c01c801b261a007a0d1c0390036007c02580e902ca4c3409881a2818f233c30487df104632cc8dc80c683473d6c1068435260e39c426b81a3203d08661ec8dc301e105960b281311eb905961068e7102ca409a0d1c297257103a60748039003604e6098801e820b15f499f8521048d03a602580390036007c39980e90272041423c834304720a24142917e820b03a402580390036007c03e933f1ce214847d98fb50d76041209cc07d1f5e4cfc28085211a323ef2074c0e90095047e91d811f1abd031e10684351b2a06ac02d83a3073e161414b829302aa14d440584de8097068c06380390036007c10c83bd1742012c803823b041e3514549842b08663bec420900080971ccc11f804b02da083c6a2883719fa373421b91f102720232025c733267e140402589028433068c06382192006401c317823b041e302c41e8835239a4a5c77d83cd176e400210cc0c7034600e400d801f155644245d0847300e205cc7cc41a3818e00e400d801f0346141c8018211201615f499f8501048e4a1c12f9008834708640d1425f910247e210cc65b047e15f499f850106d20abc01741a38422141c11f847d221a15f499f930709ae091c88586b718ee4a9c9a682190de6068c36b4247994601b424642118c5a02d2063c0390036007c99f8501200a1ccc11c8aab220e031c888816d106e460c5e583c8818f441c802866317420f24025c87d0fc645f469784811ab235e4668808b0d460d14105918110b20c0200dc04b018e006c1088e8b048e09461ef80c0849314049a18ac68097006c01c804a842300e400d8ae28097046406a804b1df5034e007862307f21fc40698026818f00e400d8aab1569006e06380390492084412881dd0035094601c80c70492084406a81dd1d1643f41de8bcb170647ac5c7409d89e6488c26885550139084606a82511d163ccc0128f3b04223cf431680b51d0e3ce2108c211118d092606380390491094606a8f36849309240ee825f047e11f41288b8284bf0354115424981aa0922128c82b0fca46e40468129106509265558f3480372e0c00d882b0a0246e426a85551065031e01c81190097019407f8aaf00960e9c1ff80c71d6d08ae5559106844f21f48be8d78842b11e4096c239025a47c40468127025247ea096c837111a04b49024211847e11e48c1916511b6240c10a919483f3188c1d941df890208fc092412d825a103a07ec04b01fd00e65f28e8503be00e43df80491f961efc024803901fa40f42bc84d50a0240e42908d192089077e06a85790cbe00e40fc84d509a6150428081bf04923dec7f0823f04822efc00d83cb06d2084410982c305ee04b420a90a10a362b5c05a849903bd07e607e80392139071e02480fe80733a145f28335007103a610682e8807300e407481f901d200e40e341f9848a3f420e3c5790cbe071c7b584d509a61efc115854100023afc1288420838f15e410681f90af245cc26a84d30f7e419c288851b000218741724039866a03a401c81c70a6e15e426a84d30a42135c1748fd71ea23f6c35f8bde838f071c074857909aa09ac280852108de0f24440825f0136182201cc1c701d200e429b8fcf0af207e626a8501048100e607481c70af21354269822704d61efc28084d708de00041e48e0510fa220c1ec87e323ee00e40fc8ef4807308e45c1808b03b202b401c8f0c838f0cd4074826d01fa))) (q (ReplayFast.packedGroup 6 0x2d206ec0b100fa3a2c0c78477050e11dc06e810b0aaa103c4469183078a0f6444987c511b645948f8875d09ae148412c8c09023e0e4c11e826105ba022c1bd83130f2e1e540b884dd2301047e08f909881bb096423b81e10726037417d82f684b311dc12c810b0aaa103c4469183171e3bdc79282af1e39096623b840503c200941838393047a1b1c00f804104b20de478d83511e3907867f790a52192426409681e0831f3a2c058807d006a063a143d09b21623f8c17d8287073635a20c7c477080a063c196813106a6007a196c405004a0c1c184c0df00a50c1e17283c101323d4c1428f7a831f426c8588fe301aa0bec14380df003d02de9a0801e80fb02dc058818f02fa0c1c1848271212201f47bd430982fa09c47bd8435269e224c3e281570c6208d405a874f214109c62028270860f02c423b84050612007c1b98307214a32f48484307880a007c23b832d060d0dce202801f08ee0d4e02980d5214a098c851432d8d8232d2184c193031d0bde0849090859f08ec632418f816e02c40c7824904eb101400f80d508ee045c78e418f88ee101413a818f003e3874131841b0ab635c44469183171e3c6c0298f22831f11dc167818f0aaa103c8d9888d0a02460c8b28b7b171e0aac8b08f1a831f05740bb8dff031e0cb418483531a4d0b3e0ae827508ee0edc1d68555081e22348c18b8f07163c7213acf2507be0e5421a81911f09098e3c986bd0ab60e3205bc0b11d16426c2028271213611dc20290b104c6424c05b801f00a620bc857426385f60bdc6b882b10aaa042c85740b782ba426c85886c105f60edc8578793016e071e2aa83ac82f70e8c1e4842b08de108a06ec23d0902098a058c0dd213e03740bd8fe7047a02c401a9097038603120bdc0dd213e037413781930161037605880dd038e00d40c583bb02f60eca0c5c10d0a42042c553856f14e105ee70e83c315350496290818b0216325413a40dd84a602c60bd80b11e3e0f7c06e8fe7090208f45e78b8f02ce21f444087e322fa34bc04582050d4602bc17581271f02007c020814b0afa430c3a1860881bb02c406e9097213e08ec06a801f0c02049206ec17b0162037484f42c18a020fba06ec26f1e3e05741db90c101ba049612490c281bb1afc1ef82fb1d8233844878501058102c60bd80dd06e602c409883b31c3a049478e90391fc242441ef8b6f159d049606a80c9206e3f2c11d83510902356482288370c5a0492058c37301620ecc1678f1d1ef640e47f09091015e2b3c240823d05890b3e16783b38766429401c909087670c1c01c846281630dcc024857b0f7e042c05890a3214a1af41e540b187661b0417d80b115ba3fb21d9d0991fde070c1e043738322011c74283b107663c748528f7b207242441ef8acf047620f4235837287670c1c167ce1d0d8203548b8903681bb0ee408983cd076a001416783b31c3a0f4406a8f1d1fc20f7c24080dd1ab10f466ad8f091f9602bc240823d058a3562167c65f0af2217403288a90a02146c290852f04d611bc1e4887d11021f8c1e88f1d1ef60b3c7f043d199ba18221dac3cd00020edc3df83b507650f36024857b03121efc1db88a905ca0f041e590a3050a3fb21e5c0b105f63b0c7f040b187863bdc7a983df0c124d24058865d1fd10f0e240871a87833c947f783bf87be1a0a1dcc191077234d41db804707620ed61da83bba146035482243b99d0a0ec41d943b78a4220e43ae43b59c3a1af41da80d51e3a3dec1ef860926920dce1b980b0876b1af47848f6507be18249a480b10cba41021d9c30721490ec62bd83ad848e134a0bdce8b02f642a214cc51908a508ae280836882f73a2c0bd909b0d7e1b048578141216105ee745909b02f6424c11d80390c0242c20bdc60917b245dc465888101aa23dc90f884b207601242bd80df0f7e22a485790b1215a0bec3c98ec30c021d247f1823504560d220acc29902f6146c0ac84ce874f15545a040358016043469b81ef02ae0adc6f2803484c731c4131836884b308f41ef8259171d0e960ef883684b32e4c43e82070fc62eac12c439d87be02bc240823d17d90e6e2aa810a872f155428c43939fbe04247f7438fa2fa223c1b2438d85fe02da1c5cf230d820bec3c980b6871300640ae831c87071134311865d0ec6107c14f80010bde0aa20fcc21f089a1edc0a88595054a157c1fd81f880ef189c2fe83fb0e5a01da1c0c0190d221eac1fb856b06220a9428d853e86fb113427991a286f71204668421f889a3ad42b5821e86f303fc791421f843e15621bac0b10c110dce32e90a086e311bc21f436f8cba11341fc829f18890db632e804705921264212436b82ce02221abc35717910d96419847d047a350c6ac43638d4a2fea1b0c7e101150d7e1068435112d070e145828903850d76106929286b70834101435998da46e417a4357a37224321aac47d15bd0bde11d82f6869f05dc0228158869b191c346434b84264a9a1a4c6bf0dfa1b3c146434385f2001a19ec43516290cee2aa832f85f6243a192c6b72011053e0a7911486431af435f9116863b035400343158d7e1adc889431385fe3562186c0ff1e9100ee317803a860f035482343058af622a217ecc190ca10bde8b48b4685d30ba461442f5905620f464542f38376377c0de42a1854223a2178c61902550bb69a1918c85d3) (q (ReplayFast.packedGroup 6 0x440a077cfa301c64412068c069003a0b34318816f0032101433080d100521af479e807784a2440a014cf3f04a2441200ec01900d200ec03b909d007618c446787c500520074221825e805300ec886910f0522416c02280290c6203bc0f68c3f075a0c3c2aa811c81df0b3c1918f9880ef0064202807701de098400f411d82be065c587407780d2006423b8609110232cc8dc80771e7e0e84083910480ef05f40308fa301324412034c069003201dc35f86c10076453c23b8255080a18c430d812b0cc2034473a80e304a23f240be8f4e80ef0064202826f023a01a431881c70c0208d40ab8076838f00ec467844303223eda0e2c3a71151047600c840504de03be00c81c71681028e0eb860880d30064202807d01aa007c3188191007642ec0c98069059d01de0bb81910145006600c80b5003201dc077909f222e445404182e30f8a06443188f9b041a46249b7410f8326001a077c191003201dc01d80ef021e09bc041803b22ee487c46787c5008a0eb42aa811d038a451c746830c838b0bec40f874d0f263ef208ed13322623e9c17d8303103d043e00c8077071103462788eb51d66188c318802903da30fc18787850dd61b8c198832906662c3c08e83a9069901de742810f0d860b9403b865d008e00ec06883b103de071488691232206418c304826505fe233c79e87c500420d6c7d041c5808e07e401d80470cba034411582430a9e113c0e2890e8487233c3e28609008e090c17f835b04a606447cb82651dd5090e0c8844f1ed108ae88791050c12233c2218265055d07be03b810f07621b0c172804703de07e63dd85630ade2abc1b641ef83de0a5c04ac8c5239a06a40ec809483df233c06a8191048507162aa81691f31043e03b865d008e00ec06883b1038a043c172910120c2448488591770c12099417f917d1e760d6c0108f9e838b01dc1d881c5021e035484541c58762043c35f8047038a1eec2aa832f01aa42320e2c8cf01aa110c0c88f72821f19740238621045604aa068c04703f101de023803b00fa0d1485c8e85217601dc06880f98d7e2f6447b88cf109e45dc90f879305f618044878749046a15541a487bb23d901de01d807d1d0a42ec45485550af6153c487401980ee0064361803b01de03e488a8315222245dc8be820f03223e6c100936f046a076431881d281f31aec4678823052e1a0492381911d5d006674286c305ca00ec07c834522ee00648be83b104ce0d6c08740198d860b9401d80f9068a45dc8be86091a6a083c1d881c50f92006488741c58d860b940e29062803334d472581d9041e011c3e491d9040208d400c80ff03a607cc79f861104c9071690f88c320ca1db43c9801903221d240f986731ed103e601d80f9038a1b0c1728297119e208c0d481d9109e0ec4133828d055610048bf41c5852e1b0c1728b2c81f31b0c172807d217642d485c879305f61db446589110e9101de03b80f922a245540e28315222642fc183826c838b0c5485f91130592455a07cce8505ca00ec06880f9224244648bb820f22fa1f241d8906081f303e41d880d5210903e618388cf1d0a0b2484684a90322110c7e340d180fa42da03bc0771d0a03e40e291110c6643f410786310c36034479b817d02ae07bc7cd8235087a11ac1b18c0c81a300ec8838bc911020342190c3df267e0b0498341c580ee3a14738826e81f301dc742803b01df01f485940778c6201da041c3210106445203bc61b025601dc330408386421b048ac4077867601dc041861b02560ec41a8911b2246418c10782ff23a6071414784f518b21bac07c848301dd0d46023803b06a21af4682910f1792220462c80ff0a0247cc79f43518076233c221931922123e7474682fd80423ce2041c3b10106035406d4083919e0354221931903223dc203bc631067601dc30d8661025501de3188077010644fc881913705b30bec36091d8810701dc04142c9841e2ac2041c2a5115215542bd8082854b39d416c408383e6243c17e40778c3604ac02384f100ee4794030856b05920a942118083099a174422542a5882e164c152433b807601f485d909d21720cec45440e3888610d4071434f962e440a1a2c07d21390cb62859102860f233c3e28bea860720ec69642fda63244e217bc3df15010b3e0bb80a3808a0c0c0518a0d03a5098e23b8262855f3cfc0108fa28487110c7bb40298c6200a2055c2fd0ca5029615b824306cd020e02380ab014a020c21142878af605a213ac3df086a0e52130c55b168109662bd85ac82a3087c0a8422b8f76158c2b780b706d907861ef8374831f02bc49341718c5a194a0a8c5590ffe05442ca849a825314841a7875c81a3034462c40dd874e042a05bc4e7155102c609481271ad101f606e807d016211dc2028e8b031e07840b88fe11fbe02dc11d852102164cfc2aa8e01003d05c623b840502e2007c115812d212102de7f08fed1fbe035405b82ce83c30374058840503c2377402941e19d1602c403e80dd031e09640f0422b823e0be411584d484b33a2c05880dd00fa063c0b8803504e905c611e873308ee046499f850106d246cc2559287005e0d14218817083c33f847f686bf162e02d47f4418f8e6611dc84d8fe3047a047c26a850106d246cc2559287005e0d1417c858702e321f440b8bac823f10142aa857d1ad20be400f40b58c62) (ReplayFast.packedGroup 6 0x454c05f8fbe81df1aec075d33f0a021d92059c1310d023bb2027c0df026245540778fba800b005401b804f066a001417380eb02620a5c19a80f501663c1c0738ee481eb40640738f5881d73c1480a80b3a56a02e2044c46f01110016098857b09520cd402480eb052e1aec07a8005016602e4142835d1de503d635d828506ba3eb2075c335019a039409c80b881cb3bc403d8f4c819b44f473c82d71f5502e62bd9335158d02ce43b8cb3104602e40d482eb03b205240a581d501ca03ec2674089816621ba027ce95002b005401b804f1f9e3c3400f80cd20b23c341ef811301123da2066cfcf027e008c82f404f802a00dc02780cd01d6009480240eb806e00540668efb009e0494319821705d23a3480040cd809e00dc03cc3e1024d01de2408127268a3812027c015006e0ef403c804f2012014c80591f911023a2c9448ba10789013e03c8015006e03d4066815708f201dc07c811b01d6013c0298479196a448a07cd12100a6015c07c911e80ef05640b2815f00a601da0afc6b7016a057a0b2cbe102ca014c881416588f20f7c8e1415984a244020abd0fd00a6445418a8e8c819b3cdc79d80531e7a1adc06640f5806e1ef40934079802a00dc0ab900907024a2480081250226402c7ab86b701ea083403c900c82af00dc00a838102ae0564093850110ba059432e863105e1059687f82cb077d049e11e848106d20f24093922e82b3005401b802302af3cec09281131e7a3bac35b835c829b1f740b2413f877a0e0c14a81508047083c6bc8b93027e20d40118818827f120411e82c51af104e6437918301a5046e882805700a646e48fc910281f346e437a40f5883e0b0442e40eb824a0b3205fc4f301e9005601b80eb01aa007c00a82171fba0b647eb865d017d005677a801f1fb20a5c35d80f91fba325c0738fd71ea2197400a804303c23f4207ccfd9052e15e407c8fd7070605a47e892b30ff23d4207ccfd90d762d8a075c26f006e035407580f9042e23ac78c812501b63a3207cc21701f20bec1f0836881f318cc83840eb81aa00dc07580c901f20a5c35d811b0c6205fa07ccf1507be044c0448f7281d703ac83682970d76044c3408f6a81d703ac07c86bb052e046e34081130ef22b7207cc0c9045903ae09282450226201484682d71ee5034e2408b8e811308345c9406fa27a2e3c7a6405788f232a201bc06f00ae00dc01d90bb213a0bec7f280df2172022414090b2811300ec02b909d00de037c85c8037217615ec02488a901f242da037c05700764ccc81e40578076034c01b80570226441c801910f179608f4363813120b5015e069803b1f3208348018057220e03ac1af813880af034c01d8f99041a400c6bc883d0fba20dc8f8823d006e443c02b80af1e6a36ec0248125027d015e02b8089029a059c08d806f20b504fe88686bd252504e62aa922321f503ae8838bcb047a3732069c03b006e034c81186c101aa3f4c09882d71eb5034e01d80d3006e035400f80eb02720bec09f8d6b115104fe01b803b01a6035400f80eb027204c409f829701ce037c13b8fb4827f04c436082d71f6504e606f8131229e3edc077c6bf06b903ae8a386c102620b5c7d740e7903e08348f140d38226034a071c57b0e962d9497781ff0edd034e01d803701aa034c071807b060a3db2071c30520f5034e06a803b006e034c0718f6d1f6601242bd8c97166205647d840e3807600dc03d80d39f6e453410681a480f71b0416b403780f600dc01d909c806f01ec01d90031d1643ec31880d3220e02d401b910881a708f405a91091816107c5f2883d09ae3e646598c6a819b08f423e88cf01623702050d0ff041e35e203dc03b01a601ec7f290b30142047c45440a1807601ec85b86bb1fca034c859823d023e45fc91182f9214e40f411e8bfd06aa45fc2aa843505d6246c7bf407b807601ec069901b01aa007c99f80b5203a04fc073407b80f6034c06a813880f7034c01d873300f6038c7d78fa51bee37cc05a8fb1014203347d940e38076034c06a801f01be39c415f835c819b04fc0668fb481a700ec06980d5066a3f4a069c03b01c6085c85b86bb0cbe08f48bf82eb05f240f42bf8bcd0092034c0a540e3842e00ec0718be501aa0cd41ae8f6c81c70afc31a80c902fd034e6558d5c817f18c40b74071870a1692034c01900c30edc0c28053076e057200ec2c109a50066034803b00c2443484e801d0032034c35b910b0c6601c401d90fb062e18c405f40d3803200ec0308069221a00740f580b5221101a603480ef00c2007400c807d02fa034c07580e3016a3e72071c47702fa034c07580b50c62038c87f40eba5ee083c23b83e7046a055a069c17d01d6071c0cb80eb03a2034c88d41d18d6e034c88c41c79f421adc7cf40698032018400e807d00d2071c05a811c838f00640c881c71dd609447cb41c788ee18c41ab419788724d3c44588932372473446887c51792335c631835b181618440ec876b05d608d499681d082bf43fc7468f3881df0064030801d00d203bc0f5834e81df01a40308019003a0644077411d9e72094487f40ef816a3e7404c90fe80d3041c00c4061803a09c400c401d80d200ec00e806101a3443c35e910c80530b3401486bd1e7a0944028910280530144014406180d2007461b80190c6203440be806108ee03bc35e8fa101c6)))) (q (q (ReplayFast.packedGroup 6 0x3e688586b9221d0396032801702fe03e407281490102026c10382250aaa15ec0bc82df05d6063407d8d990866080c165916e831b0194330818d079d0596885910f2006053e35c8cc0823b3cec35c8f3e81f70194075814e81f304fc01d801702fe04745d080f902ca3cd480180fb1f310596032811702a3042479f40f980ca005c07580f8823b01940b2815102ae00ec12a81710239054623b8065022e054435d86c11e99063602e825482ff005c454818d02d105960328017196e03e20afc017054e0bcc0b4413f802e0622069d1212012326c83040b9886a1f646ca409b82b601046c2891a8103005c1518221037901de17f855b1b31019630f814b007601940af80770af2107c27480810136442c35b810b2219026e040885d0a023a1419a817f013602e435b8127201102e6093900a81033a140a081c305a101de0a5815f010200ec00b8e8b00ee43ec88591070d6e443401d82f5196646e499780b9221101de0a5815f002e01dc0b280d280ef3a2c00b814b02be02040c7816500ee444c09f8f9a80ef08ec00b8165007601dc79b817d1742401417a88810fca0f1404583d9015a093a03bc01702ca0c841ef800700ee0644802413f84760594399813f10ee0604682843d012a1b241d1418f82ca43f2040c15f029600ec00b808101a6059415f4171886a12ba040c0810173196c0c040819d16005c0a586bb032a00ec04080b92292450c21983590322407a05cc0811d16005c0a586bb032a18b40b280b91e8a05f481383a5031d02e6190831c81033a2c00b814b0d76065401d80b91f6645248a1823b010102e6745801702961aec0ca80b9037606e41178273032e0f640b8419782ca08ec8a8846b1f7502e60ec80b903e218b40c080170a42042c3ac871705560ae40e4830f10520a8c8be85b50379065601d912902ca44ba0bfc17f10ba14042bc865f0a321c2c1888b3b195e12641758ebf08de12e41e482330d15063e902813106850206040874e82df2b8487e416989ea3ae20b3c435261e36520b2c2f5110246e499c415f89ea22a414d8ac3054e06b437487550c7e04aa0a7c14f20090566312815681df0e1c0fb80ee82af005c07c4151847603120a7c0171981052e00b861f01f1052605c861f002e086c072413f8f8a47dc64541399f360d2c888411f846206e208ecfb70d723eca075ccb701d5046e06a811982e6001a07dc23d08fa063c17a40f997b2233c8b287c5191503d617d8bd481df008411840e5837207c414e40a583060292069c315029d033601c801e81970ab461240c785ce31f205fc04904b101a603480048033006400240b983ea0a82050c21303290226044803b00fa3f9204fc361081d02563a792170ce5022601d800500fa425404a90bb007242cc04490b9213a047c085408980fa00ec0444095807608e4300909c811306d484e40758d6e3a6a01bc03b043e19740a88623089a000462283390b2a0a7a002c037000a01f2028c4d509a601b426b8be2809f1f8c1c74035824e02c428092eb05b9001601a800480530c9480540239f3e1ae47d1401589d615e442e8229055100160148405006e00140118efb077a2e8400a81172001005600a8029000a008c01b8405077a2e84027805118fa2f648c180750789013e99f857d0a02027c9439009110247e406f900a805300140119005002a00dc00280231df615ec74a9289200202e4437918326161352011c037009e11e40118095000a00540448117016a00a2044c0df1e7a02d47618f3e809f00540118095006e00141de80a1009e0f7c0448bcb01a6381443e888109ae34bc98391170c121344280823d06d21d0c35140898cba02e404488d2809f013c87e40a1802a3cdc027c0490cba0962011c095006e001400a8023009d00a606f9103054a3a6a011c0a1023a008c7998433162e46c4280933f09aa0ddc01440a18142008c08e40a19e663cec79c8433162e46c435c8501267e3cfa027c095000a00dc00a83bd017e032c06680c7014243f45e5808307be381426b861b009d02862bd84d50a02383443c887d234e45f405c80a0818f031c066cf371e7215ec24084d50a02083c11383c88197033419a80ca819b34e479b40bf812a001400a8037019a039405f80c681d7444c35c9116818f120406340e59e763cdc79f857b0d7210743b240cd866a3cdc065c32121f9031e3049177110245f45c780a0812b18cc04a8107006d025600280151cee025205fc0230595025600a8e95222e444c35c80370f7a1d92037c20d1f35001604a806f000a005401b80c71ce203340658e8d0d7e1b0405f40cd9ce23bf478386c11d0204c477240cba0321b040e240c7812a00140288036812b001400a806f006e0c14780863320220f7c190902b0d823a22037c005006e00940028015006e18cc1828e7111d644cc7a480df01063a32027c7250dc6032c3c44005809e001400a803700de02cc04a40bf81be40d2059c6bb15c1025608c80df02620b447b080c705ae405473b903280df409c14b86bb00de40ac318809480df02d45969024809f00dc0278e9f006e005405f80b3006e005402780bf08f203ac5ec8adf230610ac03782fb079e081c3c880cd171e0392075c0c9065600da05fd33f0a0203ac14583688167037c172404f806e0054002804f052e1aec05980ef077e0a1401186812266) (q (ReplayFast.packedGroup 6 0x6c2bd809b09a6007426a84d707b20f7c28080d901ca05b417e40e5906e20f48c18cb302f503662bd809b05d204f412e843e812710ac1b8408380ce00fc008802d00e6006c04984f518b222a42e2858102c6073c27a801b01721d740414093807e05cc033802d00e6006c05c80830eba135c5d08b748107020c04982e88173006c0a88f3680cf064401fc02d00e6004401f801b18b222a4280857b00ce02e410680d90482403206cc8a90af6158c27a86bd01b2002c09140d980361d7483182e902c23cf205cc01b0171019e00d804701fe02e410680d900ce3cfa06cc20d008e03fc35e852120c63cf43e480f7107902e67d186bd075d00fe454855509ea1b0c00d803f01721d74041406781ee019a05cc20d237e02e466f8e3307ba164418c812101a713fc26f403f8036008e0798f9a802300b403980110046044c01f406b8042119c79f830b1e1900fe01c803d22ee45f400d80d301020834916900d01ca3f3a01ec4a90e9604bc5ec81df1ead00e602380ff1d1a04bc77540238022044c039801b05ca00440168023041a00e406382692456066c08e8835051e18b40058be7087a0b2c32e82f08073006c02380ff023a006c2f48022802300b4039801b00d6182446291cd01b200440849117007a401401f80ff00723cda01ed17722fa326c003804100790426039801b0066051c00f8215021e04248064147805a01cc03588c5239a182406c80110072010401e810f02e63bea087c02d00e601ac0c880d9918a47348bb917d0036036488b8f9b041a48b494b87c9200a043c79b40d98036036401780f382123e8a06ccbd922ca45dc8be860923721f944408239245a11e48f78bdb24e648148ca8b83233a082c104808d0b0e16dc1ee83db067e0b0c6f68de910d101ae016807300360b94075825100d60472039c03300f900f60ad801122ee45f430487e5047248b4902820705d601cc16f80ad06d500e60ee83df01e600f2017c8c5239a45dc8be860923721f74106936f075610d402c805b1b2a0d6c94b81ab03b611c405d81210b160c7c1268154805b00cc0df802f01123a2c80090fb08d2052401c90ff005a00e487f801b245a45fc10681f3050e3e5a016c0330112006c047802d05b500e600d81fb02da023c16d88370c3618b40ef402f807200cc0a38e8b21f6426c00d82db220a00bc196823b0762416499d883e805f00cc84d801b220a440c87e832d04760364131802f055638f400f4039828e05247458047006600e484d88a918b203fc2b785630af6143c79981f306da07741f890fe828f052402380ff02923a2c0198039028e023c0888f32829300cc0a4801b1d16426a0a4ce8b21fa43ec0849104828f01f4853413d8af60b1c14c41399e7a1af479f412d88f2220c4498b4c81471b04051837e823f3cfc0848f34822f00340c240fd8cba4daa07dc7df0f8a03e602d80ed82422f52072c2ff0d720f3a00ac383002a107a060c65d089a18ea000c0010f7d027e2908390803b007426a409b8cba12a40ba409388f2045a032c02100d500ce03281651d1600cc0a5808f9cf2441435c91008067187c01940819f463d5c64d8f6880670394049803b00ca00cc0be81470102023c0ab80c701d603e411c8479013604b4076409b8136155404f8dcd015a0302047c1390067039401d8065002e03ec0a48033221e3e64885905b0d7233048018185067a441a019c0fb0292024c032801701fa0614019806b05c900ce07e8065002e024c0c280ff006601ac0df8bd92306023c15582bd15fe060c0ec8aa7068e48ea047cd5f1202140404783c707b2093a07ec0fb012603f4077809281f7024c0c9801703ee047a072c0c900ca04f40a3809302fa03ec00b80ff02e601ac02f82e503b2039209ec0fb01260194035814f05ca055a035c0ff0216148409e806a828f020415388a9028e1a845d7414f82fe0522035c10b0eba1484035936481f70324049802101f5051e27a82a70dd504e6010809281f703ec00b8093030a019408f818903b2062c17280e481f722a42bd814881cb035457f8cc105623f6a049c0fb01ca00ec03280171d1606140ae809321f6441482c90fd03e6156c6b840938c3e039400b81850322057407d803b00ca052409c8093221e3e64883833d20b504e6172802302e203aa049c15901ca005c0ae81910292061407d8e8b007601940a3813908ee024a07dc0c901f6039403280171d1606440ae81f31d1601940a48e7922e103ee0728191029e03ec0a4c29b115205a40af8223199503ee0a780e5002e061401d8065029203ec3048cb32372035401d800702ce3db20a4c065029218247468cb32372035400381671dcd053e00b815d01c9051e17282cb01d64bdc25740e58c3e0392049c14715be06cc9288092828f43f488381b31e6d03960728065002e3a2c0df8179220a40042348147029e44020bcce8b00ca05940728e7902ad05960bf819481cb05e4072803b00ca005c0ca816500ca03940ca8179031a3f3c80682ff031d065614d88a918b205a419b85c51996167c0098580831f031c8b8418d847205e40728065002e051c0c68cc105ca18b40ef848105ea20dc4408c9b171e3cfa0c6c065002e03b4660417981ca019400b8179053622a462c8169066e1714665859f033a16020bcc0e500ca055c0a4c0d501d903ee35d86c12299) (ReplayFast.packedGroup 6 0x3948664085812609240138085267e39c428080a90d760aca042c03b016a039201ec46f00b208040568085046a00f401340e581ca425426290d9066a4c1c2be933f09f6024c26b81311f1610d407880a9091a1c2c87486bf197503c635d8e8081cb131486c8335260e024c26b80e5047e04c47c540e5852e00c405440e38be20062070c09d004d037e5cf865081b3310417240c780464332060c01702b902a605480c0818706440134035804205f40498035004d00761ef801c8183414c05c90d3056a0304013804500760ec487380930186066486f40c388ee02640d98f9102fa3cb2060c2b5050a43da05cd05321a600ec19a857d0216439c04982bb15c102a606a90d2814f083c2ce40938136024c86d40a38146015484b8e7f1f19026e02a809b212d0156867803b21c6132486d8055014e07dc56190ee814f00ec8718055070e081c00686bb01aa001c0ae9293004d026e01d90e3219e029c04d8c59115213d429090f10d7e02a4005810d01fe073c078833322e9029e867809b18b2148487886bf023602a204dc09b014e08347c640a7a19e035408c8054813743bc04d80a71046069c0ec81ab051e02a4005810d043248ea053d0ef0136233a02ac05521e23cac74686bf219d015602a80a721dd02a67468f2a814f3cac5ee90ce81470bec867409b8d76433a04bc313004d024e57280c9219d020e240847d21c5020603e909480e717f43988736809b01cc014804d000901ce361800500cf189400281e90c6200fc0e981ed15a2092c40180aa80cb005c3128e93043a019a026c00102c900a674580290076407a014c037202a00a40198ffb007e1904000903320621bd444080371c5a38ac78283df036647cc67092b70b721284281858d117100fe06f8124806f00040634029800a3fec04480012066405446787c5004600bc40f90311ec201947468f04804f3fc4014803b1fea009c7fe80011ffe1af446787c511da00dc7fc803f08de03d47aa802101c63be40d98ff2807f00047ff80271ffa00a435e88ed009215ec01b8ff9119e1f145b284230a22146c22980f51ea900de014804900023ffc0138ffd0d7a00ec7fa8037011203047f98e8d01de3be201bcaa3005215ec01b88a91ff500de0008fff006e3fe464b8ff0806f00a432e803b1fea009c7fe80011ffe1af446291cd006e3fcc30c812b09523a3477c8021021a01347aa4037800200dc014c03b1fea3fdc01481071fe500a60008fff004e3ff435e803b1fea2a847e68e8d1df205cc7fb80271ffa00047ff86bd1d023d52013c03b1fea009c77c80011ffe1d747f886c109e63a347f94027804e3fe40148f55042600047ff810b00aa3fc42aa8ffb05f6025a014c00100c9009e00080651eaa009c7f980011ffe00ec7fa8619030219747fb843501463fc2013c02709920222013c0011ffe003c7598ffb0d7200ec7fa80271ff2083c27984d117b21f4c280918308560f1c1ec8ca0804f00047ff800f1d663fec35c803b1fea00fc1fc86231fee009c27284eb16820e5c188400180020014264803b0052403c0148073000200ec040808306124082041c03b00521afc8014081800200a401d8081016a4072040c03b00e600a498a901a805300a4570802900e6000400286411d163c047469010805301cc0408083004a00a2041d0290d7e4012040c07306120002014c2d1005101ce00080158cbe01ca000c03b00fe3fd40008ff3048a041c7fb4001800201fc00a81411fed005603f800104223a1c7fc400180fe00047fd8015042e3fda00ac07f00023fec01d80251fe9000603f8ffd00763fd436186b70106020430e80010029020e041808900fe3fcc7fe86b700763fd474483d9119e208c7468ef915c23fdc5f280c31ea9020e03f8ff31ffa1adc01d8ff51d120f647468ef90d86003436281f715c23fdc5f2885d05c2079a040cae11fed01fe019801b0111019e03381b880f3037c00c407783c64c12033c62500cd01ce7428bf3000901c686b806f81aa415a035c0d52195019e22c821d240d0136106804d0016335c0d581d9051e01c45e8403f801e0dba01ec045014d00e601990a7003644aa017c023119e0ac417d87c5109e038447a4009821a002403281330a42042c2b888b4805b03fc7984023807600460168023005e00440978f990222008479a402d8022441c01680111f32008c00d802f0c12233c3f291b90f8a00e480192050a9e01041b240398022008c017811104bd00b600891070046006c887802d0066083421a8077003e008c106802f00224dbc91681dd2006064c79a402f8022008c00d910f0d7a443435c80552215008e0088033213900460168073002245dc8be801b037e008c01780391d1a01ac30488810af6134c26a84d70a0232ec04983c8807345dc8be801b007a04bc040402f804600b4039801122ee45f400d807f1d1a00bc02683b102fa33fc054402f805a01cc01180110071008e0168073002245dc8be801b00463a3405c802f007e3a6c88b8c9b023100fe5709004805f00bc9168e9b00dd00be1699004804700b4039801100363a34011817d023e3cda011c07f003600cc01f801f005e0834011402fa2ee45f400d83cf0f921de40179116807f064c746807f1dd600bc79b4011807e0044039801b005a019c041809b01b2015403c80da81b30154174409b8086))) (q (ReplayFast.packedGroup 6 0x3a1442e8001000a14048248127018d007e0198093000a3c9c12880c6803700147c340098012196c5f980068013001c019801e800f00d400380690059001e01c801b001201a4003875d0216050426b85551c66024a003c03100d2002401c801b0cb61ccc01d80a90086232c74088cd0126001c2bc885d04d6107c036851b093612ec25b84d70ed6093c36c82970091010e00d8037015100e6034801b003f017499e40098072006c034800900ba01ac00f4039801201a401d9093000a0042004c009006b001401140098012022403481911ef10026034805d0036007c0048031015200e426a885d0aaa024c02180451f26094401a8f2e808b006c03a802701aa00aa021c01b012600ec8748f8b0d6e064404191c080731404034805d0036007c399803b0072024c0038be50002049c7c5403980ba01a400d801f001200c403881910002006c03480a901aa031c03a90d4803f007c5f28f66801301a4002801b018e3e1c5f281910eba042c04980010012135c2aa8ab31e4d00de35d86b721a900be005809321960bfc66f802b83223e1a012c02300161ae40544013846e340c052400f8c6a03f2003c0931d0a002a002c00700060014019801702fe0574007802f0132009c74f80a8801f000c002801702ba00cc3e08027047a00ec0028033000604c400b87c11f1603240ae800f1e52009c057800700aa125c872805d00162d1c41b91f10106022a003c003027e0012001c005002e001c0098c9d000615ac27981991cd61f2c20c85510a7e146c2254013800a005c06a801300661f048254013800a001c01580d5120a011c009801700661f040778f67004e0e74785400781aa001c002802b00660354017802520ae1b045704025805e00ac002803301aa009405980b8805f0244002402b800a00cc06a803b01224132014c053030a00fa002c0d5007600a400f802b005e413400c8005076e0612017c03b015a153c0cf9170805701f403480d50052007c015802f0282415c03d88eb01863d9a017c02f05160a248cd402f84760212015c06901aa00a400f802b00362f940678f67008a233a015c0690052035406d802b0016423c15888cf0162018c02280bc805700a406a80db00d2007c01d82fb00564764828837d0cba412c304807b1ece0084021805e80570bec01480d501b645c2014c02b005204a40444029819200ac5728131005200ec03c875d0216135c27a85550af615f4071802f1f4a44a413e912a805f00ec017823b1f1500be719914304fa451a015c019026200a401d802b005e00dc7c590d9008a39dc4498877009500de745803900f63e92017c03b00e500ae0988029007600ac0448f7f21720ec435f91770c1242cc4478cb302cd00ae00c8131005200ec0158f8b1f6a006c0178fb680570064014803b008a224c43b8037260e012c015803b115231640b3857b1ce600bc8a3404b8016207c41a91cd014500de01d84f500570afc467402980d2029c11a8029005600dc11e8026808b208c3e28ac904fe0d6a01bc49d016e11bc05482490d760a5c00580e7009602740d98193019900ae04480f1008a0ec424e81310332024c2378f7905ee424a014c0a700fe00a412483b100fa08d424e846f02ba483c08a81dd038200dc01586c105160a0c0e6827a805705dc022860911020f242808acd0056035c7a28913028900de35d829701c2233a014c239011200dc0148115119e0a5c0e080e19046213c0d581fd051901fe053823500fe02de13c80b7093a483c2f98b3280ff029c11c808900fe04540ee80f31e0e04c403d8ee4814f029c042828b051245ea053c0e100d2029c07840f381fe13d44548137039d029e09880f300ba39c405380a90ada0802079c601001503c604481931e350386078806901c60384190833501260174983857d21ba027412384970001038619a8093260e15f412380e081e3068c044824901c7180407140a38d8200ec84a81311f162b2c0548633115243640b3857b0145038e07880e3040a20dc8b280690016072c144917e81e300cc048800a81c70bec071800b01cb024403440e385160212063c03b018d01ce74590a6803b007430f81e90c6202ac69e8073257d037e2fe8730803b187c00e8b9f1a7a1cda066c1311dd102760988f88810310cc08091b1111614048d382ec80e303547c3406f82ca02a202fd04d04ca3c2a024c03b10c6433474690ca805b00ec040401d83ca18c406f400f83ee017c07f400ba1ae002c0078f9502e601ba007c00f21c200740498435095e032c740400f801600ec875801d01260274007802702ba01c2005c01d012600ec8758f310016041c870401d803a43841498e9520ad007603880cd009215ec00e802c819b00ec875402f8d7a00ba041c083035d031606a8022816306d401140ad8066033204cc03300a9021606280228017002c13a8f9480170f7c1de84050322009c23c91bd21d608f40498479086a3e542158085040e04b43f3808b011a02b4058905700824a14005804f1e6221f4043408584021f14096405d813203c4262865b010a0cd402e8105016a04c402a90d50152432c7c386b71d01021604c809101e2021204cc0f10c32038c04c8085866a021204cc61901c6039407884c50cb6432c19a8181020a024c86a80a902621adc04c8f8681cb03c401d80e481e315f41d6807e81cb) (q (ReplayFast.packedGroup 5 0x84c07d4011887a084c35b91f9029a0f3a007c00f018a000400290d0801f0e640008069001e004417c801522221e6472a86411e7100460078015000a01a40058399000244443cc8e91107a47e41019119040e18a409a8e551e71003e0048001000a4472005c00f0016003400080052235003e005800f00260044005800d002e20f474880151e8d005e2538f3c802710f410980128023002c00680090002456c109843d00223d3c009cb5307be21c4247917d01d90046005800f8c8201a2005c0c50012002c007809b0282001486a400f886a12bc00090f321aa0c5c3e284a680130bfc0048213087a2f5441b883d106a47c43ee8cb311a2334c02c805b16a60e7c1d18673244a19c4258859107ba1db426f88a724b206c445b8ae708fe05ac11e808c80130bfc000800500464344034800d22361af48bf823524bd0006004800300d200040b280670182000401d8009000a003c00680d0801f002401d80010a9e005c014800f15ba0132004c0050011003e03282b70182004c0c18102801b018401f400980121314000803b0022003c00590912196006c00f90d5001a024c0128e8d022e3c9a006c001001200ec008800f0016007c86a86f51966006c26290cb212200bc013800d1e4e0f7c5c3802a801b0034016402f800200ec008800f0016007c76190d4805b05f40ae8f87067a412200fc01b001200ec008800f2122131486580010016233c00f87c5001a0374049865d017e061404b90488037002401d8011001e4244000800b0d7201ba007c0690c8201a4000802d003604e40078308803700040168f3f003601a48bb802f1e6e11dc9728cb5086a3c3477581870082013c026402f800200b479f8069001e3cf4761804d002e34d2016c01b07be3a2400d80690c4a0004128816501b21974075401b8036131403486250002023c4658bd911f6236c56882ab005a003c0b7402d8c6201a40f49103065a1bf438c81d30ca208d4352869c8037002403e800102c9002601a8001034201a400584c5000a432c0048609110246e400d8093005a009c01890490ab600ba018d0cb119e1f143ef81311f0e083421a803d075500b6034805724e6021c82484351e4e05cc7c3401b898a068403480052196002430c8001001619740c090d50036009676180268037068403480471d1a03fc7934009834201a40028001000f032c04f8024800700140634001898a0004004865b000e00cc05a821102761b141478031015200dc46588cd00a218248dc80330aaa15e402a8d950035000602e8001000e00cc0048031016a02a401b8003003f3c9c74680c68003002432d80070c4a01746208033003e) (ReplayFast.packedGroup 4 0x50046001407280011d16432a000c00301ca0014000803521a200247c38007012610cc0408477004e2e440be8f26800f000c002803501ca000486880091f0e2f940058f27000e3a32005c0211f0d000e005800d00062b4400c400d801a000a005c003001a000c00c81e900022b0c00c81e90c3e18c400e8077036e0b54055800b01be1ad2005c14301550026109800f087a00243e9800b0d7600441d18b7710e21f6c8be88c31216016c3a78bd50ce6095c259832706820c0442d8bb11af202ec34b8b9080231aec109843d0d92136c04a867311aa235c3ee87c500b62f5418c834124d60552005c213087a003c3e98009119e0f3c5ef8dcf0fbe1f1426d877100b61d3c0aa834100162002007c43d0012084c008801300b61f7446a86730b1e20f43a78bd506820c6c050800f0ee9004e008843d0012004c33988d511ae32cc3e2839f17aa0f7418c80148027096c193843d00260e7c1ee80158b22034a009c43d19660282008c213087a00241d1887119661f6c8be88c300b61d3c5ea8673068202841938153001f245c005c855000a0c02004c00f042610f400483a310e21f6c8be80f88013002c007843d0012135c2688501002238441cf4011802210f410983dd0026235c33980150fba20f45ea82ef1aed0056074805a8027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42964 : (runProg 6 (evenMask 217) (s42964,get4 s42964 0) p42964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h67 h74 h75 h85 h89 h105 h116 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s42964 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R Z7118 u89 89),(R u65 Z20 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4422,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u116 Z1864 116),Z5280,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2483 112),Z6094,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z308,Z3649,Z7466,Z308⟩,⟨Z1261,Z4733,Z1261,Z1261⟩,⟨(R u55 Z1996 55),Z5468,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2777,Z6400,Z2777,Z2777⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3860,(R Z7694 u89 89),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1489,Z4894,Z1489,Z1489⟩,⟨Z2189,Z5652,Z2189,Z2189⟩,⟨(R Z3025 u51 51),Z6740,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z766,Z4162,Z766,Z766⟩,⟨(R u96 Z1647 96),Z5108,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2345,Z5833,Z2345,Z2345⟩,⟨Z3193,Z6951,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z159,Z3495,Z7143,Z159⟩,⟨Z1138,Z4498,Z1138,Z1138⟩,⟨(R Z1918 u97 97),Z5308,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2553 113),Z6136,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z346,Z3710,(R Z7517 u89 89),Z346⟩,⟨(R u74 Z1347 74),Z4766,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2032 48),Z5505,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 (R Z2811 u53 53) 55),(R Z6499 u89 89),(R u55 (R Z2811 u53 53) 55),(R u55 (R Z2811 u53 53) 55)⟩⟩,⟨⟨(R u9 Z624 9),Z3878,(R Z7731 u89 89),(R u9 Z624 9)⟩,⟨(R u32 Z1532 32),Z4948,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z5720,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨(R Z3077 u52 52),Z6801,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z883,Z4226,Z883,Z883⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5164,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z5867,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3256,(R Z6990 u89 89),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3528,Z7406,(R u65 Z225 65)⟩,⟨Z1180,Z4582,Z1180,Z1180⟩,⟨Z1948,Z5386,Z1948,Z1948⟩,⟨(R u116 Z2664 116),(R Z6307 u89 89),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z382,Z3763,Z7544,Z382⟩,⟨(R u32 Z1414 32),Z4799,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2071 112),Z5543,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u49 Z2911 49),Z6568,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z664,Z4006,Z7771,Z664⟩,⟨(R u32 Z1574 32),Z5041,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2269 112),Z5757,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3117,Z6843,Z3117,Z3117⟩⟩,⟨⟨Z941,Z4294,Z941,Z941⟩,⟨(R (R Z1786 u33 33) u51 51),Z5204,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2410 48),Z5972,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3322,Z7028,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z277,Z3615,(R Z7441 u89 89),Z277⟩,⟨(R u32 Z1218 32),Z4662,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1970,Z5427,Z1970,Z1970⟩,⟨(R (R Z2731 u85 85) u119 119),Z6345,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨(R u74 Z501 74),Z3824,Z7596,(R u74 Z501 74)⟩,⟨(R u96 Z1452 96),Z4850,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2161 u10 10) u41 41),Z5579,(R (R Z2161 u10 10) u41 41),(R (R Z2161 u10 10) u41 41)⟩,⟨Z2991,Z6710,Z2991,Z2991⟩⟩,⟨⟨Z706,Z4082,Z706,Z706⟩,⟨(R u96 Z1606 96),Z5072,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2319,Z5798,Z2319,Z2319⟩,⟨(R Z3153 u121 121),Z6898,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z1015 u52 52),Z4358,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1840,Z5233,Z1840,Z1840⟩,⟨(R u48 Z2465 48),Z6046,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3384,(R Z7084 u89 89),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3456,(R Z7125 u89 89),(R u65 Z62 65)⟩,⟨(R u21 Z1096 21),Z4438,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5287,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6111,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3660,Z7482,(R (R Z321 u3 3) u5 5)⟩,⟨(R u9 Z1270 9),Z4751,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2010,Z5478,Z2010,Z2010⟩,⟨Z2782,Z6412,Z2782,Z2782⟩⟩,⟨⟨(R Z590 u11 11),Z3864,(R Z7700 u89 89),(R Z590 u11 11)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4902,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R Z2212 u11 11) u41 41),Z5679,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3035,Z6779,Z3035,Z3035⟩⟩,⟨⟨Z774,Z4178,Z774,Z774⟩,⟨(R u96 Z1651 96),Z5134,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2351 48),Z5837,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3206,Z6961,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3501,Z7150,(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1142 u85 85),Z4518,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1923 u97 97),Z5312,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2557 113),Z6152,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3716,Z7523,(R Z351 u67 67)⟩,⟨(R Z1355 u89 89),Z4773,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2041 48),Z5521,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u55 Z2844 55),(R Z6514 u89 89),(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨(R u9 Z631 9),Z3882,Z7738,(R u9 Z631 9)⟩,⟨(R u96 Z1546 96),Z4961,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2235 75),Z5727,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u116 Z3086 116),Z6809,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4242,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1751,Z5177,Z1751,Z1751⟩,⟨(R u112 Z2389 112),Z5871,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R Z3262 u119 119),Z6996,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3555,(R Z7412 u89 89),(R u65 Z238 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4606,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1954,Z5393,Z1954,Z1954⟩,⟨(R u116 Z2672 116),Z6314,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z398,Z3769,Z7566,Z398⟩,⟨(R u32 Z1424 32),Z4805,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2079,Z5557,Z2079,Z2079⟩,⟨Z2952,Z6592,Z2952,Z2952⟩⟩,⟨⟨(R Z669 u73 73),Z4026,Z7788,(R Z669 u73 73)⟩,⟨(R u32 Z1578 32),Z5056,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),Z5767,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3127 u53 53),Z6862,(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4310,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5213,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),Z5996,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3333,Z7036,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z287,Z3619,Z7445,Z287⟩,⟨(R u96 Z1232 96),Z4682,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1974,Z5453,Z1974,Z1974⟩,⟨Z2750,Z6350,Z2750,Z2750⟩⟩,⟨⟨(R u74 Z505 74),Z3828,Z7603,(R u74 Z505 74)⟩,⟨Z1463,Z4858,Z1463,Z1463⟩,⟨(R u105 (R u74 Z2166 74) 105),Z5583,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,⟨(R Z2996 u121 121),Z6718,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z738,Z4106,Z738,Z738⟩,⟨(R u32 Z1628 32),Z5081,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2329,Z5807,Z2329,Z2329⟩,⟨(R Z3157 u121 121),(R Z6935 u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u116 Z1019 116),Z4374,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1846,Z5253,Z1846,Z1846⟩,⟨(R u48 Z2471 48),(R Z6057 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3392,Z7090,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3463,Z7129,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u21 Z1103 21),Z4458,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1899,Z5293,Z1899,Z1899⟩,⟨(R u113 Z2511 113),Z6116,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z329,Z3668,(R Z7490 u89 89),Z329⟩,⟨Z1309,Z4757,Z1309,Z1309⟩,⟨Z2021,Z5484,Z2021,Z2021⟩,⟨Z2786,Z6432,Z2786,Z2786⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3870,(R Z7707 u89 89),(R u75 (R u74 Z595 74) 75)⟩,⟨(R (R Z1518 u85 85) u89 89),Z4916,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z5691,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨(R Z3047 u121 121),Z6785,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4194,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),Z5146,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2361 48),Z5851,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3211,Z6968,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z186,Z3512,Z7170,Z186⟩,⟨(R Z1146 u85 85),Z4534,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1929,Z5359,Z1929,Z1929⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6164,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z356,Z3737,Z7530,Z356⟩,⟨Z1375,Z4779,Z1375,Z1375⟩,⟨(R u48 Z2048 48),Z5529,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2882,(R Z6528 u89 89),Z2882,Z2882⟩⟩,⟨⟨Z647,Z3974,Z7746,Z647⟩,⟨(R u96 Z1556 96),Z5002,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2248 48),Z5733,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3101,Z6817,Z3101,Z3101⟩⟩,⟨⟨Z923,Z4258,Z923,Z923⟩,⟨Z1758,Z5186,Z1758,Z1758⟩,⟨(R u48 Z2402 48),Z5895,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7004,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z262,Z3564,Z7418,Z262⟩,⟨Z1201,Z4630,Z1201,Z1201⟩,⟨Z1958,Z5413,Z1958,Z1958⟩,⟨(R u116 Z2676 116),Z6330,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z404,Z3810,(R Z7583 u89 89),Z404⟩,⟨(R u32 Z1431 32),Z4815,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z5562,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z2962,Z6620,Z2962,Z2962⟩⟩,⟨⟨Z680,Z4046,Z7809,Z680⟩,⟨(R u32 Z1582 32),Z5063,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2286 112),Z5784,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3134,Z6886,Z3134,Z3134⟩⟩,⟨⟨(R Z983 u67 67),Z4326,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5221,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2434 112),Z6020,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3351,Z7072,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z293,Z3635,Z7452,Z293⟩,⟨(R u96 Z1241 96),Z4702,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1978,Z5457,Z1978,Z1978⟩,⟨(R (R Z2757 u50 50) u53 53),Z6364,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3832,Z7610,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u21 Z1475 21),Z4864,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u105 Z2170 105),Z5603,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z3005,Z6728,Z3005,Z3005⟩⟩,⟨⟨(R Z747 u11 11),Z4126,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1636 32),Z5092,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u105 Z2333 105),Z5812,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3176,Z6941,Z3176,Z3176⟩⟩,⟨⟨(R u116 Z1028 116),Z4390,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1851,Z5259,Z1851,Z1851⟩,⟨(R u112 Z2475 112),Z6064,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3397,(R Z7096 u89 89),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3488,Z7136,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1121,Z4474,Z1121,Z1121⟩,⟨Z1906,Z5303,Z1906,Z1906⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6127 u89 89),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z336,Z3674,Z7500,Z336⟩,⟨Z1325,Z4761,Z1325,Z1325⟩,⟨(R Z2027 u119 119),Z5490,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 Z2807 55),(R Z6494 u89 89),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z618,Z3874,(R Z7724 u89 89),Z618⟩,⟨(R u32 Z1522 32),Z4931,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2227 105),Z5706,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3052,Z6792,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4210,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,Z5153,Z1712,Z1712⟩,⟨(R u112 Z2375 112),Z5861,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u55 Z3228 55),(R Z6983 u89 89),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3521,(R Z7400 u89 89),(R Z190 u67 67)⟩,⟨(R u21 Z1160 21),Z4550,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1934,Z5374,Z1934,Z1934⟩,⟨(R u116 Z2659 116),Z6298,(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z377,Z3759,Z7537,Z377⟩,⟨(R u75 Z1405 75),Z4784,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2064 112),Z5537,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2898 49),Z6540,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z654,Z3990,Z7762,Z654⟩,⟨(R u96 Z1560 96),Z5019,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2255 48),Z5746,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3109,(R Z6834 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z932,Z4274,Z932,Z932⟩,⟨(R Z1762 u97 97),Z5192,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2406 48),Z5956,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7011,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3594,(R Z7434 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z4646,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1966,Z5420,Z1966,Z1966⟩,⟨(R u116 Z2680 116),Z6341,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3818,Z7588,(R u74 Z497 74)⟩,⟨(R u96 Z1445 96),Z4822,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2150,Z5570,Z2150,Z2150⟩,⟨(R Z2971 u50 50),Z6684,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R Z697 u10 10),Z4066,Z7817,(R Z697 u10 10)⟩,⟨(R u96 Z1602 96),Z5068,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2309,Z5791,Z2309,Z2309⟩,⟨Z3145,Z6891,Z3145,Z3145⟩⟩,⟨⟨Z989,Z4342,Z989,Z989⟩,⟨Z1818,Z5227,Z1818,Z1818⟩,⟨(R u48 Z2456 48),Z6030,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3372,Z7079,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z297,Z3642,Z7459,Z297⟩,⟨(R u96 Z1247 96),Z4718,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1990,Z5461,Z1990,Z1990⟩,⟨Z2770,Z6384,Z2770,Z2770⟩⟩,⟨⟨(R u75 Z548 75),Z3854,Z7632,(R u75 Z548 75)⟩,⟨(R u21 Z1483 21),Z4881,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u74 Z2178 74),Z5637,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3015,Z6735,Z3015,Z3015⟩⟩,⟨⟨(R u75 Z762 75),Z4146,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1643 96),Z5101,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u105 Z2338 105),Z5816,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3184,Z6946,Z3184,Z3184⟩⟩,⟨⟨(R u116 Z1035 116),Z4406,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1857,Z5267,Z1857,Z1857⟩,⟨(R u112 Z2479 112),Z6068,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3434,Z7102,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z7119 u89 89),(R u65 Z22 65)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4426,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1866,Z5281,Z1866,Z1866⟩,⟨(R u112 Z2484 112),Z6096,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z309,Z3651,Z7467,Z309⟩,⟨(R u9 Z1264 9),Z4741,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u55 Z1997 55),Z5473,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2779,(R Z6406 u89 89),Z2779,Z2779⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3861,(R Z7695 u89 89),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1502,Z4897,Z1502,Z1502⟩,⟨Z2197,Z5658,Z2197,Z2197⟩,⟨Z3030,Z6743,Z3030,Z3030⟩⟩,⟨⟨(R u75 Z767 75),Z4166,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1648 96),Z5111,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2348,Z5834,Z2348,Z2348⟩,⟨Z3201,Z6954,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z160,Z3496,Z7144,Z160⟩,⟨Z1139,Z4502,Z1139,Z1139⟩,⟨(R Z1919 u97 97),Z5309,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2554 113),Z6138,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3712,(R Z7520 u89 89),(R Z347 u67 67)⟩,⟨(R u74 Z1350 74),Z4767,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2035 48),Z5507,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z6500 u89 89),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u9 Z625 9),Z3879,(R Z7732 u89 89),(R u9 Z625 9)⟩,⟨(R u32 Z1533 32),Z4950,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2232,Z5721,Z2232,Z2232⟩,⟨(R Z3078 u52 52),Z6804,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z894,Z4230,Z894,Z894⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5165,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2386 112),Z5868,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3258 u119 119),(R Z6991 u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3531,Z7408,(R u65 Z227 65)⟩,⟨Z1191,Z4586,Z1191,Z1191⟩,⟨Z1950,Z5388,Z1950,Z1950⟩,⟨(R u116 Z2669 116),(R Z6308 u89 89),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z383,Z3764,Z7545,Z383⟩,⟨(R u32 Z1418 32),Z4802,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2073 112),Z5547,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,Z6570,Z2946,Z2946⟩⟩,⟨⟨(R Z665 u73 73),Z4010,Z7773,(R Z665 u73 73)⟩,⟨(R u32 Z1575 32),Z5052,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2273 112),Z5759,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3118,Z6858,Z3118,Z3118⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4298,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5206,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2411 48),Z5980,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3326,Z7029,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z281,Z3616,(R Z7442 u89 89),Z281⟩,⟨(R u32 Z1219 32),Z4666,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1971,Z5429,Z1971,Z1971⟩,⟨Z2734,Z6346,Z2734,Z2734⟩⟩,⟨⟨(R u74 Z502 74),Z3825,Z7597,(R u74 Z502 74)⟩,⟨(R u96 Z1456 96),Z4851,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2162 u10 10),Z5580,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2993 u121 121),Z6712,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4086,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1607 96),Z5073,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u105 Z2326 105),Z5801,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R Z3154 u121 121),Z6899,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z1016,Z4362,Z1016,Z1016⟩,⟨(R Z1843 u52 52),Z5234,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2466 48),Z6048,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3385,Z7085,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3458,(R Z7126 u89 89),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1100 21),Z4442,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5288,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2506 113),Z6112,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3661,Z7486,(R (R Z323 u3 3) u5 5)⟩,⟨(R u9 Z1273 9),Z4753,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z2014,Z5479,Z2014,Z2014⟩,⟨Z2783,Z6416,Z2783,Z2783⟩⟩,⟨⟨(R Z591 u10 10),Z3866,(R Z7702 u89 89),(R Z591 u10 10)⟩,⟨(R Z1515 u89 89),Z4903,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2214 u11 11),Z5685,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3042,Z6780,Z3042,Z3042⟩⟩,⟨⟨Z777,Z4182,Z777,Z777⟩,⟨(R u96 Z1652 96),Z5137,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2352 48),Z5842,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3207,Z6962,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z178,Z3505,Z7151,Z178⟩,⟨(R Z1143 u85 85),Z4522,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1924,Z5330,Z1924,Z1924⟩,⟨(R u113 Z2558 113),Z6157,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3719,Z7526,(R Z352 u67 67)⟩,⟨Z1360,Z4774,Z1360,Z1360⟩,⟨(R u48 Z2044 48),Z5524,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2866 u52 52),(R Z6516 u89 89),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z634,Z3883,Z7740,Z634⟩,⟨(R u96 Z1547 96),Z4969,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2242,Z5728,Z2242,Z2242⟩,⟨(R u116 Z3087 116),Z6810,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4246,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1755,Z5183,Z1755,Z1755⟩,⟨(R u112 Z2390 112),Z5872,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3264,Z6998,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3559,Z7413,(R Z244 u85 85)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4614,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1955,Z5395,Z1955,Z1955⟩,⟨(R u116 Z2673 116),Z6316,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z400,Z3771,(R Z7578 u89 89),Z400⟩,⟨(R u32 Z1425 32),Z4808,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2110 105),Z5558,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z2953,Z6596,Z2953,Z2953⟩⟩,⟨⟨(R Z670 u73 73),Z4030,Z7794,(R Z670 u73 73)⟩,⟨(R u32 Z1579 32),Z5058,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2280 112),Z5772,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3130 u53 53),Z6875,(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4314,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z5217,Z1796,Z1796⟩,⟨(R u112 Z2431 112),Z5998,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3335,Z7068,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z288,Z3620,Z7448,Z288⟩,⟨(R u96 Z1235 96),Z4686,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1975,Z5454,Z1975,Z1975⟩,⟨Z2754,Z6352,Z2754,Z2754⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3829,Z7604,(R u74 (R Z506 u73 73) 74)⟩,⟨Z1466,Z4860,Z1466,Z1466⟩,⟨(R u105 Z2167 105),Z5585,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R Z2997 u121 121),(R Z6720 u89 89),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z739,Z4114,Z739,Z739⟩,⟨(R u32 Z1629 32),Z5083,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2330,Z5809,Z2330,Z2330⟩,⟨Z3158,Z6936,Z3158,Z3158⟩⟩,⟨⟨(R u116 Z1022 116),Z4378,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1847 116),Z5256,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2472 112),(R Z6058 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3393,Z7092,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3464,Z7132,(R u65 Z67 65)⟩,⟨(R u21 Z1105 21),Z4462,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1900,Z5294,Z1900,Z1900⟩,⟨(R u113 Z2514 113),Z6118,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z330,Z3670,Z7491,Z330⟩,⟨Z1312,Z4758,Z1312,Z1312⟩,⟨(R Z2024 u119 119),Z5485,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u55 Z2795 55),Z6440,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u75 Z600 75),Z3871,(R Z7709 u89 89),(R u75 Z600 75)⟩,⟨Z1519,Z4917,Z1519,Z1519⟩,⟨(R u75 Z2224 75),Z5692,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3048 u121 121),Z6788,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4198,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z5147,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2362 48),Z5852,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u55 Z3222 55),Z6969,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩⟩,⟨⟨⟨Z187,Z3515,Z7171,Z187⟩,⟨Z1147,Z4538,Z1147,Z1147⟩,⟨Z1930,Z5361,Z1930,Z1930⟩,⟨(R u113 Z2615 113),Z6168,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z357,Z3741,Z7531,Z357⟩,⟨(R u75 Z1394 75),Z4780,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2050 48),Z5531,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z2885 116),(R Z6530 u89 89),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z648,Z3978,Z7747,Z648⟩,⟨(R u96 Z1557 96),Z5007,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2249 48),Z5743,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3105,(R Z6829 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z927,Z4262,Z927,Z927⟩,⟨(R Z1759 u97 97),Z5188,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2403 48),Z5934,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7006,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z263,Z3566,Z7420,Z263⟩,⟨(R u32 Z1203 32),Z4634,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1959,Z5414,Z1959,Z1959⟩,⟨(R u116 Z2677 116),Z6332,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z405,Z3813,(R Z7585 u89 89),Z405⟩,⟨(R u32 Z1432 32),Z4816,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z5563,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z2965,Z6624,Z2965,Z2965⟩⟩,⟨⟨(R Z692 u10 10),Z4050,Z7811,(R Z692 u10 10)⟩,⟨(R u96 Z1599 96),Z5064,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2287 112),Z5785,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3135,Z6887,Z3135,Z3135⟩⟩,⟨⟨(R Z985 u67 67),Z4330,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5222,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2435 112),Z6022,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3352,Z7073,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z294,Z3637,Z7453,Z294⟩,⟨(R u96 Z1242 96),Z4706,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u55 Z1980 55),Z5458,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6368,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3842,Z7625,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u21 Z1477 21),Z4871,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u105 (R u74 Z2171 74) 105),Z5616,(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,⟨Z3006,Z6730,Z3006,Z3006⟩⟩,⟨⟨Z748,Z4130,Z748,Z748⟩,⟨(R u32 Z1638 32),Z5093,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u105 Z2334 105),Z5813,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3179,Z6943,Z3179,Z3179⟩⟩,⟨⟨Z1029,Z4394,Z1029,Z1029⟩,⟨(R u116 Z1852 116),Z5263,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2476 112),Z6065,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3399,Z7097,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3489,Z7137,(R u65 Z71 65)⟩,⟨Z1133,Z4478,Z1133,Z1133⟩,⟨Z1911,Z5304,Z1911,Z1911⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6128 u89 89),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z340,Z3675,(R Z7512 u89 89),Z340⟩,⟨Z1329,Z4762,Z1329,Z1329⟩,⟨(R Z2028 u119 119),Z5501,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z6496 u89 89),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u9 Z619 9),Z3875,(R Z7725 u89 89),(R u9 Z619 9)⟩,⟨(R u32 Z1523 32),Z4932,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z5707,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3068,Z6793,Z3068,Z3068⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4214,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,Z5160,Z1723,Z1723⟩,⟨(R u112 Z2376 112),Z5862,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3234,(R Z6984 u89 89),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3522,Z7401,(R Z191 u67 67)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z4558,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z1937,Z5378,Z1937,Z1937⟩,⟨(R u116 Z2661 116),Z6299,(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨Z378,Z3760,Z7538,Z378⟩,⟨(R u75 Z1406 75),Z4789,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2065 112),Z5538,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u49 Z2902 49),Z6552,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z658,Z3994,Z7766,Z658⟩,⟨(R u96 Z1561 96),Z5020,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2259 48),Z5748,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3111,(R Z6836 u89 89),Z3111,Z3111⟩⟩,⟨⟨Z933,Z4278,Z933,Z933⟩,⟨(R Z1763 u97 97),Z5194,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2407 48),Z5958,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7013,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3595,(R Z7435 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1212 32),Z4650,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1967,Z5422,Z1967,Z1967⟩,⟨(R u113 Z2712 113),Z6342,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3820,Z7589,(R u74 Z498 74)⟩,⟨(R u96 Z1446 96),Z4828,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2153,Z5574,Z2153,Z2153⟩,⟨Z2984,Z6688,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z702 74),Z4070,Z7848,(R u74 Z702 74)⟩,⟨(R u96 Z1603 96),Z5069,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2315,Z5792,Z2315,Z2315⟩,⟨Z3147,Z6892,Z3147,Z3147⟩⟩,⟨⟨Z990,Z4346,Z990,Z990⟩,⟨Z1819,Z5230,Z1819,Z1819⟩,⟨(R u48 Z2457 48),Z6032,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3375,Z7080,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z298,Z3644,Z7460,Z298⟩,⟨Z1255,Z4722,Z1255,Z1255⟩,⟨(R u55 Z1991 55),Z5462,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2774,Z6392,Z2774,Z2774⟩⟩,⟨⟨(R u75 Z557 75),Z3855,(R Z7688 u89 89),(R u75 Z557 75)⟩,⟨(R u21 Z1484 21),Z4885,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u74 Z2180 74),Z5648,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3018,(R Z6737 u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u75 Z763 75),Z4150,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1644 96),Z5104,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u105 Z2339 105),Z5819,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3189,(R Z6948 u89 89),Z3189,Z3189⟩⟩,⟨⟨Z1036,Z4410,Z1036,Z1036⟩,⟨(R u116 Z1858 116),Z5269,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2480 112),Z6072,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3436,Z7104,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3454,(R Z7120 u89 89),(R u65 Z29 65)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4430,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1871,Z5283,Z1871,Z1871⟩,⟨(R u112 Z2485 112),Z6100,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z310,Z3654,Z7480,Z310⟩,⟨(R u9 Z1266 9),Z4744,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2004,Z5476,Z2004,Z2004⟩,⟨Z2780,(R Z6408 u89 89),Z2780,Z2780⟩⟩,⟨⟨Z565,Z3862,(R Z7696 u89 89),Z565⟩,⟨Z1508,Z4899,Z1508,Z1508⟩,⟨Z2206,Z5662,Z2206,Z2206⟩,⟨Z3031,Z6745,Z3031,Z3031⟩⟩,⟨⟨(R u75 Z768 75),Z4170,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1649 96),Z5113,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2349 48),Z5835,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3202,Z6958,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z161,Z3498,Z7147,Z161⟩,⟨Z1140,Z4510,Z1140,Z1140⟩,⟨(R Z1920 u97 97),Z5310,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2555 113),Z6140,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3713,(R Z7521 u89 89),(R Z348 u67 67)⟩,⟨(R u74 Z1352 74),Z4768,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2038 48),Z5508,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,(R Z6502 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z628,Z3880,Z7733,Z628⟩,⟨(R u32 Z1534 32),Z4955,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u75 Z2233 75),Z5723,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u116 Z3080 116),Z6805,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4234,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1749,Z5168,Z1749,Z1749⟩,⟨(R u112 Z2387 112),Z5869,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3260,Z6992,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3533,Z7409,(R u65 Z231 65)⟩,⟨(R Z1195 u85 85),Z4590,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1951,Z5389,Z1951,Z1951⟩,⟨(R u116 Z2670 116),Z6310,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z386,Z3765,Z7560,Z386⟩,⟨(R u32 Z1419 32),Z4803,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2074 112),Z5549,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2947,Z6572,Z2947,Z2947⟩⟩,⟨⟨(R Z666 u73 73),Z4014,Z7774,(R Z666 u73 73)⟩,⟨(R u32 Z1576 32),Z5053,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2274 112),Z5760,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3121,Z6860,Z3121,Z3121⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4302,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5208,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),(R Z5986 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3328,Z7030,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z282,Z3617,(R Z7443 u89 89),Z282⟩,⟨(R u32 Z1221 32),Z4670,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1972,Z5430,Z1972,Z1972⟩,⟨Z2748,Z6347,Z2748,Z2748⟩⟩,⟨⟨(R u74 Z503 74),Z3826,Z7600,(R u74 Z503 74)⟩,⟨(R u96 Z1457 96),Z4854,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2164 105),Z5581,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R Z2994 u121 121),Z6713,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z721,Z4090,Z721,Z721⟩,⟨(R u96 Z1608 96),Z5078,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u105 Z2327 105),Z5803,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3155,Z6932,Z3155,Z3155⟩⟩,⟨⟨Z1017,Z4366,Z1017,Z1017⟩,⟨(R Z1844 u52 52),Z5242,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2467 48),Z6050,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3388,Z7086,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3460,(R Z7127 u89 89),(R u65 Z64 65)⟩,⟨(R u21 Z1101 21),Z4450,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5290,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2507 113),Z6114,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3663,Z7487,(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1276 u17 17),Z4754,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2016,Z5480,Z2016,Z2016⟩,⟨Z2784,Z6418,Z2784,Z2784⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z3868,(R Z7703 u89 89),(R u75 (R u74 Z593 74) 75)⟩,⟨(R Z1516 u85 85),Z4904,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u105 Z2217 105),Z5686,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3044,(R Z6782 u89 89),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4186,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z5138,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2359 48),Z5848,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3208,Z6963,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z184,Z3506,Z7164,Z184⟩,⟨(R Z1144 u85 85),Z4526,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1925,Z5333,Z1925,Z1925⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6159,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z353,Z3733,Z7528,Z353⟩,⟨Z1362,Z4775,Z1362,Z1362⟩,⟨(R u48 Z2045 48),Z5526,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z2878 116),(R Z6524 u89 89),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R u9 Z637 9),Z3885,Z7743,(R u9 Z637 9)⟩,⟨(R u96 Z1548 96),Z4992,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2243 48),Z5730,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u116 Z3092 116),Z6815,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z920,Z4250,Z920,Z920⟩,⟨Z1756,Z5184,Z1756,Z1756⟩,⟨Z2399,Z5879,Z2399,Z2399⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7000,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z247,Z3560,Z7414,Z247⟩,⟨(R Z1199 u119 119),Z4618,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1956,Z5399,Z1956,Z1956⟩,⟨(R u116 Z2674 116),Z6318,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z401,Z3773,(R Z7579 u89 89),Z401⟩,⟨(R u32 Z1426 32),Z4811,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5560,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z2958,Z6600,Z2958,Z2958⟩⟩,⟨⟨Z671,Z4034,Z7795,Z671⟩,⟨(R u32 Z1580 32),Z5060,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2281 112),Z5777,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3131 u53 53),Z6882,(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨Z967,Z4318,Z967,Z967⟩,⟨Z1797,Z5218,Z1797,Z1797⟩,⟨(R u112 Z2432 112),Z6000,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3337,Z7069,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z289,Z3632,Z7450,Z289⟩,⟨(R u96 Z1236 96),Z4690,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1976,Z5455,Z1976,Z1976⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6358 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3830,Z7607,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u21 Z1471 21),Z4861,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u105 Z2168 105),Z5586,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z2999,Z6723,Z2999,Z2999⟩⟩,⟨⟨Z740,Z4118,Z740,Z740⟩,⟨(R u32 Z1632 32),Z5086,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2331,Z5810,Z2331,Z2331⟩,⟨Z3163,Z6937,Z3163,Z3163⟩⟩,⟨⟨(R u116 Z1024 116),Z4382,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1848,Z5257,Z1848,Z1848⟩,⟨(R u112 Z2473 112),(R Z6059 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3394,Z7093,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3465,Z7134,(R u65 Z68 65)⟩,⟨Z1113,Z4466,Z1113,Z1113⟩,⟨Z1901,Z5297,Z1901,Z1901⟩,⟨(R u113 Z2517 113),Z6120,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z334,Z3671,Z7492,Z334⟩,⟨Z1314,Z4759,Z1314,Z1314⟩,⟨Z2025,Z5486,Z2025,Z2025⟩,⟨(R u55 Z2796 55),Z6444,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u75 Z601 75),Z3872,(R Z7710 u89 89),(R u75 Z601 75)⟩,⟨(R u32 Z1520 32),Z4923,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u75 Z2225 75),Z5697,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3049 u121 121),Z6790,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4202,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),Z5151,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2363 48),Z5858,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u55 Z3225 55),Z6970,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3517,Z7172,(R Z188 u67 67)⟩,⟨Z1148,Z4542,Z1148,Z1148⟩,⟨Z1931,Z5362,Z1931,Z1931⟩,⟨(R u113 Z2616 113),Z6294,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z359,Z3756,Z7534,Z359⟩,⟨(R u75 Z1396 75),Z4782,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2058 112),Z5533,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2890 u119 119),(R Z6532 u89 89),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z652,Z3982,Z7760,Z652⟩,⟨(R u96 Z1558 96),Z5014,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2253 48),Z5744,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3106,(R Z6830 u89 89),Z3106,Z3106⟩⟩,⟨⟨Z930,Z4266,Z930,Z930⟩,⟨(R Z1760 u97 97),Z5189,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2404 48),Z5942,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7007,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z267,Z3589,Z7421,Z267⟩,⟨(R u32 Z1206 32),Z4638,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1960,Z5416,Z1960,Z1960⟩,⟨(R u116 Z2678 116),Z6338,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3816,(R Z7586 u89 89),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1440 96),Z4818,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z5564,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z2968 u50 50),Z6628,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R Z694 u10 10),Z4054,Z7815,(R Z694 u10 10)⟩,⟨(R u96 Z1600 96),Z5065,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2295,Z5787,Z2295,Z2295⟩,⟨Z3139,Z6888,Z3139,Z3139⟩⟩,⟨⟨(R Z986 u67 67),Z4334,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5224,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2436 112),Z6024,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3357,Z7074,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z295,Z3639,Z7456,Z295⟩,⟨(R u96 Z1244 96),Z4710,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1988,Z5459,Z1988,Z1988⟩,⟨Z2762,Z6370,Z2762,Z2762⟩⟩,⟨⟨(R u75 Z544 75),Z3847,Z7630,(R u75 Z544 75)⟩,⟨Z1479,Z4875,Z1479,Z1479⟩,⟨(R u105 (R u74 Z2172 74) 105),Z5621,(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,⟨Z3009,Z6733,Z3009,Z3009⟩⟩,⟨⟨(R Z749 u11 11),Z4134,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1640 32),Z5097,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2335,Z5814,Z2335,Z2335⟩,⟨Z3181,Z6944,Z3181,Z3181⟩⟩,⟨⟨(R u116 Z1030 116),Z4398,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1854 116),Z5264,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2477 112),Z6066,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3432,Z7098,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3491,Z7140,Z141⟩,⟨Z1134,Z4482,Z1134,Z1134⟩,⟨Z1912,Z5305,Z1912,Z1912⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6132,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z341,Z3677,(R Z7513 u89 89),Z341⟩,⟨(R Z1330 u10 10),Z4763,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2029 u119 119),Z5503,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z6497 u89 89),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z621,Z3876,(R Z7726 u89 89),Z621⟩,⟨(R u32 Z1530 32),Z4935,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2229 105),Z5712,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R Z3074 u52 52),(R Z6795 u89 89),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4218,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5161,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z5864,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3249,(R Z6987 u89 89),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3524,Z7402,(R Z192 u67 67)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z4566,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1943,Z5380,Z1943,Z1943⟩,⟨(R u116 Z2662 116),Z6300,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z379,Z3761,Z7541,Z379⟩,⟨(R Z1408 u89 89),Z4791,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2067 112),Z5540,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u49 Z2904 49),Z6560,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z659,Z3998,Z7767,Z659⟩,⟨Z1572,Z5028,Z1572,Z1572⟩,⟨(R u48 Z2260 48),Z5749,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3112,(R Z6837 u89 89),Z3112,Z3112⟩⟩,⟨⟨Z934,Z4282,Z934,Z934⟩,⟨Z1765,Z5198,Z1765,Z1765⟩,⟨(R u48 Z2408 48),Z5960,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3318,Z7014,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z275,Z3613,(R Z7436 u89 89),Z275⟩,⟨(R u32 Z1215 32),Z4654,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1968,Z5423,Z1968,Z1968⟩,⟨(R u113 Z2713 113),Z6343,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u74 Z499 74),Z3821,Z7592,(R u74 Z499 74)⟩,⟨(R u96 Z1450 96),Z4839,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2158 u10 10) u41 41),Z5576,(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z2985,Z6704,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z703 74),Z4074,Z7852,(R u74 Z703 74)⟩,⟨(R u96 Z1604 96),Z5070,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2317 u41 41),Z5794,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3151,Z6893,Z3151,Z3151⟩⟩,⟨⟨Z992,Z4350,Z992,Z992⟩,⟨Z1820,Z5231,Z1820,Z1820⟩,⟨(R u48 Z2458 48),Z6042,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3378,Z7081,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z299,Z3645,Z7463,Z299⟩,⟨(R u9 Z1257 9),Z4726,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u55 Z1993 55),Z5463,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2775,Z6396,Z2775,Z2775⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3858,(R Z7689 u89 89),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1485,Z4887,Z1485,Z1485⟩,⟨(R u74 Z2181 74),Z5649,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3021 u51 51),Z6738,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z764,Z4154,Z764,Z764⟩,⟨(R u96 Z1645 96),Z5105,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u105 Z2340 105),Z5830,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3190,Z6949,Z3190,Z3190⟩⟩,⟨⟨(R u21 Z1044 21),Z4414,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u116 Z1860 116),Z5272,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2481 112),Z6084,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3437,Z7105,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3455,(R Z7123 u89 89),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨Z1095,Z4434,Z1095,Z1095⟩,⟨Z1873,Z5284,Z1873,Z1873⟩,⟨(R u112 Z2487 112),Z6110,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z320,Z3656,Z7481,Z320⟩,⟨Z1267,Z4745,Z1267,Z1267⟩,⟨Z2007,Z5477,Z2007,Z2007⟩,⟨Z2781,Z6410,Z2781,Z2781⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3863,(R Z7697 u89 89),(R (R Z588 u10 10) u11 11)⟩,⟨(R (R Z1513 u85 85) u89 89),Z4900,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z2211 u11 11) u41 41),Z5671,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨Z3032,Z6747,Z3032,Z3032⟩⟩,⟨⟨Z770,Z4174,Z770,Z770⟩,⟨(R u96 Z1650 96),Z5114,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2350 48),Z5836,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3205,(R Z6960 u89 89),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3500,Z7149,(R (R Z164 u2 2) u3 3)⟩,⟨Z1141,Z4514,Z1141,Z1141⟩,⟨(R Z1922 u97 97),Z5311,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2556 113),Z6150,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3715,Z7522,(R Z349 u67 67)⟩,⟨(R u74 Z1353 74),Z4769,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2039 48),Z5520,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 Z2843 55),(R Z6504 u89 89),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨(R u9 Z630 9),Z3881,Z7736,(R u9 Z630 9)⟩,⟨(R u32 Z1535 32),Z4960,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2234 75),Z5724,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3081,(R Z6807 u89 89),Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4238,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1750,Z5174,Z1750,Z1750⟩,⟨(R u112 Z2388 112),Z5870,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3261 u119 119),Z6993,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3553,Z7410,(R u65 Z233 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4598,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1953,Z5390,Z1953,Z1953⟩,⟨(R u116 Z2671 116),Z6312,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z392,Z3767,Z7564,Z392⟩,⟨(R u32 Z1420 32),Z4804,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2076 112),Z5550,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2949,Z6584,Z2949,Z2949⟩⟩,⟨⟨(R Z667 u73 73),Z4018,Z7775,(R Z667 u73 73)⟩,⟨(R u32 Z1577 32),Z5055,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2275 112),Z5766,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3124,Z6861,Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4306,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5211,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),Z5992,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3331,Z7035,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z283,Z3618,Z7444,Z283⟩,⟨(R u96 Z1229 96),Z4678,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1973,Z5432,Z1973,Z1973⟩,⟨Z2749,Z6348,Z2749,Z2749⟩⟩,⟨⟨(R u74 Z504 74),Z3827,Z7602,(R u74 Z504 74)⟩,⟨(R u96 Z1458 96),Z4857,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2165 105),Z5582,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨(R Z2995 u121 121),Z6716,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z724,Z4094,Z724,Z724⟩,⟨Z1624,Z5080,Z1624,Z1624⟩,⟨(R u105 Z2328 105),Z5805,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨(R Z3156 u121 121),Z6933,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z1018,Z4370,Z1018,Z1018⟩,⟨Z1845,Z5248,Z1845,Z1845⟩,⟨(R u48 Z2469 48),Z6052,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3390,Z7087,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3462,Z7128,(R u65 Z65 65)⟩,⟨(R u21 Z1102 21),Z4454,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5291,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2510 113),Z6115,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z328,Z3665,Z7488,Z328⟩,⟨Z1307,Z4756,Z1307,Z1307⟩,⟨Z2018,Z5483,Z2018,Z2018⟩,⟨Z2785,Z6420,Z2785,Z2785⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3869,(R Z7704 u89 89),(R u75 (R u74 Z594 74) 75)⟩,⟨(R (R Z1517 u85 85) u89 89),Z4911,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u105 Z2218 105),Z5689,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R Z3046 u121 121),Z6784,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4190,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z5143,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2360 48),Z5849,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3210,Z6966,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z185,Z3510,Z7165,Z185⟩,⟨(R Z1145 u85 85),Z4530,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1927,Z5338,Z1927,Z1927⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6160,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z354,Z3735,Z7529,Z354⟩,⟨Z1371,Z4776,Z1371,Z1371⟩,⟨(R u48 Z2047 48),Z5528,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u116 Z2879 116),(R Z6526 u89 89),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z646,Z3886,Z7745,Z646⟩,⟨(R u96 Z1549 96),Z5001,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2247 48),Z5731,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3094,Z6816,Z3094,Z3094⟩⟩,⟨⟨Z922,Z4254,Z922,Z922⟩,⟨Z1757,Z5185,Z1757,Z1757⟩,⟨Z2401,Z5882,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7001,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z261,Z3561,Z7415,Z261⟩,⟨(R (R Z1200 u85 85) u119 119),Z4626,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1957,Z5401,Z1957,Z1957⟩,⟨(R u116 Z2675 116),Z6320,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z403,Z3774,(R Z7580 u89 89),Z403⟩,⟨(R u32 Z1430 32),Z4812,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z5561,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨Z2959,Z6612,Z2959,Z2959⟩⟩,⟨⟨Z679,Z4042,Z7796,Z679⟩,⟨(R u32 Z1581 32),Z5062,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2285 112),Z5783,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3133,Z6883,Z3133,Z3133⟩⟩,⟨⟨Z980,Z4322,Z980,Z980⟩,⟨Z1799,Z5220,Z1799,Z1799⟩,⟨(R u112 Z2433 112),Z6012,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3339,(R Z7071 u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z292,Z3633,Z7451,Z292⟩,⟨(R u96 Z1238 96),Z4694,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1977,Z5456,Z1977,Z1977⟩,⟨(R (R Z2756 u50 50) u53 53),Z6362,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3831,Z7609,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u21 Z1474 21),Z4863,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u105 (R u74 Z2169 74) 105),Z5597,(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,⟨Z3000,Z6726,Z3000,Z3000⟩⟩,⟨⟨(R Z746 u11 11),Z4122,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1634 32),Z5091,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u105 Z2332 105),Z5811,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3165,Z6938,Z3165,Z3165⟩⟩,⟨⟨(R u116 Z1025 116),Z4386,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1850 116),Z5258,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2474 112),Z6062,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3395,Z7094,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3467,Z7135,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1114,Z4470,Z1114,Z1114⟩,⟨Z1905,Z5298,Z1905,Z1905⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u121 121),(R Z6126 u89 89),(R (R u113 (R Z2521 u97 97) 113) u121 121),(R (R u113 (R Z2521 u97 97) 113) u121 121)⟩⟩,⟨⟨Z335,Z3672,Z7493,Z335⟩,⟨Z1316,Z4760,Z1316,Z1316⟩,⟨(R Z2026 u119 119),Z5487,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u55 Z2797 55),Z6448,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u74 Z606 74),Z3873,(R Z7711 u89 89),(R u74 Z606 74)⟩,⟨(R u32 Z1521 32),Z4927,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 Z2226 105),Z5704,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R Z3051 u121 121),Z6791,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4206,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z5152,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2364 48),Z5859,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u55 Z3226 55),(R Z6982 u89 89),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3519,Z7398,(R Z189 u67 67)⟩,⟨(R u55 Z1155 55),Z4546,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1932,Z5368,Z1932,Z1932⟩,⟨(R u113 Z2617 113),Z6297,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,Z3758,Z7536,Z360⟩,⟨(R u75 Z1403 75),Z4783,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2061 112),Z5534,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u49 Z2895 49),Z6536,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z653,Z3986,Z7761,Z653⟩,⟨(R u96 Z1559 96),Z5016,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2254 48),Z5745,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3108,(R Z6831 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z931,Z4270,Z931,Z931⟩,⟨(R Z1761 u97 97),Z5191,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2405 48),Z5954,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7008,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3591,Z7422,(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z4642,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1962,Z5417,Z1962,Z1962⟩,⟨(R u116 Z2679 116),Z6340,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u74 Z496 74),Z3817,(R Z7587 u89 89),(R u74 Z496 74)⟩,⟨(R u96 Z1444 96),Z4821,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2136,Z5565,Z2136,Z2136⟩,⟨(R Z2970 u50 50),Z6680,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z695,Z4058,Z7816,Z695⟩,⟨(R u96 Z1601 96),Z5066,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2303,Z5788,Z2303,Z2303⟩,⟨Z3141,(R Z6890 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R Z988 u67 67),Z4338,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5225,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2437 112),Z6026,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3359,Z7077,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z296,Z3641,Z7458,Z296⟩,⟨(R u96 Z1245 96),Z4714,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u55 Z1989 55),Z5460,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2764,Z6372,Z2764,Z2764⟩⟩,⟨⟨(R u75 Z545 75),Z3852,Z7631,(R u75 Z545 75)⟩,⟨(R u21 Z1480 21),Z4878,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u74 Z2177 74),Z5624,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3012,Z6734,Z3012,Z3012⟩⟩,⟨⟨(R u75 Z761 75),Z4138,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1642 32),Z5100,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2337,Z5815,Z2337,Z2337⟩,⟨Z3182,Z6945,Z3182,Z3182⟩⟩,⟨⟨(R u116 Z1031 116),Z4402,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1856 116),Z5266,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2478 112),Z6067,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3433,Z7099,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3493,Z7142,Z158⟩,⟨Z1137,Z4494,Z1137,Z1137⟩,⟨Z1913,Z5306,Z1913,Z1913⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6134,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z342,Z3708,(R Z7514 u89 89),Z342⟩,⟨(R Z1333 u10 10),Z4764,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2030,Z5504,Z2030,Z2030⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z6498 u89 89),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z622,Z3877,(R Z7730 u89 89),Z622⟩,⟨(R u32 Z1531 32),Z4942,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z5716,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3075,Z6798,Z3075,Z3075⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4222,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5163,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z5865,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3253,(R Z6989 u89 89),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3525,Z7403,(R u65 Z221 65)⟩,⟨(R u55 Z1167 55),Z4574,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1946,Z5381,Z1946,Z1946⟩,⟨(R u116 Z2663 116),(R Z6306 u89 89),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z380,Z3762,Z7543,Z380⟩,⟨Z1413,Z4795,Z1413,Z1413⟩,⟨(R u112 Z2070 112),Z5541,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u49 Z2908 49),Z6564,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z660,Z4002,Z7768,Z660⟩,⟨(R u32 Z1573 32),Z5030,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2261 48),Z5751,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,(R Z6838 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z936,Z4290,Z936,Z936⟩,⟨Z1770,Z5203,Z1770,Z1770⟩,⟨(R u48 Z2409 48),Z5970,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3320,Z7015,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z276,Z3614,(R Z7439 u89 89),Z276⟩,⟨(R u32 Z1216 32),Z4658,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1969,Z5426,Z1969,Z1969⟩,⟨(R u113 Z2724 113),Z6344,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u74 Z500 74),Z3823,Z7594,(R u74 Z500 74)⟩,⟨(R u96 Z1451 96),Z4848,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2159 u10 10) u41 41),Z5577,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z2988,Z6708,Z2988,Z2988⟩⟩,⟨⟨Z705,Z4078,Z705,Z705⟩,⟨(R u96 Z1605 96),Z5071,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2318 u41 41),Z5795,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨(R Z3152 u121 121),Z6896,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z1014 u52 52),Z4354,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1822,Z5232,Z1822,Z1822⟩,⟨(R u48 Z2461 48),Z6044,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3380,Z7082,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z300,Z3647,Z7465,Z300⟩,⟨(R u9 Z1260 9),Z4730,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u55 Z1994 55),Z5464,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2776,Z6398,Z2776,Z2776⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3859,(R Z7692 u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u21 Z1486 21),Z4888,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u74 Z2182 74),Z5651,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3023 u51 51),Z6739,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z765,Z4158,Z765,Z765⟩,⟨(R u96 Z1646 96),Z5107,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2341,Z5831,Z2341,Z2341⟩,⟨Z3191,Z6950,Z3191,Z3191⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4418,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u116 Z1863 116),Z5273,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2482 112),Z6092,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3439,Z7106,Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42964 ok42964)
