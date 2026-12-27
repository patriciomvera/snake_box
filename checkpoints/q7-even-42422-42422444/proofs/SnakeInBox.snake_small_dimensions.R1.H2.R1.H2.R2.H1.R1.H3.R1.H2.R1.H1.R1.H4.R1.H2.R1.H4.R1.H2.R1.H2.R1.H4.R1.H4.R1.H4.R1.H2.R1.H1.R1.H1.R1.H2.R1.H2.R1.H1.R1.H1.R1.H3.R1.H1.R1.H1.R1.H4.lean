import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s17306 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141300800765990) (lf 90117) (lf 90117)) (node (lf 499745) (lf 945863679390810150) (lf 499745) (lf 499745)) (lf 1810593) (lf 3375457)) (node (node (lf 7674638256168252850312) (lf 8781289765007005958152) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8560262142083443753096) (lf 2056435) (lf 1080949679992627228)) (node (node (lf 1315079681179164676) (lf 137447141064716) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 16174948553) (lf 9445872513900345131196) (lf 6420223629252828135454)) (node (node (lf 16241868982) (lf 9224416950041839468558) (lf 16241868982) (lf 16241868982)) (lf 14564384969) (lf 3440925) (lf 88519813152776))) (node (node (node (lf 40134926016521) (lf 945863684692525124) (lf 40134926016521) (lf 40134926016521)) (node (lf 2105505) (lf 7748524331441874059332) (lf 2105505) (lf 2105505)) (lf 1621357445551554600) (lf 3260777)) (node (node (lf 100615985504407) (lf 7453376393276635529224) (lf 100615985504407) (lf 100615985504407)) (lf 59928551710733) (lf 1135041812513849524) (lf 1144026463994478659)) (node (node (lf 1044936280432255112) (lf 1098989367538040844) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 102762974726248130400632900) (lf 2105473) (lf 9371864818334892130348)) (node (node (lf 12819292311) (lf 9076680872263355498518) (lf 12819292311) (lf 12819292311)) (lf 12765696389844703002698) (lf 3162411) (lf 10804838412))) (node (node (node (lf 1171595) (lf 1157554860163170378) (lf 1171595) (lf 1171595)) (node (lf 11953868503918561476612) (lf 8707773038774536716358) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 138554573168812) (lf 3277173)) (node (node (lf 12550643851) (lf 882783596853706764) (lf 12550643851) (lf 12550643851)) (lf 14027415751) (lf 2039929) (lf 8043465042451602014224)) (node (node (lf 15839232173) (lf 1062927584633061390) (lf 15839232173) (lf 15839232173)) (lf 16443482325) (lf 3318163) (lf 9372062982216054931510)) (node (node (lf 16711622825) (lf 1062957271447273508) (lf 16711622825) (lf 16711622825)) (lf 8389369933) (lf 3178821) (lf 88520215789582))) (node (node (node (lf 11745239183) (lf 74769340923912) (lf 11745239183) (lf 11745239183)) (node (lf 57730333745221) (lf 8707908148962381332554) (lf 57730333745221) (lf 57730333745221)) (lf 111225898279994892218925104) (lf 3473789)) (node (node (lf 10551960966121102950414) (lf 115454224138252) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 1071971074081079438) (lf 69827243499579) (lf 7526974227183351070744)) (node (node (lf 7583703085) (lf 9224254820455253835790) (lf 7583703085) (lf 7583703085)) (lf 122609976631495) (lf 3162383) (lf 9298239994716249522262)) (node (node (lf 16980091067) (lf 1098989367538040868) (lf 16980091067) (lf 16980091067)) (lf 1827031) (lf 3342667) (lf 10804838436)))) (node (node (node (node (lf 1597579) (lf 141303082745894) (lf 1597579) (lf 1597579)) (node (lf 1564849) (lf 945864778902454310) (lf 1564849) (lf 1564849)) (lf 2105553) (lf 3490145)) (node (node (lf 14295670937) (lf 675614713446580232) (lf 14295670937) (lf 14295670937)) (lf 1486229663507824650) (lf 68727597867061) (lf 1134999473396146216)) (node (node (lf 161631833489447) (lf 1044942872669356044) (lf 161631833489447) (lf 161631833489447)) (lf 12470404365078758056002) (lf 2089087) (lf 8043744273325080887326)) (node (node (lf 1387172460931514421) (lf 891795194289356822) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 16711885013) (lf 3490079) (lf 945844441561317384))) (node (node (node (lf 110512261243017) (lf 1107993271278157892) (lf 110512261243017) (lf 110512261243017)) (node (lf 581699) (lf 8781560013969997512772) (lf 581699) (lf 581699)) (lf 131957033337000) (lf 3244397)) (node (node (lf 117658348617879) (lf 7748542312855034740744) (lf 117658348617879) (lf 117658348617879)) (lf 130306155323595) (lf 66528440148023) (lf 1144030862041055299)) (node (node (lf 163831125213194) (lf 1071972167417741324) (lf 163831125213194) (lf 163831125213194)) (lf 119311307530437) (lf 2105597) (lf 9372080992216517935150)) (node (node (lf 8120639543) (lf 108856349081636) (lf 8120639543) (lf 8120639543)) (lf 16846135515) (lf 3326251) (lf 111061479538700))) (node (node (node (lf 42333143965709) (lf 1062964971585765458) (lf 42333143965709) (lf 42333143965709)) (node (lf 116561655931074) (lf 9224281872839343685702) (lf 116561655931074) (lf 116561655931074)) (lf 1957999) (lf 3228023)) (node (node (lf 102265185861770) (lf 1044913185854963724) (lf 102265185861770) (lf 102265185861770)) (lf 16040730767) (lf 113643749955258445950812216) (lf 6346391609265000529936)) (node (node (lf 3154436111) (lf 1125977980355772430) (lf 3154436111) (lf 3154436111)) (lf 65426915254355) (lf 3449251) (lf 9298239987019668127816)) (node (node (lf 1548475) (lf 1126007667169984548) (lf 1548475) (lf 1548475)) (lf 16980353243) (lf 3162439) (lf 909815644944941070))) (node (node (node (lf 26939175854093) (lf 945830694041518088) (lf 26939175854093) (lf 26939175854093)) (node (lf 119310502125765) (lf 9003056058540317540434) (lf 119310502125765) (lf 119310502125765)) (lf 9445818464107210014928) (lf 684626312694005776)) (node (node (lf 8191210140627843072142) (lf 134148203511820) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 5436448841) (lf 1144052860663513306) (lf 7527046284777389129752)) (node (node (lf 11879702697) (lf 8707754993589701623822) (lf 11879702697) (lf 11879702697)) (lf 135804116066455) (lf 3326223) (lf 9298239996915272777818)) (node (node (lf 16980091037) (lf 1062964968028782628) (lf 16980091037) (lf 16980091037)) (lf 778329) (lf 3227987) (lf 111061479538724)))) (node (node (node (node (lf 4630585349) (lf 135250735710246) (lf 4630585349) (lf 4630585349)) (node (lf 1548465) (lf 945866977925742630) (lf 1548465) (lf 1548465)) (lf 1990851) (lf 3195235)) (node (node (lf 14228553880) (lf 945830694041714696) (lf 14228553880) (lf 14228553880)) (lf 13758980235) (lf 1675407239156768820) (lf 1080962874132160564)) (node (node (lf 57727112241189) (lf 945864778902454284) (lf 57727112241189) (lf 57727112241189)) (lf 120410953392339) (lf 140204578889967) (lf 9371846801737359360040)) (node (node (lf 1548469) (lf 1107967979624366102) (lf 1548469) (lf 1548469)) (lf 1794139) (lf 3309861) (lf 1157554855733985288))) (node (node (node (lf 109962438312073) (lf 945864784204152902) (lf 109962438312073) (lf 109962438312073)) (node (lf 1630403) (lf 8707809066472044118084) (lf 1630403) (lf 1630403)) (lf 68727060930637) (lf 3342703)) (node (node (lf 48929945346057) (lf 8560235080896750436360) (lf 48929945346057) (lf 48929945346057)) (lf 130306155323589) (lf 140204444672215) (lf 1135039060579942512)) (node (node (lf 7315234853) (lf 8707538820807587446798) (lf 7315234853) (lf 7315234853)) (lf 134704470319301) (lf 3187075) (lf 9371846809433940754486)) (node (node (lf 8120639513) (lf 129749620146212) (lf 8120639513) (lf 8120639513)) (lf 16846119123) (lf 3506491) (lf 141303082745868))) (node (node (node (lf 81000833945388945089052676) (lf 1157559260223012968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1468220762355195970) (lf 8781695123058330501190) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 201219084509230) (lf 3424633)) (node (node (lf 119859250970762) (lf 1125977980355592204) (lf 119859250970762) (lf 119859250970762)) (lf 16040845515) (lf 136905641238745) (lf 7895981161854204739600)) (node (node (lf 131403519221903) (lf 945833992576614414) (lf 131403519221903) (lf 131403519221903)) (lf 47834326425623) (lf 3178761) (lf 8855419052257054507084)) (node (node (lf 16845889723) (lf 1071965570347876388) (lf 16845889723) (lf 16845889723)) (lf 14832738461) (lf 3408201) (lf 1071945231530573838))) (node (node (node (lf 44531361882121) (lf 639585916293333000) (lf 44531361882121) (lf 44531361882121)) (lf 128107668906183) (lf 16577896691) (lf 954842291477438480)) (node (node (lf 270353) (lf 108856349081612) (lf 270353) (lf 270353)) (lf 7583965201) (lf 1144052310303523002) (lf 9372080980121890029592)) (node (node (lf 16174686381) (lf 8707773007988211138574) (lf 16174686381) (lf 16174686381)) (lf 9076798002144061472918) (lf 3211543) (lf 9372063014101892137072)) (node (node (lf 4228243487) (lf 1126027458379579428) (lf 4228243487) (lf 4228243487)) (lf 1827037) (lf 3391829) (lf 141302814277668)))) (node (node (node (node (lf 1122313) (lf 909834887673495620) (lf 1122313) (lf 1122313)) (node (lf 1515681) (lf 1108000964973576230) (lf 1515681) (lf 1515681)) (lf 66528037642281) (lf 3342691)) (node (node (lf 30238650343447) (lf 945830694041731080) (lf 30238650343447) (lf 30238650343447)) (lf 59928820162635) (lf 136905641074869) (lf 954873077803057219)) (node (node (lf 89464347826477860678565896) (lf 1126008766681628684) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1089990970819895490) (lf 9445881521099734106334) (lf 7527055302971760164908)) (node (node (lf 65425170161703) (lf 7305793441184017317910) (lf 65425170161703) (lf 65425170161703)) (lf 67626072694859) (lf 3227943) (lf 88520752545804))) (node (node (node (lf 5033271307) (lf 945866983227408458) (lf 5033271307) (lf 5033271307)) (node (lf 46734412161093) (lf 9224317900536851087428) (lf 46734412161093) (lf 46734412161093)) (lf 1639378441600868396) (lf 3457393)) (node (node (lf 10268893321) (lf 9224416946743304585224) (lf 10268893321) (lf 10268893321)) (lf 1062963875027697860) (lf 1144050661371822262) (lf 5756068777307456864272)) (node (node (lf 12617908397) (lf 891790796242845710) (lf 12617908397) (lf 12617908397)) (lf 14564368581) (lf 3252619) (lf 9371909859828724056118)) (node (node (lf 16711622839) (lf 891820483057057828) (lf 16711622839) (lf 16711622839)) (lf 6241869909) (lf 3473729) (lf 141303753916428))) (node (node (node (lf 25840603766799) (lf 1157560360539963508) (lf 25840603766799) (lf 25840603766799)) (node (lf 1646665) (lf 8781596046065551425610) (lf 1646665) (lf 1646665)) (lf 62129856946281) (lf 3219847)) (node (node (lf 1548445) (lf 2550431756) (lf 1548445) (lf 1548445)) (lf 16040648847) (lf 9445854496202495295672) (lf 9372026932528314974224)) (node (node (lf 1071961176731410574) (lf 7453367389375915655182) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 103366625961301253300994070) (lf 3326217) (lf 9372081008709192351820)) (node (node (lf 8389107771) (lf 945866977925742628) (lf 8389107771) (lf 8389107771)) (lf 6376054815) (lf 3162443) (lf 909815645481811990))) (node (node (node (lf 114910844559497) (lf 7453124191697502322696) (lf 114910844559497) (lf 114910844559497)) (lf 128106595131529) (lf 16846348531) (lf 1134986279256612880)) (node (node (lf 1319057) (lf 129749620146188) (lf 1319057) (lf 1319057)) (lf 1712273) (lf 114852675792889672658288700) (lf 9371765730346996776988)) (node (node (lf 12483739828) (lf 8707809036785230168078) (lf 12483739828) (lf 12483739828)) (lf 8120901717) (lf 3424537) (lf 141303082745889)) (node (node (lf 17114325179) (lf 1108019656671526948) (lf 17114325179) (lf 17114325179)) (lf 1826977) (lf 3391835) (lf 107756703236129))))) (node (node (node (node (node (lf 548869) (lf 115459526115366) (lf 548869) (lf 548869)) (node (lf 466993) (lf 1044942872669356070) (lf 466993) (lf 466993)) (lf 1777873) (lf 3408225)) (node (node (lf 936845490254913672) (lf 9002650693891923230728) (lf 936845490254913672) (lf 936845490254913672)) (lf 1663051) (lf 1990867) (lf 1080971123422527516)) (node (node (lf 1315079681447600132) (lf 891820483057057804) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 14027399313) (lf 9445872513900345000124) (lf 8855193846986918133790)) (node (node (lf 1482805) (lf 9076861011850404134926) (lf 1482805) (lf 1482805)) (lf 16711885015) (lf 3490077) (lf 141296371286024))) (node (node (node (lf 40134926082057) (lf 945863682545041476) (lf 40134926082057) (lf 40134926082057)) (node (lf 9445588753034933305504) (lf 8781541999571487998020) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1621361843598065704) (lf 3309929)) (node (node (lf 118208171548823) (lf 7748524298456525225992) (lf 118208171548823) (lf 118208171548823)) (lf 59928551661581) (lf 2023543) (lf 1080980466318344259)) (node (node (lf 1044936280432255112) (lf 1107996566926999564) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 12544200349672429731908) (lf 1056893) (lf 9372026947921477763116)) (node (node (lf 16577454263) (lf 9224254824853300346902) (lf 16577454263) (lf 16577454263)) (lf 138003542139091) (lf 3195179) (lf 107762944606220))) (node (node (node (lf 13624270987) (lf 1157555959674814538) (lf 13624270987) (lf 13624270987)) (node (lf 117111747322053) (lf 8781560015069509140550) (lf 117111747322053) (lf 117111747322053)) (lf 131957301805228) (lf 3309941)) (node (node (lf 14698127499) (lf 891790796242665484) (lf 14698127499) (lf 14698127499)) (lf 16040730827) (lf 66528440393833) (lf 5829873768000938803216)) (node (node (lf 129754989985965) (lf 1071934784022020110) (lf 129754989985965) (lf 129754989985965)) (lf 16443416773) (lf 3326211) (lf 9372080996614564446262)) (node (node (lf 16711622809) (lf 1071964470836232228) (lf 16711622809) (lf 16711622809)) (lf 8389369885) (lf 3227973) (lf 88520215805966))) (node (node (node (lf 783713206245908618) (lf 882780298318807048) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 99135754527527676485877828) (lf 9003074068540780544074) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132507192107241) (lf 3506557)) (node (node (lf 10551960982613844549654) (lf 127550328438796) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 1071978771065159822) (lf 1702428837122097210) (lf 6198817661073102192664)) (node (node (lf 3288670225) (lf 7453376396575170412558) (lf 3288670225) (lf 3288670225)) (lf 135804116164807) (lf 3211535) (lf 9372026971011221946454)) (node (node (lf 12685058221) (lf 1107996566926999588) (lf 12685058221) (lf 12685058221)) (lf 17114587351) (lf 3457357) (lf 17247289380)))) (node (node (node (node (lf 1589386) (lf 130852689133606) (lf 1589386) (lf 1589386)) (node (lf 1564833) (lf 1044943972181000230) (lf 1564833) (lf 1564833)) (lf 1712289) (lf 3514795)) (node (node (lf 14295670941) (lf 74769341120520) (lf 14295670941) (lf 14295670941)) (lf 12175256454401242972170) (lf 66528305913909) (lf 900815587818102830)) (node (node (lf 161631833538599) (lf 1071964470836232204) (lf 161631833538599) (lf 161631833538599)) (lf 1522263958689046594) (lf 69827243729007) (lf 9372026940224896368670)) (node (node (lf 11363716799950966136868) (lf 909809593067274262) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 16711885001) (lf 3522847) (lf 1157540562082611208))) (node (node (node (lf 92369178460297) (lf 1157560357318737988) (lf 92369178460297) (lf 92369178460297)) (node (lf 614467) (lf 9076707919149887209540) (lf 614467) (lf 614467)) (lf 136355079848104) (lf 3211631)) (node (node (lf 117659959230615) (lf 8560199052099731406856) (lf 117659959230615) (lf 117659959230615)) (lf 121509793849541) (lf 1684415537923153974) (lf 1144034160575987779)) (node (node (lf 163831125229578) (lf 1062977062656868364) (lf 163831125229578) (lf 163831125229578)) (lf 14564368595) (lf 2105593) (lf 9371765743541136310324)) (node (node (lf 3825639465) (lf 111055640772644) (lf 3825639465) (lf 3825639465)) (lf 138003676356819) (lf 3391797) (lf 141300800765964))) (node (node (node (lf 42334217707533) (lf 1157554860700041298) (lf 42334217707533) (lf 42334217707533)) (node (lf 116561924366530) (lf 8707809067571555745862) (lf 116561924366530) (lf 116561924366530)) (lf 69826572574767) (lf 3252619)) (node (node (lf 119857371906186) (lf 1062927584632881164) (lf 119857371906186) (lf 119857371906186)) (lf 14966939847) (lf 113643749955258445145505848) (lf 7526983229984559317008)) (node (node (lf 7449468967) (lf 882783596853903374) (lf 7449468967) (lf 7449468967)) (lf 52232641470535) (lf 3482023) (lf 9372026963314640552008)) (node (node (lf 16845873339) (lf 909835981346619428) (lf 16845873339) (lf 16845873339)) (lf 14832804045) (lf 3211591) (lf 945844441963970574))) (node (node (node (lf 44531361898509) (lf 1044909887320064008) (lf 44531361898509) (lf 44531361898509)) (node (lf 128106595147973) (lf 9224416987425234813010) (lf 128106595147973) (lf 128106595147973)) (lf 9445818464107210014896) (lf 756683906732064784)) (node (node (lf 270367) (lf 135247849357324) (lf 270367) (lf 270367)) (lf 7583965261) (lf 1144052860663513274) (lf 9371765728147973521432)) (node (node (lf 11879702673) (lf 8781541969884674048014) (lf 11879702673) (lf 11879702673)) (lf 9076798002144061571270) (lf 3440913) (lf 9372026973210245202010)) (node (node (lf 4228341807) (lf 1071972167417741348) (lf 4228341807) (lf 4228341807)) (lf 761945) (lf 3277139) (lf 141300800765988)))) (node (node (node (node (lf 2483134469) (lf 891820489163980868) (lf 2483134469) (lf 2483134469)) (node (lf 1548449) (lf 1044950569250865190) (lf 1548449) (lf 1548449)) (lf 1982658) (lf 3228003)) (node (node (lf 14228553884) (lf 1071931485487136776) (lf 14228553884) (lf 14228553884)) (lf 14698504331) (lf 1675405039931916340) (lf 1135006070465912884)) (node (node (lf 57727112241161) (lf 1044943972181000204) (lf 57727112241161) (lf 57727112241161)) (lf 133605361361107) (lf 140204578889919) (lf 9298239969427482083368)) (node (node (lf 16443220149) (lf 1125982378402283542) (lf 16443220149) (lf 16443220149)) (lf 51133398278219) (lf 3326245) (lf 1157559253780561928))) (node (node (node (lf 1138699) (lf 1157554859894734918) (lf 1138699) (lf 1138699)) (node (lf 1663171) (lf 8781596042767016542276) (lf 1663171) (lf 1663171)) (lf 68727060930605) (lf 3375473)) (node (node (lf 10330573028833030774806) (lf 8707809033486695284744) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 130306960629957) (lf 140204444672183) (lf 1144046259834699888)) (node (node (lf 7315365933) (lf 8781325797102559870990) (lf 7315365933) (lf 7315365933)) (lf 14295916741) (lf 3195139) (lf 9371864823832450269238)) (node (node (lf 12416639157) (lf 134148203528228) (lf 12416639157) (lf 12416639157)) (lf 16846119115) (lf 3350935) (lf 130852689133580))) (node (node (node (lf 81000834017446539126980612) (lf 1157562558757945448) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 179226167271490) (lf 9224444002425929318470) (lf 179226167271490) (lf 179226167271490)) (lf 17114734831) (lf 3449251)) (node (node (lf 1286173) (lf 82465922400268) (lf 1286173) (lf 1286173)) (lf 16040681615) (lf 9445854497302812360920) (lf 8043555114444149587984)) (node (node (lf 131404458745999) (lf 1044913185855160334) (lf 131404458745999) (lf 131404458745999)) (lf 65426781003799) (lf 3211529) (lf 9150666036628746534988)) (node (node (lf 16845889723) (lf 1098987168514752548) (lf 16845889723) (lf 16845889723)) (lf 16980353181) (lf 3424585) (lf 1157559254183215118))) (node (node (node (lf 82209907429036952849072136) (lf 639585916427550728) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 128106595147913) (lf 16846332147) (lf 963849490866397200)) (node (node (lf 1319071) (lf 111055640772620) (lf 1319071) (lf 1319071)) (lf 1712333) (lf 2072701) (lf 6198817663272125448220)) (node (node (lf 11879653521) (lf 8781559984283183562766) (lf 11879653521) (lf 11879653521)) (lf 1777753) (lf 3277079) (lf 9372081028500401651824)) (node (node (lf 12819325111) (lf 1099008059235991588) (lf 12819325111) (lf 12819325111)) (lf 1827033) (lf 3424597) (lf 141303082745892)))) (node (node (node (node (lf 22541129293829) (lf 909834885526011972) (lf 22541129293829) (lf 22541129293829)) (node (lf 2105529) (lf 1071984262045827110) (lf 2105529) (lf 2105529)) (lf 62129453998121) (lf 3178857)) (node (node (lf 47830836387863) (lf 1044909887320277000) (lf 47830836387863) (lf 47830836387863)) (lf 59928551710789) (lf 1135043461982863572) (lf 1135017065582231619)) (node (node (lf 128104984289417) (lf 945866977925742604) (lf 128104984289417) (lf 128104984289417)) (lf 1089990970954113218) (lf 9445881521099733975230) (lf 9371765739143089799212)) (node (node (lf 65424633159703) (lf 7453367393773962166294) (lf 65424633159703) (lf 65424633159703)) (lf 12765570287955625001034) (lf 3309863) (lf 141297310679052))) (node (node (node (lf 122891) (lf 945866981079924810) (lf 122891) (lf 122891)) (node (lf 46734143692805) (lf 8781695121958818873412) (lf 46734143692805) (lf 46734143692805)) (lf 1639371844329504812) (lf 3482023)) (node (node (lf 12416393353) (lf 9224443968341068857352) (lf 12416393353) (lf 12416393353)) (lf 1062970472298815690) (lf 1117028513516011702) (lf 6198790635077291409424)) (node (node (lf 129754989985965) (lf 909805195020763150) (lf 129754989985965) (lf 129754989985965)) (lf 16443449557) (lf 3260675) (lf 9371927874227233570870)) (node (node (lf 12416622761) (lf 909834881834975268) (lf 12416622761) (lf 12416622761)) (lf 6241820749) (lf 3506497) (lf 137449758998540))) (node (node (node (lf 1215988393138315274) (lf 1157562559563251828) (lf 1215988393138315274) (lf 1215988393138315274)) (node (lf 57729259987013) (lf 9002956974950468698186) (lf 57729259987013) (lf 57729259987013)) (lf 111225898279995991999184944) (lf 3277179)) (node (node (lf 1810589) (lf 107756703219724) (lf 1810589) (lf 1810589)) (lf 16040845455) (lf 2056315) (lf 9372080975723843518480)) (node (node (lf 1450033) (lf 7748515294555805351950) (lf 1450033) (lf 1450033)) (lf 119311441748167) (lf 3195149) (lf 9372026969911710318676)) (node (node (lf 8389107765) (lf 1044946171204288548) (lf 8389107765) (lf 8389107765)) (lf 14967070935) (lf 3195211) (lf 1157552657650221078))) (node (node (node (lf 792721505079378056) (lf 7748272096877392019464) (lf 792721505079378056) (lf 792721505079378056)) (lf 8560262142083443769540) (lf 16577880275) (lf 1135014318145765392)) (node (node (lf 24741763391493) (lf 130849265991692) (lf 24741763391493) (lf 24741763391493)) (lf 14027432137) (lf 114852675792886373586534460) (lf 9372026939125384740892)) (node (node (lf 133053390700724) (lf 8781596013080202592270) (lf 133053390700724) (lf 133053390700724)) (lf 8120901705) (lf 3473689) (lf 141296371073032)) (node (node (lf 17114325175) (lf 1126035154961088548) (lf 17114325175) (lf 17114325175)) (lf 1810649) (lf 3440987) (lf 141300398063654))))) (node (node (node (node (node (lf 548875) (lf 127554154201126) (lf 548875) (lf 548875)) (node (lf 96718788214909369626001440) (lf 1062957271447273510) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2105561) (lf 3440993)) (node (node (lf 12147990681) (lf 9224011622776840503304) (lf 12147990681) (lf 12147990681)) (lf 50032947060747) (lf 2007157) (lf 756691603313459230)) (node (node (lf 30239724216359) (lf 909834881834975244) (lf 30239724216359) (lf 30239724216359)) (lf 1728595) (lf 9445872513899808129212) (lf 9371702681051725103134)) (node (node (lf 64325255864357) (lf 9224434964440348983310) (lf 64325255864357) (lf 64325255864357)) (lf 14564384921) (lf 3359007) (lf 1157532865501102088))) (node (node (node (lf 9740205152083120300036) (lf 1157554859760517188) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1597507) (lf 7748542345840383574084) (lf 1597507) (lf 1597507)) (lf 136355549880520) (lf 3342697)) (node (node (lf 118209782161559) (lf 8707754990291166740488) (lf 118209782161559) (lf 118209782161559)) (lf 100344827939109294114947140) (lf 69827109511255) (lf 1117009263874179139)) (node (node (lf 3154485259) (lf 1044950569250865164) (lf 3154485259) (lf 3154485259)) (lf 12544308438262711230546) (lf 1056881) (lf 9372080991117006307372)) (node (node (lf 16577388695) (lf 8781559988681230073878) (lf 16577388695) (lf 16577388695)) (lf 14832853203) (lf 3244331) (lf 141300398063628))) (node (node (node (lf 1663115) (lf 1157559258209747018) (lf 1663115) (lf 1663115)) (node (lf 954875284611965122) (lf 9002920943954426413126) (lf 954875284611965122) (lf 954875284611965122)) (lf 138554371571884) (lf 3162487)) (node (node (lf 12550660235) (lf 909805195020582924) (lf 12550660235) (lf 12550660235)) (lf 16040730823) (lf 66528440295513) (lf 7895909104260166680592)) (node (node (lf 1433647) (lf 1098956382188896270) (lf 1433647) (lf 1433647)) (lf 9003002018649834406084) (lf 3350935) (lf 9298239979323086733370)) (node (node (lf 1531963) (lf 1098986069003108388) (lf 1531963) (lf 1531963)) (lf 14832853205) (lf 3293509) (lf 882794047180668942))) (node (node (node (lf 1187857) (lf 891787497707765768) (lf 1187857) (lf 1187857)) (node (lf 99135754527527676485877768) (lf 9076861044835752968266) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132507192107185) (lf 3359103)) (node (node (lf 86441664369572614550765582) (lf 129749620129804) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1071978770662473870) (lf 139105067032763) (lf 6346436649659320827928)) (node (node (lf 7583703081) (lf 7748524301755060109326) (lf 7583703081) (lf 7583703081)) (lf 118211661586583) (lf 3244303) (lf 9372081014206750490710)) (node (node (lf 16980091061) (lf 1126010965704917028) (lf 16980091061) (lf 16980091061)) (lf 14967038111) (lf 3162451) (lf 107762944606244)))) (node (node (node (node (lf 872488965) (lf 134148203528225) (lf 872488965) (lf 872488965)) (node (lf 2105535) (lf 1062958370958917670) (lf 2105535) (lf 2105535)) (lf 9445732885817342951584) (lf 3539297)) (node (node (lf 12080873624) (lf 882780298319003656) (lf 12080873624) (lf 12080873624)) (lf 1486237360089219082) (lf 68727329169461) (lf 981880382318731310)) (node (node (lf 1384489) (lf 1126007667169984524) (lf 1384489) (lf 1384489)) (lf 1522266157712302146) (lf 69827243728991) (lf 9372080983420424912926)) (node (node (lf 1515701) (lf 1044917583901655062) (lf 1515701) (lf 1515701)) (lf 14564270233) (lf 3178789) (lf 1044923633363648520))) (node (node (node (lf 109961364504713) (lf 1157562556342026308) (lf 109961364504713) (lf 109961364504713)) (node (lf 680003) (lf 9224281871739832057924) (lf 680003) (lf 680003)) (lf 1117024664621220008) (lf 3244399)) (node (node (lf 117659959279767) (lf 8707773004689676255240) (lf 117659959279767) (lf 117659959279767)) (lf 130305886871749) (lf 1684412239320891446) (lf 1117024657037197379)) (node (node (lf 1417261) (lf 1071984262045827084) (lf 1417261) (lf 1417261)) (lf 121510330785989) (lf 2105585) (lf 9372026952319524274228)) (node (node (lf 8120639541) (lf 115454224154660) (lf 8120639541) (lf 8120639541)) (lf 14967070931) (lf 3424565) (lf 115459526115340))) (node (node (node (lf 42334217674757) (lf 1157560358258262098) (lf 42334217674757) (lf 42334217674757)) (node (lf 1630279) (lf 8781596043866528170054) (lf 1630279) (lf 1630279)) (lf 201219084517487) (lf 3277175)) (node (node (lf 119859250970780) (lf 1071934784021839884) (lf 119859250970780) (lf 119859250970780)) (lf 16040681671) (lf 113643749955257345633878072) (lf 6715389541134645952528)) (node (node (lf 7449468943) (lf 891790796242862094) (lf 7449468943) (lf 7449468943)) (lf 65427317907539) (lf 3514795) (lf 9372081006510169096264)) (node (node (lf 16845873339) (lf 945864778902454308) (lf 16845873339) (lf 16845873339)) (lf 16980353237) (lf 3293511) (lf 1157552657113350158))) (node (node (node (lf 26939175854089) (lf 1062924286097981448) (lf 26939175854089) (lf 26939175854089)) (node (lf 110514274869385) (lf 9224435013918372233320) (lf 110514274869385) (lf 110514274869385)) (lf 9445818464106941382832) (lf 900799095143686160)) (node (node (lf 270365) (lf 137447141048332) (lf 270365) (lf 270365)) (lf 7583965257) (lf 1144052860663316666) (lf 8043744270026546003992)) (node (node (lf 11879686313) (lf 7748542316153569624078) (lf 11879686313) (lf 11879686313)) (lf 8191327264458147414166) (lf 3490065) (lf 9372081016405773746266)) (node (node (lf 4228341791) (lf 1108000964973576228) (lf 4228341791) (lf 4228341791)) (lf 729169) (lf 3293523) (lf 115459526115364)))) (node (node (node (node (lf 4630618117) (lf 1157533969039278148) (lf 4630618117) (lf 4630618117)) (node (lf 2105533) (lf 1062964968028782630) (lf 2105533) (lf 2105533)) (lf 1908841) (lf 3260771)) (node (node (lf 116560313417880) (lf 1125974681820889096) (lf 116560313417880) (lf 116560313417880)) (lf 981896882577490058) (lf 1675407238955171892) (lf 1144014369366499382)) (node (node (lf 57728185999397) (lf 1062958370958917644) (lf 57728185999397) (lf 57728185999397)) (lf 981902380739748034) (lf 140204578824383) (lf 9372026945722454507560)) (node (node (lf 2007221) (lf 882787994900414486) (lf 2007221) (lf 2007221)) (lf 52232909905995) (lf 3162407) (lf 1157560353292206088))) (node (node (node (lf 1006739467) (lf 1157562556476244038) (lf 1006739467) (lf 1006739467)) (node (lf 1728707) (lf 9002956971651933814852) (lf 1728707) (lf 1728707)) (lf 62129722466349) (lf 3408241)) (node (node (lf 84628054252200188107210760) (lf 8781596009781667708936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8707854109071898132676) (lf 140204310192311) (lf 1135043453861691459)) (node (node (lf 7315234829) (lf 78067876003854) (lf 7315234829) (lf 7315234829)) (lf 16443416787) (lf 3219847) (lf 9371900852629469298742)) (node (node (lf 12416639145) (lf 135247849373732) (lf 12416639145) (lf 12416639145)) (lf 9224371956933029675210) (lf 3375425) (lf 141303619682316))) (node (node (node (lf 81000834017453136196747268) (lf 1157559260491448428) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 14430052551) (lf 8560235117180634153034) (lf 14430052551) (lf 14430052551)) (lf 139654084812974) (lf 3506553)) (node (node (lf 1279072875734892573) (lf 882787994900283404) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 16040845511) (lf 9445854497302812229816) (lf 9371765723749927010320)) (node (node (lf 104465417232526) (lf 1107963581577871374) (lf 104465417232526) (lf 104465417232526)) (lf 65427317907479) (lf 3227913) (lf 9372026965513663807564)) (node (node (lf 2056379) (lf 1107994367903711268) (lf 2056379) (lf 2056379)) (lf 6376087639) (lf 3457353) (lf 1125988427059118094))) (node (node (node (lf 82209907429036952849055752) (lf 7231763262812585050120) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 128107132035269) (lf 16443662547) (lf 981863889644314640)) (node (node (lf 1319069) (lf 115454224154636) (lf 1319069) (lf 1319069)) (lf 1712329) (lf 68727732084845) (lf 6346391615862070296604)) (node (node (lf 12550856885) (lf 9002920913168100835342) (lf 12550856885) (lf 12550856885)) (lf 5973401685) (lf 3375385) (lf 9372081032898448162936)) (node (node (lf 12819325103) (lf 1108015258624950308) (lf 12819325103) (lf 12819325103)) (lf 1827025) (lf 3359063) (lf 130852689133604)))) (node (node (node (node (lf 22541666230281) (lf 1157536168062566468) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450145) (lf 1099009158747635750) (lf 1450145) (lf 1450145)) (lf 66527500509225) (lf 3211625)) (node (node (lf 47832447000599) (lf 7453367386077380771848) (lf 47832447000599) (lf 47832447000599)) (lf 42336231399437) (lf 1135043461982863540) (lf 1144024264971190339)) (node (node (lf 101166882300040) (lf 1044946171204288524) (lf 101166882300040) (lf 101166882300040)) (lf 1744981) (lf 9445881521099197104318) (lf 8855355984270085161004)) (node (node (lf 12416639127) (lf 7748515298953851863062) (lf 12416639127) (lf 12416639127)) (lf 12765696389844770185298) (lf 3326247) (lf 10804822028))) (node (node (node (lf 5033287691) (lf 1157540566511796298) (lf 5033287691) (lf 5033287691)) (node (lf 11953832472922519257092) (lf 7748542346939895201862) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1639378441399271468) (lf 3506545)) (node (node (lf 7969822190145161576584) (lf 78067741605900) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1062970472097464516) (lf 1144050661371592886) (lf 6346364587667236257808)) (node (node (lf 15839133869) (lf 945833992576598030) (lf 15839133869) (lf 15839133869)) (lf 134705007206597) (lf 3285391) (lf 9298239977124063477814)) (node (node (lf 12416622745) (lf 945863679390810148) (lf 12416622745) (lf 12416622745)) (lf 8389369941) (lf 3522881) (lf 141304022384652))) (node (node (node (lf 1215997189231337482) (lf 639585914816921608) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 40136939708425) (lf 9076743951245441122378) (lf 40136939708425) (lf 40136939708425)) (lf 111225898279995991998988336) (lf 3391869)) (node (node (lf 34636696838159) (lf 108856349065228) (lf 34636696838159) (lf 34636696838159)) (lf 1071978771065159878) (lf 69827377979483) (lf 6198808653873847435288)) (node (node (lf 3288719401) (lf 8560172033800502018062) (lf 3288719401) (lf 3288719401)) (lf 135804250415303) (lf 3244301) (lf 9372081013107238862932)) (node (node (lf 4094009373) (lf 1062960569982205988) (lf 4094009373) (lf 4094009373)) (lf 1827035) (lf 3244363) (lf 1157559254720086038))) (node (node (node (lf 936836693155233928) (lf 8559928836122088685576) (lf 936836693155233928) (lf 936836693155233928)) (lf 7969930299079227113608) (lf 2023667) (lf 1143993478645571600)) (node (node (lf 1315079681447624741) (lf 134148203528204) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 16174948557) (lf 139105067245805) (lf 9372080982320913285148)) (node (node (lf 16241836212) (lf 8781695092272004923406) (lf 16241836212) (lf 16241836212)) (lf 8120901657) (lf 3490073) (lf 639585916092006408)) (node (node (lf 516153) (lf 891820483057057830) (lf 516153) (lf 516153)) (lf 1810641) (lf 3539291) (lf 108862456250406))))) (node (node (node (node (node (lf 141841429250052) (lf 141302814277670) (lf 141841429250052) (lf 141841429250052)) (node (lf 1564857) (lf 1071964470836232230) (lf 1564857) (lf 1564857)) (lf 1777825) (lf 3473761)) (node (node (lf 14295474329) (lf 675614713312362504) (lf 14295474329) (lf 14295474329)) (lf 12175256454401242972170) (lf 68727597867093) (lf 1080956277062393896)) (node (node (lf 161631296618535) (lf 945863679390810124) (lf 161631296618535) (lf 161631296618535)) (lf 50033618231379) (lf 9445872510601273245884) (lf 7527046288075924013086)) (node (node (lf 64325524299813) (lf 882787994900398102) (lf 64325524299813) (lf 64325524299813)) (lf 14564368585) (lf 3408159) (lf 1157536164036034568))) (node (node (node (lf 110512261177481) (lf 1071964474259128388) (lf 110512261177481) (lf 110512261177481)) (node (lf 565315) (lf 8707773037675025088580) (lf 565315) (lf 565315)) (lf 136355549880488) (lf 3178861)) (node (node (lf 100066162573463) (lf 8781541966586139164680) (lf 100066162573463) (lf 100066162573463)) (lf 114912724082885) (lf 69827109511223) (lf 1135023662652096579)) (node (node (lf 163830319906826) (lf 1062964968028782604) (lf 163830319906826) (lf 163830319906826)) (lf 12544308438262711230532) (lf 2105599) (lf 9371765740242601426990)) (node (node (lf 1107989974287310998) (lf 107756703236132) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14832853195) (lf 3309867) (lf 108862456250380))) (node (node (node (lf 24740957921293) (lf 1157560357721391178) (lf 24740957921293) (lf 24740957921293)) (node (lf 112163609419970) (lf 9076707920249398837318) (lf 112163609419970) (lf 112163609419970)) (lf 1135039063399170220) (lf 3211639)) (node (node (lf 14698373259) (lf 945833992576417804) (lf 14698373259) (lf 14698373259)) (lf 14027382927) (lf 66528306077753) (lf 6198817656675055681552)) (node (node (lf 4228243495) (lf 1107963581577854990) (lf 4228243495) (lf 4228243495)) (lf 1761367) (lf 3416479) (lf 9372026955618059157562)) (node (node (lf 1414197357364871227) (lf 1107993268392067108) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 14832853197) (lf 3342661) (lf 891801246435426318))) (node (node (node (lf 9346855575561) (lf 909801896485683208) (lf 9346855575561) (lf 9346855575561)) (node (lf 114912455614661) (lf 8707908153360427843666) (lf 114912455614661) (lf 114912455614661)) (lf 132507057856721) (lf 3383707)) (node (node (lf 10671546511) (lf 130849265975308) (lf 10671546511) (lf 10671546511)) (lf 1712209) (lf 140204578660539) (lf 6420223625954293252120)) (node (node (lf 7583703057) (lf 8560181040999756775438) (lf 7583703057) (lf 7583703057)) (lf 135804653068487) (lf 3293455) (lf 9150666044325327929434)) (node (node (lf 16980091053) (lf 1044950569250865188) (lf 16980091053) (lf 16980091053)) (lf 2089183) (lf 3195219) (lf 141300532297764)))) (node (node (node (node (lf 2483101701) (lf 141303619682342) (lf 2483101701) (lf 2483101701)) (node (lf 1548473) (lf 1071965570347876390) (lf 1548473) (lf 1548473)) (lf 2900034) (lf 3162467)) (node (node (lf 14228357272) (lf 909801896485879816) (lf 14228357272) (lf 14228357272)) (lf 14698520779) (lf 1675407239156768852) (lf 1080959575597277230)) (node (node (lf 22542605918217) (lf 909835981346619404) (lf 22542605918217) (lf 22542605918217)) (lf 1522266157846519874) (lf 115457138711704186097745982) (lf 9371765736944066543656)) (node (node (lf 16443187381) (lf 1071939182068531222) (lf 16443187381) (lf 16443187381)) (lf 16711884953) (lf 3227941) (lf 1157552656710696968))) (node (node (node (lf 109962438246537) (lf 1157536168196784198) (lf 109962438246537) (lf 109962438246537)) (node (lf 1614019) (lf 8560235113882099269700) (lf 1614019) (lf 1614019)) (lf 1941613) (lf 3285391)) (node (node (lf 1253401) (lf 8781559980984648679432) (lf 1253401) (lf 1253401)) (lf 130306960629963) (lf 1684415537855774774) (lf 1135039055815114819)) (node (node (lf 3020201997) (lf 7453160223793056235534) (lf 3020201997) (lf 3020201997)) (lf 14832804051) (lf 3162371) (lf 9372080995515052818484)) (node (node (lf 8120639529) (lf 127550328455204) (lf 8120639529) (lf 8120639529)) (lf 14698569931) (lf 3359035) (lf 141301337702412))) (node (node (node (lf 42334217805837) (lf 1157554862176436328) (lf 42334217805837) (lf 42334217805837)) (node (lf 179225227747394) (lf 8707908146763358076998) (lf 179225227747394) (lf 179225227747394)) (lf 201218144985134) (lf 3408249)) (node (node (lf 119859250954378) (lf 1107963581577674764) (lf 119859250954378) (lf 119859250954378)) (lf 13624729743) (lf 136905775554793) (lf 7527046280379342618640)) (node (node (lf 61026049777679) (lf 909805195020779534) (lf 61026049777679) (lf 61026049777679)) (lf 65426781003847) (lf 3547567) (lf 8855401037858544992332)) (node (node (lf 1564859) (lf 1062958370958917668) (lf 1564859) (lf 1564859)) (lf 16980353229) (lf 3342663) (lf 1157554856136638478))) (node (node (node (lf 44531361898505) (lf 1125974681820692488) (lf 44531361898505) (lf 44531361898505)) (lf 114912455614601) (lf 9445818463007429755056) (lf 918813493921603600)) (node (node (lf 270361) (lf 107756703236108) (lf 270361) (lf 270361)) (lf 5436416017) (lf 1135045111048782010) (lf 9372026936926361485336)) (node (node (lf 11879686289) (lf 8560199055398266290190) (lf 11879686289) (lf 11879686289)) (lf 9076798002144061571222) (lf 3162391) (lf 9298276037806919712880)) (node (node (lf 4228309023) (lf 1126015363751493668) (lf 4228309023) (lf 4228309023)) (lf 106390194915959185433296928) (lf 3342675) (lf 127554154201124)))) (node (node (node (node (lf 4630814725) (lf 909834881834975265) (lf 4630814725) (lf 4630814725)) (node (lf 1515697) (lf 1071972167417741350) (lf 1515697) (lf 1515697)) (lf 66528037642313) (lf 3309923)) (node (node (lf 1237015) (lf 882780298319020040) (lf 1237015) (lf 1237015)) (lf 1679437) (lf 134706483601589) (lf 1144021519950659638)) (node (node (lf 57727112224777) (lf 1071965570347876364) (lf 57727112224777) (lf 57727112224777)) (lf 1089988771796639938) (lf 140204578693311) (lf 9372080988917983051816)) (node (node (lf 1499191) (lf 1044917583901671446) (lf 1499191) (lf 1499191)) (lf 67626341195851) (lf 3211559) (lf 88520215609356))) (node (node (node (lf 106507) (lf 945866977925742625) (lf 106507) (lf 106507)) (node (lf 1613893) (lf 9076743947946906239044) (lf 1613893) (lf 1613893)) (lf 68726792233005) (lf 3441009)) (node (node (lf 10330573028833030774792) (lf 8707908112678497615880) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 990906280989769924) (lf 1144050661371822294) (lf 1144052856904466556)) (node (node (lf 59926403915789) (lf 882783596853886990) (lf 59926403915789) (lf 59926403915789)) (lf 134704738771141) (lf 3227907) (lf 8043744286519220420662)) (node (node (lf 12416639129) (lf 137447141064740) (lf 12416639129) (lf 12416639129)) (lf 1810525) (lf 3408193) (lf 135250735710220))) (node (node (node (lf 1171471) (lf 1157560360003092588) (lf 1171471) (lf 1171471)) (node (lf 117661167575234) (lf 8707809069770579001418) (lf 117661167575234) (lf 117661167575234)) (lf 1974385) (lf 3187075)) (node (node (lf 10478164998020239958028) (lf 909809593067159564) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 14966907023) (lf 9445854497302006923448) (lf 7896125277042280857616)) (node (node (lf 130854635831471) (lf 7305793436785970806798) (lf 130854635831471) (lf 130854635831471)) (lf 65426780905495) (lf 3293449) (lf 9298276018015710412876)) (node (node (lf 4094124085) (lf 1126008766681628708) (lf 4094124085) (lf 4094124085)) (lf 6376087583) (lf 3490121) (lf 88520752660502))) (node (node (node (lf 97316511015049) (lf 7305550239107557474312) (lf 97316511015049) (lf 97316511015049)) (lf 128107668906181) (lf 2007283) (lf 1080943082922860560)) (node (node (lf 1319065) (lf 127550328455180) (lf 1319065) (lf 1319065)) (lf 1974481) (lf 114852675792889672658419804) (lf 7526983236581629083676)) (node (node (lf 16308986037) (lf 8560235084195285319694) (lf 16308986037) (lf 16308986037)) (lf 8120901719) (lf 3408153) (lf 141302814277665)) (node (node (lf 12819325087) (lf 1126029657402867748) (lf 12819325087) (lf 12819325087)) (lf 2105567) (lf 3359067) (lf 141303216980004)))) (node (node (node (node (lf 40133852274697) (lf 945863679390810145) (lf 40133852274697) (lf 40133852274697)) (node (lf 2105521) (lf 7453376426261984362564) (lf 2105521) (lf 2105521)) (lf 1621361844068098120) (lf 3228009)) (node (node (lf 1252047979033067543) (lf 7748515291257270468616) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 59929625469003) (lf 1117027414004367540) (lf 1080976068271767619)) (node (node (lf 127555698294953) (lf 1062960569982205964) (lf 127555698294953) (lf 127555698294953)) (lf 64327135158341) (lf 9445881518900173848766) (lf 9150503889449974857772)) (node (node (lf 16577405111) (lf 8781532967083465801750) (lf 16577405111) (lf 16577405111)) (lf 12765696389844770185290) (lf 3424553) (lf 17247272972))) (node (node (node (lf 614411) (lf 1157552661139882058) (lf 614411) (lf 614411)) (node (lf 11953868501719538221060) (lf 8560199086184591867974) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 138554573168844) (lf 3178869)) (node (node (lf 10671595659) (lf 78067875823628) (lf 10671595659) (lf 10671595659)) (lf 1062970472298815684) (lf 1144050111280234678) (lf 7526956208386795044880)) (node (node (lf 129754989985965) (lf 1044913185855143950) (lf 129754989985965) (lf 129754989985965)) (lf 14832804037) (lf 3293443) (lf 9372026953419035902006)) (node (node (lf 16711622837) (lf 1044942872669356068) (lf 16711622837) (lf 16711622837)) (lf 6241820701) (lf 3547567) (lf 725162012908371982))) (node (node (node (lf 1215997190170861578) (lf 74769206706184) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 57729259986953) (lf 9224317903835385970762) (lf 57729259986953) (lf 57729259986953)) (lf 111225898279995991730552880) (lf 3416479)) (node (node (lf 52228882882575) (lf 111055640756236) (lf 52228882882575) (lf 52228882882575)) (lf 999913480043151502) (lf 68727731871803) (lf 6346382606463792283672)) (node (node (lf 7583703087) (lf 8781532962685419290638) (lf 7583703087) (lf 7583703087)) (lf 119311441649815) (lf 3293453) (lf 8855419057754612645974)) (node (node (lf 8389107741) (lf 1071967769371164708) (lf 8389107741) (lf 8389107741)) (lf 17114587355) (lf 3293515) (lf 1157560354231730198))) (node (node (node (lf 936845490254913678) (lf 8707502788712033533960) (lf 936845490254913678) (lf 936845490254913678)) (lf 8560262142083443769480) (lf 16846315731) (lf 1143997876692082712)) (node (node (lf 1315075283132653572) (lf 135247849373708) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 14027432081) (lf 9445872513900345131228) (lf 6346436652957855711262)) (node (node (lf 16241868980) (lf 9076842997451894620174) (lf 16241868980) (lf 16241868980)) (lf 14564384981) (lf 3391773) (lf 88519813136392)) (node (node (lf 516145) (lf 909834881834975270) (lf 516145) (lf 516145)) (lf 2105565) (lf 3318163) (lf 111061479538726))))))
set_option maxRecDepth 524288 in
private def p17306 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d43c881af109e09cc13c852d0e7e05941b886370a92167c412883304b21a5418e80b506ee0df437580290e1e046400b8251047e2a7c2e441af835e06c438780290dd502d603a8791109e09e4293852d0e7e05941b886370a9219442bc87790a561d0429487430a421334265848904061cac05a85c486e301d4293852d0e7e148420483ff08c20bac193c2bf0e6505960b281670e1e009c36a4203812e128c03a8527080a0fdc427827310660dc41ab8738810f02dc2e8857680eb01d421785270a561d04296873f0a521d0c290840507fe0fdc21f832704060fac1f6837706f20dec1be87390e6a1cc43758243068a121404380890df212740ef847109f60dbc32e80b90a8e170431a86d502ce1182101c3270a5a14a421f80750a4e14ac3a08743080a0ffc1018485090e122439a872b068a0224045823704861bac37c873101de0f0c0ef83bd0ba3151c2bf80d4877b149c296873f05da14ac3a081b101de148420283f70aee174432780b304c6132c04b835709460dbc39c420380ea10bc293852b0e8214b439f85290e8614842048221043e0ef437c83c303be1c9c27d8203035e06c432e870f0dd6151c31a846105da0bc439886d50052020a1dec52d00ea10bc293852b0e821cfc290873b099a193c32886550a8e15242a6865d0c6e15f41de86eb01de02dc00c85c10daa203e0b382f108c10ef629485270e86148404380850e6a1cac1de81db09f51cee0d881ad0dd60214395472783be0f0c26684fb0c9e17c632f865c8b8b022437545c18812088410f80828b572b64084456b8b22125e2ff85c4864f149c34b83258906104a0c4c475082501d603a85270a5a1cfc295874108321c3c241817d0a5a14a42c0844080eb149c296873f0a561d0420b873108321c3c20a8529043e086c03a8441087e062412181230a4e14ac3a0852d0e7e105c39884190e1e00a42c080908313149c29587410a521d0c20283ff068a1c9a03ac5270a5a1a5c294843f052e1cec20985270a561d04296873f082e1cc420c870f08121054202828100521bac1be81b1004e1b540788019090a14a43a18075092e1cac0ed80b70aee151c2d5818880eb149c295874106fa06c4296873f05e2059c0788485082e14a43a186950a421cd41de80b70aee15e42be85470a9215342f8856b0c0a1954193832500ea0fbc2648015047a0d3425785c10cae191239dc52d0a5210fc293873f0a561d0420b873108321c3c20a8521080a0ffc1fb821f043608dc156824309361cd42388473076a048c39d802704da1b541b580f105e22bcc39c47f3881e170432b860e8e4f1cd424387268fa71ec409787f28e4f149c34b800b101e149c10f820d00821f4c0aa81490e4d169623f85a4962b12040ea8180962708ac01e828881a301040684b118a5a14a421f4b0f861e17ae00385eb0c5e14ea54dc1d50191154632b85508c272adc08545a58a52149c1d884e88a73169429c861315352c36020800a9617149c1f3840c818303040054b0788e6104a57dc22f05ea0f745838afb081a0a3c1c3824a8f4b1e8c3d282229613090c1e582b688df14b42374b07878a0f1c1254b05851e0b7a53fc40f14fe049a581c459089d2bee17a8afb08192c06004804504ae0b7a57fc22f04912bf6117824a95f709a416f4af98462002a57bc47d02fd2bd6208800a8c1b153c3064af387720f541ba830707de0c8c3018af18cbe17c2304c54d0c120fba2b8c6590ae12b9e57385708b5b1e7c3ce82228b0305b40f18138831703dc57484050445035e06b818b0b02194c2d64aef83c605b411146e381e603dc3714ae1845e2b82576c23300152bae117800a871b03dc1c680bc95d303dc05e4ae78cb2176a562c4810825165e562859695cb17742f4459980be16642b2c64b0ac912fe28884be8b5f199c2d745b98a4a117c10286390c7616e2571c5230a4a10e2570c33306312b7e23e84128c4f195c3134add956e041a308c611081d15ce31785728b9b2b2c127459d8bfe173229bc537000d15162ce830f0a8a17ba56dc03b029204aa56ccaad0b2916a62a285a895af169c2a0c0070a7f150429f4ad58a8a1672569c59d04a615142e74ad1845a2b222b1c6590ac52b3e1148a84959b08a4296852b084a109c12c810d049e041c565c5cd0bfe166a564c253061e2b1e2e58ac58cb2179a2eec64b0bb92b0e12085c10a6214be29780069583005c0814abf8026040a55ec22d063e2aca2c9c5450b250c36116830c8b432ab42d045e5953e1792549c0071526040a2f6c5ff0bd92aee31785ea957309ac2124ab7881e165c32c8610956b0ab421f4ab3861a14f62f5853d0c292ac60a7810a955f044408446158c2a103a556c6570b192a8e1158aa2955729f42ee4aa9846a0ccc125428b845600fc1454a85950a0a32553c5ff0bbd2a96115829b15472a1414545358b4614d42cb8106950b2a142ee4aa18bb22a7e32b85c0953b14ac2938363096d2a6e115840e9533065424e4a9782022a560038a938b1a195c2974a87807e2a1a548c40f04a62a3e3088a8d8cb2172a545c40f14fe04aa544c64b0b492a1e53d812a950b14e4541c613081d2a0625b81a506d929fe2d28a7d8c96184a53dc10b14f3168c53bc6590b2d29d6114822b105d0c26116830894e7087c106815494e30bb40b2841b08bd29be10f821b023d) (ReplayFast.packedGroup 6 0x27609887f0811708c4136824680db14a429384cb00da1d92043c3c303be174203ac471082501c6136803080db02743ef406b84da00ba034c26d0059007e1f585270a5a007c37d80690a521dcc359800b0182030c3a3876b09be13b442d40698a4e14b400f86fb0a521dcc2958771090e1224045401f8a52149c29687730a561dc42048221043e086c10a820d00d2025c035808303161b64377801f028601243bd801d0e2a0fac3da84890e5a160422384370f61007e293852b0a5a1dc410f820d042a086c034809700d6062c37781b106fa102411080830db201d4294877303be0f0c03684870eb62c243a5801f010d01b6038840900ea0ffc15d842f0a4e14ac2968771043e083410a821b00d2025c035818b0dde06c41be822101061b6429487730a421e4c393801d00d901c6204807507fe0adc15d842f0a4e14ac2968771043e083410a821b00d2025c035818b0dde06c41be822101061b64294877303be0f0c0768521080a0fdc242864709f619742a386030c9e1324251836f0ec60d4c1aa87af0f1601c41f7406b8a52149c296877303be0f0c2958771003201ac377837d0149021e076808680d701d429485270a5a1dcc0ef83c301da148420483ff043e08542b580d50b06153433184fb085e01aa052c0ed0362021a03ac5270a5a011431b406f885e10241ff821f042a0114035c13f057610dc0a1406980d2151c2bf85270a5a14a43b981df078603b406a40698a4e14b4076852b0ee215dc03486ef06fa06c405940698a4e14b4034872d00d615ac0ca87dc80d7149c29684090442087c03586d90172020a035c5270a5614b43b880a50ec60ddc30185870a521dcc1e180ed0a42035c0fe81a900ea028405c870b07b20fbc072806f00d61dea06bc64f0a4e14b42958771014a1d8c1bb86030b0e14a43b983c301da14842b580b9099212a403a80a10e160f641f7828101c201bc3bd40a58a4e14b4034872d0c9e16dc294877303be03b429587710a421024110821f014602943858075035207bc102856b01720224041875b0db20de40b184cd00db1c5420a854a80d316dc2c385770a52149c296877303be03b429587710a421024110821f091206b432886ef01ae0fa41bb837b0ec61d2c2a480a3014a1c2c03a81ef040a039402b807f0db201b42968527080a086c0ff816300d21c5407280290e16028c574406d8a4e14b4295877101ae0dec3a583770ec60fa42bb86510dde06b42db85870a521dcc0ef80ed0a421e6c05180a50e1601d40f7820501ca058c036871500521dea140c6030b0e14a4293852d0ee60f0c076852b0ee214842048221043e12a403a80a10e160f641f780e100ae01ac03f86d881af149c295852d0ee206b429487730912148432784cd0aee194437780d70a52149c29687730a561dc424482810a930fac3ee4281882a149c295852d0ee2060c06984090442087c10d80b901061b6402481430a92102420282810486024a06bc4150a4e14ac2968771035a14a43b9848903be0f0c10f821b0f36035c05c877b0246045c38a4651835a03b41be80b28c8f14ac29483310c7311d424d46378d66002a045c75b01161cb22b5c5290a4e14b43b9852b0ee2121c244875b01121cb22a4c1230a5a149c2a484170ad5152629685270a921d2a307c31d011d17262e48b108a9f153c2fe45d189f6198c2a6858301a9172620483ff0016011415b45858c66199c2c245c58a5a14a410f821502721102298c5310b19170632c86468b3f1fcc11f45318a6206ba29dc53b000d02ae05c80aa8af308bc12544619066212c1a78856886f14b42948527086e11843b943eb8a5614a41f5456b883a1c522a5c21f0436048a2a4c4190e21132e29585290a4e1dd4254876488c310d439244378a5a149c21884370e45092e1a1824a87db09e412343eb88ee2a620a1c21f0a4e2c4429487590a5a1d5410a81430e4210cc3e943bd821e201a193ca8f081d035e07680d6857f1fcc12041af8c1e103a0b2c40f15560a22077c56b01fd02d62a5863880eb14b429585290a4e14843a1873f0e8202d439882ed06f6105c03a86eb01de06c40b2871b02c210cc23086370a9215e405b852700ea1bac05a87310032007c2e086d480eb01d410f821502860afc0d785270a5a1cfc295874100ea14a43a1871b0866215424483bc857f14b429580b5084a149c296873f0a561d0405a8731082e01d4294874308120ffc42784310e660c9c15f43bd81121caa193c343035f149c05a86970492149c39a83ff081201d429385290e8614b439f80b50e6206bc19343718a5a14ac21241af886208e441240b58a4e06bc39980b500321024110821f01060ef436a41af835e01d41f5885508120ffc1b8852b0a5211dc24d43eb80ea149c29587410a521d0c20483ff090e1cd41b8c243057d02d6293852b0e8214b439f821f043602d420a84190e1e048c293852d0e7e14ac3a080b508321c3c01386d506e21ccc1dec5270a5a1cfc2948743086201d410f82150f62012c09f871a86e3149c03a869708120ffc15d8203808a002a0d7c5270a5a1cfc29481af0e8502d629385290e8614b439f80b5035f10cc38d816580ea046610f8215028502d603a85270a561d04296873f0a521d0c2908791109e09e40b283710c6e152432881af016a1cd42438379099902d6293852b0e82)) (q (ReplayFast.packedGroup 6 0x117e240834f141a10de118841280e301c420cc197162903b6240818080e304c401f822d0c22103c54181af0b8217b45448547155a049c0948145038a01c407684ad0986117c50e8481049706540bf420187ea04561c883d881db04c401f822d15062a2409481c5069e03b4240817f03060c1400988f081db0d341a48131007e08b45418a89024e04a40f5854715c606bc2998aad081e2a9c30885c109b608c42b680fd02ba0454240824b095603b4100843707b1092e125841903b210e22b6c1c5030615ae240817e80e308b450d848100e2117a2a2c183020501c61a783531416265c03884c5830605fa146c4af01e214241c884f080e303f4081810d002e003c501889b017201c2125cae30832130c262824b087503b6118828c81d708b42a2408181d60202043c0ed010d15a60208b008a4b06ec5774241844e090211fc227047d08f6113823c84a308a4128445b8a4a116a27cc52309f113de29184f6851308ac144428784560a1a22ec52508b9159e3058588800f16cc00345598b6615622afc5ff0abd155e2ff85568abb18ec2f145538ca617ca2a7c6530ba5153632f85f88a97199c2fb45498c5e19022a3c64b0c51150e325855c8a7f196430e45398cb2154a299c6570c7d147e32b861a881f185c20743ef8c0e0fba28ec60307dd146e30083ee800f150c003430f8a66001a185c22d061503c6116830e81c703ac071407381e201ca129c22904a502ce1ee80b2816f14a405b45198a4a203a287c2fb1611020e07c808280fb03e403e407b81f201ea123c22f048d01fe07c807e88db14b4236446b8a5a11aa234c52d08d10c5e11a8316862b08d418a45078a4a29c2122c22f0489095e1188256863308d418c431b846a0c6a14ac23305291416294850689b314ac26c45038a4e147a26bc52b09ad135629584d489a714ac26945018a4e147227fc5270a3513ee2938518899b14a428244cb8a52140a264c5290a0112f629484fe87db08bc1f6428d84560a3414483070926092a25cc4f309dd092e14f829705320a6c1258205840a0fbc30685bc84971fe4125880c891326c4115840f0c2e17fc2ef803f05120a8446c44878b5603fa22fc4af061e14241c883f4888f02e407380a6886f142401f8391072a13c428781c50cca04a433381330b6a081220ec2050b7e16f2202c2a111c10fd627684f30872115c22a43eb9312034607380d087d3103c30b85ff0bbe00fc14643d984560a321e1c229069e0f0a172c40f14fa18b2170c2e507ea0b821eac03d159d0f0e1cc8ac886e314ac293840507ee0dc21dec229064d0e762cc810a86fb16cc2b4437b8bfe159a1bcc01706090dde1ab825286e311f454084b886b318bc32643558c5e196a127c229049d0c162988102827f08a409f42818452173408542658c9618b2110c6570b1a03fa0ffc0070a7e166a0fbc40f000e14fc30b40e98a5a14ac29480e8815b039c05641e98452094c0d8c0070b96196429941ad8a1611420d0cad70255062e32c862a827f2b4c085412390b22134323882a81d31dbc389841d0e91007627084df0039039601f816481c314e409440dd881e2a3c12740d587c60daa05ec1a1030207dc05340b783d21412059c2f31609029617d83c70819028e292845e812f0fc41fa82ba810b0e041f082f508190206071839d0a9e162a037c475046a0cd418c406d8296210a00ec01d00820292010c1470b71007629485270a561dd400f821f0436038400e802103fa1f3420b84190e9a1c5c1368122804314a4293801d0d6e04fc2e487ce803b038429485270a5608842048405043e086c010806f04e6020436d801d017a01b405180a10e8612f4265879500ce1ee2036c0e1004201bc13982210a4e14a4204821f01021b6c10680e50e19007629385290812087c11080e1004201bc13980810db609ac10d86f100da062c00e811d0e2d01b629485270a561dd4378837d03620384010806f04e6007c204821f0442020436d82f102ce03c420a824d0a420fdc182806d012e0d9405987650aea15f4333860b0bea18f41ac845f07aa11243b683af05c501b6293852901c2008410d820d04aa035403681a70e8501be29485270a561dd400f806f083229bc38b406f8a52149c10f821b0fe201bc3c78123077a1c5a037c02101c214a4296840907fe087c10a826d15f201140378139056e111c427402181c2093429485270a561dd400f874d05da105c1bd802104ca175431d857b06e21ddc04286f1036202da042c5270a520374397801f0a561dd43a6841700420dc43bb878f05da0dec070824d04ca174c32986050a4208841fb820d0172022404280e90fb61d7437e870d01be0efc1f740dd8042007c29485270a561dd43a6841706e21e3c3bb83eb10a21fc4176837b01c2093413285d50c7615ec2eb860b0b761484110840907ee087c10681ad030e02dc37880b901d21f6c38680dd00fe08140b386da804314a4293874d0a5614b41108409043e086c00c80810db6008438b8425024507f6135837083bf2adc08441a98c32103a06ac47b01a9062e3c283eb0f2614a4293840507fe1e2c1a2831f0eb904fe29485270d6e04fa0b1c47b153904fe037800a81cb01640aa872881c314a429383f70d6e1024005804505bd035e31e860b0ad903562958527096d030e23884b6814b14a429386b70015) (ReplayFast.packedGroup 6 0x1c40bd85090456128c54185dd0a8e117c30d83f5121518761c886028c3704c401f847f15520a5c143843b0722115c18c824306520cc421484250c17070426a45c185160a5c57e450984562a0c2ee81ab08be241a0bdc22b02f611fc5418611035e2a2453b8aad07ea182c1d8847f15c10fd61d8822b1506151c5448131007e049c0a28129038a18442e083f50a12180c1a384af032e03b21d5c3a3075610320bdc03f045601c45418a89035e2ab43088a770a8e177430d848102f612e4492461b84562a0c2ee84f9054223d230cc26b048d183631381ae8c1700fc503817b1475180e23f831a8be32c3417145e38bba0a222efc0150022217a2e5c03f045607da2ccc55f00a9159e22c8420872b003c4314133863a0c32038c5b7072a04cc03885990ace00fc1c989c28b3308ac2078aa7007e0a24098803f072a08ac5418a89024e052c03881330bc50e56038803f0456103c553828905360a844774071826601c42cc83948b6f00fc0b2c22b02c916c61368afe8b3300fc115840f154e0a242b3c14b007e08ac5418a89024e18440c58545886a113a1cac3950456103c55388e708bf00fc22f4395807e08ac0988611081e2a0c0d78a8d0bda2a245568127029615142ba8567072a094c45382790c05159e098822b035e2ab42ba8545007e2a0c54481270296103c553834f0ace229c1f68297051115d608785b68acf04c401f822b15062a24093814b035e2ab43088a7714a212040bd4545807e08ac2078aa7072a0fae135857505110e56098803f04562a0c5448127029606bc556861114ee12040bd85990a890a360a6812680e304cc01f80710456103c553857e840308bc586407180e200fc115840f154e0a24115840f0bda177a0f7c00f0a8101c61a78131045e00fc1158071141e2a0c5448127029a2c344a6407186a60d1c098842f007e08ac1a4825700e209b42078a83035e2a9c5448aad07b204a40938391038a05340f780d1132e172444441ef92a61724439415d8336042a099c28d045605740d585670266066c30941338b96159c2d88133040200fc11584db081e2a0c5538a89025607140f78563072a0faa2e5c5670b6204cc100834f007e08ac2078a83154e2a2409581c50b96158c1f5c9b912720a6c143839107d5172e26d81ee8acf08042d881350b960e5410085668b97052401f834f0ac623722d8c5b1069e0e522d8c201007e08ac53f8567807e159c1c989b88acf0524115840f154e13e414d82d9126d158e16c8393126d0e561158a9083df08ac308840f0ac629dc553805f02160f640f7819b072a071c07185670b6116d60a4810a8a0f29ec0934201807e08ac0988611081e2a0c0d485c1092e2a9c54485470252049c0e28145040204c401f8127029204a40e28347069e0d4c2da81ab0b96141c12b45cb92ae26641ec839101a1141e115827305b221d4007800689f300fc144434984d6095a14cc611081e2a3411dc5ed0616150411d825082bb0a640ae8348869b0c9c1284349807e08ac1a48611151a0e4c12989fc86930d3401f822b04b206ac3088a8d04a20e4c4fe429982ba0a3401f829907260d244d3439384560a6c0b2434986920d3601f81d38456074c207434984560964139826b1116269c3f985ca853300fc11581310c22103c54185c1154e2a242a38129024e07140a282018402142420c84ae840b0e0c26a41d3954e17b4144829703a609120f5c50709f217c431a41d7838a03220aec28d007e08ac1a78349069a05744d4840f092e2a9c2da89fd0357120430b415d868e095c12c827304d600fc115840f150606bc3068497154e2a242a38aad0262182c1ec82890b6a04a40938ae3020603fc1c982990ff2075c0f5815d0356081230bc22f0825183644589a70536172c55082888c17005c0078896851b1124217828d00e1181e12c831d15fd16260878adc851b120401f822b0b1218442078a83035e29dc2e08aa70bda2a242a38aad097205ec146834f11ba181624084368c0307140cb818082f704440988aaf01fa04a40cb8183038a05ea2c4c5890c0208ac308840f0b8217b4146460383a62bfa300c48104560d3c2078a83154e2a242a384b912251626115840f15062a9c54485890c0115162a2857c8c0300fc16c8289053626fc300895c8b1308ac2078aa7035e2ab42f686110b82162414644b9807e04d415084b907220a1a2c4c03f068e095c136828905421622300c1310bff052409345898afa238c0c181310b12040a2fcc0b9006117de12f8250897304a421e81c5097117d614b85f3863a2bf22f1c2a10536242a2efc29703a62bf22bdc57b081d175e12885d5958e0c2a2e9c0e700c5074e18e830a839b07340e982228ba30e3c04845cd867e2bf22e5c29b002208f22e4c1310b7116fe0ca857c8b7b0c7c46d45bb826a23722dcc1170b6f003c07f45b58536005c12085b3860e0a1a2ccc013125914be29b852f15122ab40948103098b0714262458d8abe169a2c5c013002e24222c4c013001e21aa2c3c01301fd160e26186110b8212b2247c31f06150a36240828c891304d4150843c883f130c2478431083d01c603884888aff117c46c457d890207540bf457b8bda0c2a2bbc28904b215d614b824689570c3c546825088bf0a841444071845a01c42408611081e17042f6845f051b075458a81970519))) (q (q (ReplayFast.packedGroup 6 0x744178a7501b90076296852708120fdc12c811914ea007411b8455028a0b7c0308123105e200412f878702f600ba11bc119003d007608c801c82c70514091c03f045614a429381a9081e16a4553812b09da0f6208cc23108120fdc2f880e98a5a149c10f820d05b2055422a40e580c205aa061c7d3026204d43cf401d882a007412c85c508120ffc31f82bb048d007e20483f705b9007612c85c50a5a14ac294840907fe0fdc26d80e5003e007407484dd09ea04640b180c3056a1a7c3a883b5081e2a9c091828b0c722112091c52d08120ffc2e282b50d3e06bc54f83f70ea20ed400f852b0a4e0c741898695096e1d3c252882b108e09040008aa28187198c57f8261081e2a9c061828b1089030e331840f154e185455d831d046e191c061834706120a2c41e40c3803e14b429585270ebe1294061830d0245098626d83ff07ee0ed43238845007e2a8a0b1c5c50a5a14ac20483ff07ee1d9c3a983b507ea0ad208cc25901ca0a5c074824702c6007c08c881c82c7007414d82a30f5503a607282590d2e03a200ec0e50b8a14b4294884104c21ac40b18769073200744258745072e14c442b43978a5214ac296876f003e171426184a710aa1cf423a81750939058e294852b0a5a0394130876f003e136c2e283ff07ee0ed40b188570986129442a876108ea1a5424d416387fe0fdc1da82590b8a14ac293816308f620cc25b825b0d2a2bfc41242618b8a2104072801f023308ac1f440e58232096407285c5086600fc3bc822b05da14842078aa70b6e0a5c1e084350862058422e863d048e20941308609072e0f6221ac40907ee112416e85c5007e08c41ec83990826120c4254433886610c2072c119045610c4306843501c9183620b811904b21714295852908120ffc15d87b10eae0a7412388248a6311ec209443d8c1a10f2218c03f045606a454185a90bba193a099c533035d046620b841b0b8a14ac294840907fe2104099881d056a089c08c8757086a14c208cc5c5108214ac219843102321c7a099c5c51082096420483ff0c8210c409982bb028519062e28841082e096429585290d6a06bc3138247052e190421e41338b8a210426e84f50cc62114323883d0c2a2aec0998afe8c8319043d5464d902a2b343fd40ef802e03ba298c7eb0a62193234bc41514dd1a561ff83f706220ed2333c10715aa1892332c197030605f2331c22d045620f432388448cbf087c1068a7305b2055a32ec5d504a5196e12d80dc8cb316741274345868a0252328c03f0c9a1644328858e8caf10241fb82e28c27052c30946558296042a329c39901e119465538a890c9f0f6400e8128891b12342f4453d8a7a0c22326c01701fd192e0a58a7e8c8304bc3f544ed8722071427640c7818e002a1f4c4dd07d118fe41a882d04b6214a31dc037024d18de09781a90b26161a31ac04315d906e60dc84d682d705ac03f462f84d22bfa316c4590c1a10ea315c1b1049d18a612c8428810300fc1158a831512177413280808c3b02bc018461b87ce0b72301c25904ad178e56b812881c300fc09a80e08b4b066c084446f85ee11ba2b1c2351619141611a856289e313c427583c90a0915fe3d787ad0445151618f84948923130c248447f898210aa20fc0b900590fae1a782508757177414341db826a014a040c1270a8a0a22038c22b1506177401f8289010208ac5418a89007e01c409382650a8901c6040822b15061774038803f029615fa038c08100e200fc1158a830bba04c4544812705120a6c150814b11dd01c6038808103b608ac54185dd081e1674098803f1512049c01f82890542052c47883d90722180c1d1c34704a5076e0388081007e08ac54185dd02622a240938289052e052c0d78aad007e0fac01f81db0b920ccc23f8319062e107c12283a306b61e0c3c082670755076e403880503b501c601f808104562a0c2ee81311512049c14482a1029601c447a457784f22bfa29bc5e30a6d0eae1d5840d06c2180a2b1c47f082514160f285048a1306e426a419984562a0c2ee819881df03bc11e448d951204a220fc26d05120a5c122440584da095a0f5c577049d05ee0868adc810300fc1c9817b03d602041158a830bba117c46d408182f602042d2822b1506177422f81af0a66184429f840f0b3a10143ce847f04b209441a383170c060c74194833107220eac474828b04ea107c4714405848e0a7e14b84f8810302040bd822b1506177422f88dc83d708ac54185dd02f601c40ccc45f11c1020601f8393091a05ec202803f04562a0c2ee808113861fdc3fa8289052e076a040c07109b607ac115861114ee2a0c2ee8565007e158c14483d902920a7c085805f0332066c1eb808083d708ac54185dd007e0a2401f822b150617741f585a50c2229dc2b282970a12186c12b836503d6052456e810b00ba0434089819b00ca01ac44341eb85b21f040f5461b845600fc54185dd04aa18741ec45098b4a1fbc0ed4405807e08ac54185dd051201c4202448d82f6123225cc32f0631123603889ad08fe08ac54185dd1512151c25c88d883d70b54122832d06520b1420641db88fe0ccc18b8319048a0d6c13383aa82f700fc26d813102f6005c14d822b1506103c0d785dd0a8e125c5568287087a10ec11e8241020603fc1dc81db091a07aa251c39115c10fd61998afe82f7) (ReplayFast.packedGroup 6 0xabc1d382948e5f043c0ef472d87322af221cc62708711cae23884cf093d12de26784b683f313a40fc8502856b128424d81bf05691bae00a88e0858f04c4093423d852e08f2142c2d7058e0852120c2270e16103c00084970bda0a1412043ab87560902318c03d03ed170e1d982948abb00ec2a085c287df005c385437d86fa18c2183c55d07dd08ee01f829b0452103c551823b060e1baa0d8c22903621c42394c017002a237a393c0170e311c9609a81288e47004c01b812f15251c8601b81f68e3f044407f471d863e13fa38dc015057f00dc38c42a385460afa2eac351063e175438846b382e61aca333c4590226199c2104719845207da2d5c5ab0201170e2d385fe877b0ef42e1429980020d44114829881e30d4407887108e2f097406e40f1958e03c21bcc22706f11c5612e824e8e27044408b88988b870d4412940dd845203721d5c3ab0b851c461a882508e1f0444087887c8b3f089c2cf470d834a2c52385c22703ed1906137802c86e319041b846fd81ee03d4046427186b609c412b44d98382136237dc3c507960a522acc5590c491be61398256850b0a1418646f1802e1bc2306c60d03511bc6113803f03ed1bbe1a8834c8dd7089c14d840f092e090400083928db70e642f8411d823a124a36cc31f0af507ae01e81ea80a70034029457b845a15ea36ac03d03d1076e01b81da881b099c20640ff802603fa306c229000d148e156860c810f148c043437784520dda367c34315fd12fe241831a88f311e425f43df83f20f7a16ec3e705b9149611485248d6f120c0bf40b787a602da172c2e508451ace17c807e8d3f118c2134209841204e2062c0b9018a029a280c35704a1139e23e81a502f9028e0af80a287bf139c1ef85008d2f118c22a46958a1612ba125c47704951a3e07980f50199198e56b863a8cbf010c07c80f300c5195e2678424886710cc1434063828a018a328c1c902fd193e1168227113d03fe09780fe8bff00ec2ff434d8452096c1a6433d829a113a19bc337067a0852326c2ad0529191e17a82568c8704a42d081028c830bcc14a463f88e613f4277463d82fe06cc0c041d183a2068c0c04639879e2bf2306c3dd052918261e784bc8be308b455945878b0e14e22f2c26b0851161e295803302af03e4079821d04160b4c0ab4137826e161a0abc15700c5171601b87a68b6f03e407b802c8b1b11dc209452b806e14aa1ffc00107fd10ae12c810d08551586565824e8ab700fc01d87c88aa3133c24e4539807e00dc3d4453189ea10f2296c47702f914ae01d87968a53060c04a414180b21e5a072c2f901c904f609e821102810c0e018802b07020c0c10a445382ce0bc405142dd846208cc22982f705b9149e118823305ea0b7a11dc59d04751496113822b143d12d61c3837f04ad129e0fd83e3096a140a124c23104aa129c12383cb049114861c184d289ff0d4418544cd85ee11a21e4c3c909990ffe18f83fe89db0f9c26ec1fb09fd129e04283e104920dfc10a40a587b60292252c39906191186180846c857b0f2c10a42b9857a0ff415c445d804a15442b043b189860ec42114451873210d2052c381014910d61ec843395ca03c2218c3c7056d1036155826904290ffe1ff8240881300ec00343ff8bca0c321fbc0f501ee023a1f4c483062d0f06220844303ca0f3c26543b18b3a188a1cbc30108d10dc61f0821480a7014c01285390ab50b9653b8a8d04a212a408442bb890205f215ac38309ad076e09a81db0b1a18ea111c3c707960c620dec32f0126023c0de8ae8839b118c221401d803a0732052c01d0149021600e8084843f007457d421b803a149210ac01d0819083600e822282870b94228413b84aa091a091c241092e190a00ec119003904762f6864281df08cc209409d826a18ea00ec01d013903a6308853f0acd030e1d880ca803b007402080e90cad027657c801c80db044c08340278bba0f6200fc22b150900761068215043e171409d801d00da14b4295840907fe086c02b80ef003e109c2128027023a006413c82b50576030c38c86cf02861c740af844b05e2028c06b8072803f007404e801d003e214c218806c81df007c077801d00da051409185c50a5a14ac10f821b084e1094566810d023a20cc3f3883504f204c4328864c824702742188852803f01b429685270246007a013c52d0a56087c10d8427084a009c08e420d88120fdc16f40ef803a201c03685c5101214b4295842504b2109c086821f04361f8c08e813104f203bc3fd41fd8b5204a2036c1fd0cbe01b20fec06d028a0dc4400406d8a5a14ac0368a75105e007441f842504b20372036c20d03fa200416c806c83fb20041cb88430a5a14ac20483f705ba0f0441f842703fa043440e822715b90f062e288410a5a1164581868f05c90e5e106880105b20dc6417801d159a20fa106c21f041a0554296852708120fdc22a82e28577087c10d8215041a0aec15087a505360aee2e282bb104903be14d80ee847b005c11e431385ca06b211fc31f047d0aee14e87b0813b171404e884e852700ec02e4261808a0ebc14a4237866a0c5a0b1c293001504660228aec80c3010c005401d803e007403085b70a5a149c15081190f7a048e0b18454823317140618430803b29d400e8119024605ee11a8324824717141b88460823317141a6883280c3)) (q (ReplayFast.packedGroup 6 0x50636e86bb0dca1b9c3718047028105d6023844b0f6504ae00380470bc20f643d440c3818604ac37e85c50d1d04ae06180450a7a018c07c80f700d20b3c29586cb07ee10040958067006a03e407980f50426087407b8a9b0ef21a3c3f6808d025e05d409c86cd01321b22200c5ad08010fde29e85ad0432084c10e820b0e9215fa095c53d059e14ac365806701f20b3c29580f70b5a1b041d987490a7a1de40e280f501ee03e435c866900c60b3c29585ad02561af409a804f10920ab435f40c387ee16b407980f50ab6010429c80c30ed2001c2f0874907b220e22adc5e30ed2156c07a80f7011a023c0c1831d0bd61eb43f6812f0ee91a3e2d6874888031d243c443f78bc603dc03180f9004e0fe4203868f06da01a420083b50ed21b443b5853907ee0c7436585eb0f5a1e243f68067025e1b4a2f5c5ad0bd51b2e2d687490f951a3e1fc8401076a03dc376803501e61c2404c87370dae1a3a361c063045a1e444184345868a1e343bf81110f01178e3c880628b5b16b400985b784160864109821d00c61e442bf80f7045e03d408c808f0f520c7436d8ac50f7516b610c8213043a082c2d6800d0efe16dc03141778402018e03180f301ea011429e8a9b0ef208cc0bb841280c7018c2058401056d170e2418335032a128229ac1490a6a17fa077c22d03ed018e03185c301dd0dde02786bc822b03e407a80f7064a1b7c02586b881df018c07788190f0a03cc07a8a9b03aa010434787a30f8a1d9420485e1022903be0778017002a1e72077c0630b86089c29c81f6809303bc024432581ea03dc37080f901ee1ba402386be81df03e407980f501de1bdc02386ca81df03e407980f5009e012c361406380c603bc3d1415786a61d22077c0ef0f0a018c3b2878702ad012607c80f301ea1c1c37a80490d91055e01b85e3025e1f92077c06301de08b429e882081df018c3c380ef0f8a08cc3b280370342053441382cd102600d420485cf06ee2b7c41440ef8086055a031c0ef00c61dec1928537161a1f2229bc015044e0a7401b8536864b018c0778015006e089c3c3832502921ffc14e85368cbf00dc0d0460d81ea03dc36f80490dd1018e3c380ef064a03bc00a82270cbe0b3403181490c191bf629e88308c1b00d411987fd0812173c1bb8adf1021018e03180ef002a00dc113860d0f8d197e031865f029a052c3e1465f8fa20524405406381de1e1c07c80f30086018c192c037002a089c0d040ef844e1e1c37e80ef0f2e0c9432f858703410c9607c80f30a72010403181a081df089c20487870b9e03bc192412b825a178a077c0350076089c2a085a7025605343d982cd0f4e03bc1bb8776864b178401d877b0f761ea41ec87a907320c943d64787838a05ec3bcc68f07f203cc07a84010f0e0ed23b2c0130fc91bf600b879c8c870c7432e4035804e1e6401386fd030600d43ec87d70072004c0978764806b009c01a87bf0086009c2c386fd0306190c3eb4035806a1bf40c180270fae004c3218045025e1f643b2c7650205190e00980f301ea03240e2812f0c851dd60098a928a7b03cc07a83af0a791db608880fc83ff042c5658250820f07fc08346d181e603d43bc45b7843203e410e80f70b6e00ac13c811e868b1b441a28804804f009c34780f301ee029c36bc1750df91b4608781130fdd17a607980f50a7b0114065416387221d22075c6c50da2013c36b4027804e08cc0b140278b0e0e441fc80f301ea100407b876d076a1da454d8b150082065c054834701d60fdc18e853d004d04562c381148a7b0c741c8853d0f5a1e5c18485970b6914f61c8853d0f961dd409787ec804f200c18480270bd103ae41c87ff0f9203ac2da47738ee62b6a2f5c5eb061112ae11484aa8edb03cc07a80f70ed91e4607a80f70666023a3c7c2ad048d183e307830c8f1709ac57f4787808a03223c2c227045620623c1c14915b91dee1fc80f301ea10040048235076a032a3bcc04101951dde23e87b683d3026c0f447758bfe1dce53c85b48ee3071407980f501911dbe07980f501951d962c8858f154e2a243b283d88edb02a4188808e8ed7087410981388ed308b41158838868b045c08987e082ef101c07a840101ee11dc0bb848306891d9e0a481068ecb04a41c881c50d1d1d8e2ba87618b4217fa3afc339067e08523aec47d02f90dbe1f0836e8c430e2c284454d8a921882041c1730105072e0e5856a873f14742a6839e8eb707cc0d3416f82de04e232dc2290cb5067e0cf818d02f91d6623b817e8df709d4214431989060c621b8c6fb06e11d5e0c581ac8eab120c0be475388fa06023a8c0b901511d3e23a831889a70e2c269444388c6079e221843f03ce1d361e684ca86e30dfc1b845d18e9a2bfa24fc5d1093d1d3657e80a506310af657f824706fe0af23a5c149029a285a1d3c045074d1d261168b0e8c5708a431545c3808a170a3a3c30f14ee16d2274c4fd09d108f612c823c890f04442434745952a15d22a8c4710aa11cd639a85d68e8713f4222474188c6109239fc4fd088118a61a786d88baf2a3453b824f0c52041a256c31f0bad11fe256825908fd1cf623884cf09351cee1a8839915a113ee27e843e87c70f8c27d473988c610a2314c10d0c511cd622b844e8c7f07fc55841f989fa07e431f473389fa1282398c03711890e9e16082cb042a) (ReplayFast.packedGroup 6 0x9ec0f1847309fa126c0df842f090a136c00e843f05ba0bc42c0802f0412105439e84d10852016413e82b702de056c00c83b707e20f4428184490a4e015c04784f7010e198434180b508b5023e35880730cf500be23984fd093610940df827b03c6007421f82dd05e208c411781c9046a03540048233056e0fec1d483d1019605bc017808f066a135c0e180a108f10cd611882330c350bc611782330862102a16ec4fd08e6126c21281bf04f6078c00e82f3087d007627e847302e2007402c84ef09d6145428b851307520b74201846709ad0b76178846c81ab0e0c16e840b0962035216ec3c707b6018a13dc4fd0e861104583827b05fa08cc117843084f70b7420541c9871609ea0c9c3ad00c5036606c81c90191063e0c7819300b102460ca8335012105ae346867505fe05aa1c3c2ad0f1e0e1c57e44b9855a148c24844b38966137225ac14d09271d5c2d1439784560a8431640e988b209641cb868701d1124657e824705ea04820acc26d02b112264ca83d5802a234a1bbc03b058d033616582c102420ddc0668afc87770e641ea42a587760ba411c82a488ab269c4d7825b1351114e48f813111bd0c1e1dd830688970e041c18740807300e4551443385660ac403142a7854e018a212c4730e65103608885aa881711cc274433186621d3a0e5c1910395101e1b0832d00c5100623a81e8842b11d4272821486df0dbc12b43ff890607a2053c0b9014d083616a820c82b3056420243f9832a14b21fbc1950eb205f40e281970ee50f1600b85de83d7167455381ea86370d8c18bc31b062e191c1ee83c5096a018a1f2c38b09a905d6116830e82570f84095408b8df215dc045837f07960f840ba806287bf133c238872b079a12721d5c349074f09ac0ac40c1896a2bfa049c22f0eb2030404943a5829618ea03dc17300f50e3e26184910a9a108a0edc0670542076a1bbc24715fe0bcc090437182e601fa1b6c3a5097104ce0998492868b0a745514115897e045418c433784560a8429842498a221152102c38104aa09220e0cab90bca0704102834883c304d401c81030b22163c5538a890a8e0a2c14340d783c20162039c45301ae01ca193c01500722b0a0b4c429084a05a4192c1c100b108de23a8236862309dc57f42f189a2018a0e1c1c3071e2ba2039c2f100e50c2e18585bb139d0c2e098812f12290c0e3a5895085bf0e6455142bd88b2159c21d85470c3d0a7e32680c30f1d0a2e09a8489050b137c094424985ea09fa10fc229064e0faa10ec03f0a0d086e0cd8357013d020e17c808284330e2c17a8062842b0c44250421387ca0daa106c2c500c5082e1b0806282cf04bc0098662827310fc0f18171027101ce0b3807283d30ccc01340a981ce02a20ebc12f020505de01f803711e505d6179816384ea091a0acc3e1048e0bcc095415595ea06020a0c399003d009e013831682772b2c1294027804e1742095c02705790486013875e822b009c1b840f9804e0e9a07bc027050903d6013833681e7009c18140a5804e0292075c02704910336013840c803b009c00e4085804e0212061c027043d026e0138b0a80d3009c10d4063804e085202cc0270419013e1ff831f0755012e1568afc80930e642194035834a1d4a013c0490b5a00d42c3804500c61e443b480070bc20a7c01340498b5a00d42c3804500c61e443b480070bde03dc07a808f004e090c18e83f9081620e418583470ad100d63b88027006a16b402585870452001c2f085b7052e1dbc1c8828b0b0e16b411485410b4e04a409787e8806b03cc07a81d700c6009c156853d0096161c2d682290a82169c2db804f009600d41a88048809f161c3928848809701a41c8876e8093161c2d681630edd009e2c385ad02ee013c01387190f8d009e02785ad006a009c3d385e30f5a0d4402486d50f51012602787a7006a0d442c385ad02c617a2013c04f02ee009c20383f90426087404d853d0bd20db41c8813900d2161c2d68035009201640f4804a81370fe420582de80b300d40248115013603e407a80ea809f161c2d680f301ea09340348391019a07140618121045a04ac0d0824d00d20e442f4876b009216b41168587006a001c2f085410b4e016408a809b01e603d41268069072203340e28587025204bc3f4858700c603e407a8289009e04ec362412b845a161c2d685410b4e03cc07a824d00d20e4406681c515b61e82090c06302421e443d641218186018c3c88120822b03e407b832506ee0452090c24d00d20e442f480f301ea03340e285ad0ed2197c0a488028187093403483910bd205dc06185e30f95030e07980f5072203343e4839903aa1f52025c32500961832034c5870b5a030c03486c3000e030c03485ef00c603d407b87910c1e20c2034c1590ed6018c1a38349008203dc07c8069043203d410e820b02aa04841a28141008a1dac2d6803501f203cc07a809b025505661a3803507ee026c0ac80f700c603e403485ad043203cc07a821d0ed61004090834502571b1c34286f302561bfa0acc2cd059e018c07c8035013603dc0348347043a082c0ac834901ea03cc06580c907be102c10e846d0432048407c80f301ea084c1a281390d8e1c0438286f30e0605d437f43f7868e05dc200876b043a082c0aa83f688030d2403143f781ee018c07c8069043203d410e8121068a)))) (q (q (q (ReplayFast.packedGroup 6 0x28f405a8065054e0cc430481ba8133045c4ec408781aa28f203dc36106b602641608255080e0912033c119004d015e0a58302805304d402b4027810e158c043810d00ca08ac1138347004e1494513890506ca0d8c4cd8a2b005202bc147809f00f615ba014c02906e2021c013852506c20d6c0148063044e08ac1b18a2b06ca266c48280650572256405a8a2d04aa0a3c05b850d00ce00b444e4067876e08ac1138817103608b403386690cde19b405882e90a3a0cbc57883230ce102de01382270456021c2928363145624140328a27021a0d1c257864500f72ab409b89ba8053009c113822b010e14941b1890512b200a444e807b00ce0b14113822b145602d451683e304c500a629282f90c81009e0438333004e16c457f826b0409009e0f28087021a02d4032822b0452291c10782650aee28fc1538027148a03d412c802903760e3c05b8528804f11d401342a7845608a40328a41016a292427984f5148a11d415a4265841e08ac114890f12c6019452080b51492021c450807b00ce099433c84f508022912132c087016a01942008639097906ee1158229148a291c13c84d30375083e199808683cb07a404341bb837628fa07ac229045628fc52380651482089c50f80b51492148407a8a448377130c35a4095844e0cd41158229045a0eac51e4087844e0cd41158229045a28f41d3822b045a08a451e8255045a08ac0438a5d14aa089c19a806514ae02d452f809514b6148407ac4f509861ad425e83cd041d025611386cf0669021e1138335045608a41168a3d012a0884115822d012a29541138335021a22a43678227066a08ac1168229147a0d9c12c826701ea021c57e8471079e126c25084c10306108c312859304c9025603280b5045608a41168a3d06ce0d7426c81bb14ae297c52d84f514aa0a9c52c84cd08b21ab435784bd09920ff40f280950d210a9e1158229045a28f41138335058a03aa107c3cf048902561158229045a28f4043806514ae02d452f84f50306122c04a820f082e1abc1e686a2841f1a6c1e68698812b08ac114822d147a021c1b48367044e0cd4136838d024202541e986a6837708ac1168a5714be296c27a8a55044e0cd41148a3d042e083c0dd84c90d261ad424586a708de1abc22c8a59058a0482152c22d0456052c508422584ce0bcc122408786ce021a05ac481016903e6112800a816b0894209409985560a9a032c065013203e404c8437016a089c2418334851f089c115819b13fd098e33e850b145102d6032826305660ac405a426584122762131c3e1092105ae115822d123622a4033896c81cb09543c740998456089c11682290132288451e80df808a12e204cc09900ca037c1f082a881bf098404c40d5845208ac1138333143d026611382290456287c03283e1066610cc57e406587020dfc57f8065045a089c212835b06be08ac512835d146e0b3c116822712b608ac51282cd133a0014500808f03360e72032c22d044e10941ad822b144a0b34519838507020b3c4ad8065013219b4072814d0d150266212835b044e08b41158a2506be0b34147899d059e256c0228381070a0fcc032816b01be28cc40f882306ba28dc1bf838306e608a404c84db01aa28d413283a1054a17ec352854f0986098a0b5c227045a08ac5128295059e256c519814d02d50a961dc839e80cb089c116890700ca019c016864e84cb08b4113822b144a0b3c4ad800505da0bbc0a6833d06fa017204cc22d044e28cc40f8823146e0e141bf837304560d1c51c83e30a161aa4355867f077202641cd86950a96192428d826505da1132147c22d044e10941ad835f045628941668a33133a207c411835d146e0dfc1c08373085e0b3c147895b01be0ecc51c83e30a161a84354869d05d20c1c1524425844e08a41168a210a4a045602283af0229106647e842512020ffc47a8419069e18144784419845610642c144298af6181c10f44258456103c2f68aa707fe23d41cc830d07320c742e04155808205521f8c22b007a1d1a0f4c47b03d10f6e56a83a98b520cea110c26d0d9d049656e81af024a08821cbc31f01950e5600b86ea855f16842dc42a9855e0aa4031438b8716004c006888c87170e5446d43258b7a23a20fac00f03e905b60b6832487131c4430384fe866b08b41158a2485e30cd417840fd826203f208ec31f023a123a1b5c1110f0501e6016803100f2047a05fc03d0c55023605c841f006205cc08f81bb017e0232049c19501250d0e12e84ac86772b6c30085b48323064432841f5825e1d1206bc1f501ad0cd60da81bb0ea901f617f807c820f00ec0a481068577072c02c818d033a0aea178c11b00b10b46168806285cb062c22742dd80262302163c135072d023e151808f12950a8e0a4814d140d0a361188b06837312742508389037109f612f81130a7e0b9213dc8c7025e24f2104c117001e04020f0c01303c1059e01b816683f30cec24f40cb802a032a0f1c2291521030613480c0839300fc16340938686024a0e1c23300e905c623884b682b700ec14640f384662b7a06ac47303f1032e11382a280472a341288a770ae2027c011810880ff01fc01640b587c2018a050c3e106d5023e0a5895e810f0d74031407f80c60e1403f807d02e603ca02bc13111c10076239801d082500be0b8846c803b08bc1188233084a) (ReplayFast.packedGroup 6 0x78a0fbc12f03ed06fe26a8509037e05f200fc4a3003d0ad601f8140855f118c22042ab86a6194a154c03f03dd045e261811708450a9e0978abe854b004c0c942a3841203aa14ac18302f10a46019800a851f04c40da410994ee2a340848197074611e20e9c405068e08bc005803304da074a013c577004e0fb2142c44315f909fe09881fd83fa03aa03ac22f00e909a62d480ea83d3129455d81e8837706ec2cd42678222017205bc14b016e0772132c13103ed04960a5822c8007000c0924263800618da130c0030e410956001836a820f000c083425180062a5a122c0030b1107d600181f48487000c318423d8006160a116c003151508ae001832682cf000c0b341a180060682114c0030ab9089e0018a928447000c3914213800614c2107c003087908260018408840b000c18941ef800607ba0fbc0030a5d07c6001830e83d3000c29d41af800606ba0f2c0031505077e001840e83bb000c30841bb80061502003c003000d06d600183048353052c05b4193800607da05bc18b0e6902ae00580a7015602341c08212811b02dc046417385be17d436d410195fe1d0439c83390c15029600181a90b26043c00780a50cca04020b5c00302620a1421e416189da1a5a0aec6f9068e194a0a1c003029600fc545801f09c2050a09dc739047a073209bc29b1625047e14b811e8267043412c873882570d3c214411f825a073207cc7390c421a7a07bc0030a6213d414b85f3092903d6001810f035202c42c981970412060c3ae40eb800606a2074c34f04be0ec42fb40c3832e02c205bc41f0bf205cc0da811e811b023405340b38982023a058c00303bd0296001872e81370f3c15b4099869e0d0a04ac0030c25023e5468a7704a210ac0844087800618fa018c7550d6e07cc0d381b5036e00c2042c47b063501f6001864a80db000c1a7858280d7000c30a40538296014a033c8f711e6106447f4065873200e202ec00315b9016e09d810880a7097c2b0806c80871e2c013c297063a0a1c57284a4804b04bc29a400580060c7c0994003844e0464012822b000a000c032805d144d001600280038456089c08c8229004a287c03e8002800b001402181270b4629dc1158227023208a40128a1f00060d8c1b28a2b133605744ff402580b6000e1158119045a02144ec8003023208ac1168227066a08a451e8025004e09b4202824507c20be40904027823208ac1168a551152009c097891a804f010c00282af024d000e08c822b045a000c1148a3d044e014c19a4003823208ac1168227066a08a451e802512da000c03588a900ce295c013861914a9009e08c822b045a010c01389d880cf08ac08c822d044e0cd41148a3d000601ac4548065069202cc52a402786ee16842e44003823208ac1168229147a089c19a8067080a22a40138259021a25b40b58043000611741494027823208ac1168229004e28f2042c1190129020e44c88b10222224202bc2c305a10146180878e8087020c021404785ea026a021c043045a08a4028804680a70b5c0128490808700940218047089208b40298043004a2aa402b408380b6010a03dc78f08d5015e152804680a7014c167805680a3052c5044043808e1124113808f00a20094113822d0452010c1678295075e2882028c2270456011c0a589fe808f08ac113804700a228a403d8959029227fa03ec483062d01ee113822b04520b6450f405d826a2412028c227008e08a40288a2300ba0b3c4af405d808e014411382a280a30094113822d04520b341308a20808f011c028807b004a2bf4169822d04520ccc02e896480f7011c1148025045a2aa4526405d82922822028c04700a208ac114822d010d011e02d822b045a033452c8025008d016e1998050804f009c12b405380f62bf4194832d04ae099c165806280a3009457e404785aa1242012c0a5045608b411480b1147a009405b808506910096042822b014a08b40588229147a02dc202822b014a08b405888a914aa02141148a3d008e01f40b58053021a014422b8603000610842ac802480a70294115822d01620262028c04700fa021405880a502d619cc05b8083048619c41ba82590cee08ac116891b115229544b6883b106e0a5c11380050006043401280530aaa155c0b085430aca188c0288423077e0774061805b00ba19d41eb81f1073617f42fd841d0aa6131c190408381620294115822d01050216052822b045a08a40588a3d016e011c033808505fa0bfc2f2806b14aa22a4059c16b0133026433540b1816202dc05980b501d1035612b80b581aa0bec121826903260c52059c0b1016e03ac1128085816e0214135812a816302dc052822b045202cc1988a450162019405a80671482292427a84830632088c12184bd02561a6c34482fd0d5e106c37d8a3e816302dc05980b081d70ccc05b40b3808e02ca074c3f5016f02941158227045a289407480a5016d03a617980d5056d011e2b1822b014a08b40238083845228f4113833505e604ac12b4047814a08ac1168229147a0b6452c8227066a0bcc14b826904da09ac07b88a914aa0acc1e88a5708d2246c22c86810132116412c80e9057a020c023867681ab0f1c1e58314816f019415c40b186660c52052c29101f10216052812b05560212052c12b070203ac13f822b045a08a451e81e9045208ac12180a5045a)) (q (ReplayFast.packedGroup 6 0x64c14c8119131502a61de865b1319004600888e1006e0704053c0bb137900460e0801100a6063c141812d017200fc1c980e7023602a405389b1068e129c22886d9086a26dc05e89b2831f0a0c4d3812d023702e407380a90236029a089c1a5088d02b60c7852c812300ec01b88bc80a7014c04880150232237a048c119037e1c2a029c1c1023226ea008c0111126070438b89c280230044029803f0121014e0e08011111a269c0298235137e00fc0d481f08023070408c89bb13b2223c008825d022624ec056898b037e06c2056c1c1023226ec447825d015a223c12e801103f902b61a380ad1356065c0a5828083fb06fc25541cd801a237a0e0c119049a080417041bf806e237a0dec0370e4906ee0d784f50871044e01d862a81d3044c074408d811a04644e5408d8232276c0dd89d9011a26ec12d821f13c611f41a686ef068e262c27381a5030612ec2608005032a2782046c9d9011a278c0bfc47d0c2d023611789ab13b605fc10f888f04b21b3c04689e11316066c03641bb93b60ffc4dd825b069a0d1c1f4831d0062167a037c21500dd0636075847d07b505fe13e81dc82fb04644d54129863e08aa04dc4630136073203fc26d003e10141f0836f080601fa08fc53711e903560978128818f0c14486407f870a0fec03f40bb872a064a05ac23d137d02be01b8236813f07140fe401f8ac6007a04dc09b088102461e28192803f007c05a80d4811307044d3408580620a8a03cc2310405007e08c8231001600cc00f819300631ca44828013137500b64a780871275007e24185cb005a000400f402d890600b418b835b06da0832016c5cb046a0214160848300020a0c282819100621be4139811f04e20d1c1b082e305ee0be404881bd037e10b401682f1015e02ec0e7831903020e440cb83d915ce027a018c48306da08d41188031097e0fa41d680c70656018c0bf863d04de022403c4031846a0214241836d068e0d6c1b0836500c606f40428483046209bc018818d00f202bc05d8319018e06040cb81ba8177120c05d808902fa1d6c35b41bd8912081400b81bd13210b0617d801705b9089611285cb051f269c00988ee844b172c105c0170383005446c41b788c60702048c24b07f202440e781b7034d01be241806f0b8606441e441bd931e06f44c94205851e053c4cf41bd829e081206ac15906662aa40de862f044a082c06a42bb88ee0fda0dec3fb03790406367810085370ab40f341e185420782059c001016501ee230807a84af0ab42224235878a0e2a0c4c2350311067e23e819e84570a7411540b586ca02d412b428f9342267c10289a2816b0d9405a8aa8837b036c0de416b83ca2a2401f829b02d62a9211ec23d13890986448800d11c107ae30281ea8473144411c41eb810e07ac128c9bd072a172a120c05902a2119412441eb810e27342408087040224f40f582e8847307542408320846f004c0fb422384622c320fac5f10bea2a8a059c1110005021e04380b2818700cc57540b3818607d4059803f0b16064a0fac0b3023215f40c182231239030e08880c31629021e1178b0d010d02ce0438563016503be00780ee8167021c10080b2823b004c00b8902816702cc00b838b0166004c00b8907010e010457c890300560ef446a40b3823202cc0fa811d032507d60fa826110c507d637888a901de00dc433413f806e07d208ec10f0005046e1a38197029604fa05ec391081502ce2e58087023202f4015811b123624142be8195162a065c0c188d70166248208dc2d50af902ce1a8871d023a02cc2f340bd8afa060c0208af90446243a015c481017202f415d811b00ee00aa113c0170026241a0ddc09f0ae601aa07dc14901f505a6387826310b904b6126844905c1047e1398103883e1acc2fc40bf807a090400380bf0daa178411c85b2810f021c1778013002e06ac4604087810e040c58a81970afa060c206811f007e03ac2c985a90581047e58a819707e1040e0438119162a065c2be8183020610344b74103962a065c2be8183081a16d42ca8aad020604bc48e40f9807a118c0a485d70b46176c093811f09f1025629981ae810f172c2828119010e04b44b6857d162a07540c18197012a16ac08680f9051e25c207cc4810c2e256439c869f04b205a44ba80f90baa00d449741698932007204ac197012a25ca09dc25902d104b658a8197007606ec2da40878232021c3028962810f046404384810afa060c11b86170c0a287c01d8209044e09442e3812d0262043409d8a40846f18145214087962a065c01d8086842b01bc11b824b032a0852193c5970b4903ee07d805c818b08bc01a80c500150236046800a864707ac0ef432189e205fa041c10f010505b639c816d0e810c6e483816714650c56488816714990c4e434816711690c3e087800f0006064a183c12f0ec50c1601b82a48607011457543018226017217dc937002a22f217ac01503250bce09a82c285df1204176c1dd01d629dc1d442e98b36169c19d41d1890207420b3c14b02cd099e1338908818b069406242cb801e0b2a16bc9770e3e231a160c2c111910b560c1822281f703ec16142d382620b0a168c14b00b90b2e08781068453004c0978228848b052c12242c58222098a161c2690bfd0b06009812f025215b408142bd8c86007215cc1df0b3a097c12742b7869e) (ReplayFast.packedGroup 6 0x860498021035e077c28f805300e629844568a63022e03d45324073835e2ab403988b70e3e21b2039c03f01dd014e52788a5016607ba010c131035e03ac5568ad50aea014c45580b301c60082029c131035e2ab42ba80eb15aa00fc13f81c50042050445c4021955e1db40cb82948033024c100802107da15dc19f809702420bfc17383b5007a000c1f68297027a006407580530b5225c40f885fe80330fb414b8019082a04c416980eb04fe04d40d7807d0b52076431381270876051c05180730c661b4c2d784df038d0086100807b007a020403d803d004201d423e8091013a22b44b88307123d02760ee8a8d00a60a5c123825906460fac4c1409186160b0c4b44021804200f2029c05302c902060108a5712f20c8c5254021835e2ab409882d3004215d40a5808110f1008607585a9035e14cc556841502620b4c2ba8883110a1df443c81bb042603dc0e482eb02be061c0c28020811306bc1618aad05ad01ee0ac803d075608bc586807b01121c3c13188ca81130b0c12a812c80f706bc556813105a615d40b4407981f6064a03ac2ed014a21fa031c2b102c5017e4bc896912e21cec4984053807e00ec4b8404b81820832022c085045e2b7c080827504ee0b6c031404383ba01ac55d8a8d071100f61008004805b06940d8402984160a3a001c03b038100060008002804f00dc1454005800a009c0bd893c804f00140138119005a00fc014893705ea22f2013c005005200f449d823305820a4400280270e3224e201ec005056a2522014c005045e009c49c8adf00a5009e01380290b7e001408c802d037e22f2014c1ab004f009c002805e804f001449a8093004e250c0a580291276012c4a081e51512027445e4029800a24d401389430296252401f8005126a010c49f830103a621c2013c00512920b3408d893a800b05ec03a8005139a18140bd8005004e276403a80791399009e0bd800504a205ec03a8005139a26b401389d9059a27ac0a780290af21b3c11082ad04b209ac44889e90cce279a014c17b000a01d44e6802713b2012c002817b0051009e0bd800500ea27340ac889104c205ec00289ef135a009c0a189ea804f05ec0028075139a024c4d68149004e076c4704027846227a456f81b70602279a002c02700ea00144d4828d000a00ec03a89a9007a26ac0668088807b00144d9803d134e0c7c4d3822b11b100f600280751352090c46c800d03a6222a013c00502fa001403d89b6800b0aec177800480370e640134005800a006c022803d05be0b0c36d8193009a0c92022c9c9007a0bd4476401b800a0114048803d03a622540a4805d0326077c1bd801b0525024603d8004810b0acc2e6407b807a0502021c39900861862022c00500ea275c01e8172800b0114042807500f2274c4eb89b90076052418f82ed01d601ac116847d15aa2aec2a481c513aa16d40cb8179030600142a284a909be0c22022c075008a272c4f28149015a01ec4ef814903ba0bb40c5847d035a278a03dc22f15be05640db888f0602276a022c0790089012e166804b01ca0a6c1a4807b005e08443a64045811a01d401d809113a20114185807c8123053418582c280eb05ec0488075057626b203ac0a7007a032c05f809100ea269c05d89b507260d3c15e89b0817702fc04880cb014e00442888075134e00f4126839313620074205831d0722197418683470bce05c454680ba80eb01d40fe40cb817e029c1dd89b6814f02fc04880cb136a04ac05340898112064a065c1c3135502fe15d809182f6024405f89ad023207ac4ec40bf81e6032c0be89a7011202fa079c2ef0121032e0d58090814f269c01d80890e1502460bd8091019603cc05340cb831a26b2053c47d01d62b542d480a7067626aa053c0eb0b522b5401e8141067626da048c17b0122029c01482b7019500a601489ac814f093407c8283011a0044048817b014e26d40a48132814f0adc01d80a68197271c4fc89f5063e032c475413383be0174099865881f302440bd81ed01f2077c55382b7026d03e615b8011135a26f44ec80f90cb6078a09bc9bd13b204dc4f4409182f602444d681fd856e26d2048c011049a05ec0488283011a0534014812b13ea0bcc475412182420c44031402993d200a416140ad815a0b0a048c17b012207b64f689e3077627ea048c17b056e02420f1c9e7078627c20a6c2ad050902ee22a824e81230c8c4ec405f85820242028c14d0076077c0f180eb01760dec1a585a90526017c1bb851903da0142071c1c504fd01462c280e2805f2ad4028802e80af0e1c02b41b5825e06d20f8c12f08a5015e156805715f90116022829e822f097c08b41cd896a056a0e0c03f0e61015e19f8056802b005446e41bf926e007c49e8129128906c60e6888e8193039c06441a989c60d5403541a58026003c433418f8026003c43441358262083a096c12f125500be12b802f1569046e01f817281ab09a405ec03701a902ee17281dc81730d5c23f8500816f00fc0df40ad91be04d44ee40a9840e085c0ce80ac80a704ac4a34011849a014c141801105c1024604881928023158c00881c113861c6c4734011838200444de8395057e2382008c011038202dc05480b7017200cc57681be816f261c1a8811913761cec12989c90b9e2b5458a81970caa269a054c5cb077a02a405b83d48173))) (q (q (ReplayFast.packedGroup 6 0x6c00b8305054608cc03088c28037001c00a800100720fba00ac007000200544e68003139600744e985bf0035007609488dc803700fc4eb8399068a237200ac0070002005408a89ca802b00542e5400182320002008c87b045221a2005c5a70b2204bc05e84c51581000e11980610009000600380110036077453b806b06b2077c2f684970b3a005c00e8727006600ec01b805d0002000c187810d10ce002c2088191004600b41fc824b032e07cc0858145004e235c05480250ba5009e1a880b9011e133c0294023847e1c7412c85f911ad00763938057005d006e00386f10023001c00280110062008c23b801b011a118c1fc8195049607e40f98027005600740e5873f09f6143c0b6402b802205ec4ec89e3069e065c2318161028a07fc0c8813a804f092c0ca819f0aa2009c0a880d6803711dc008800507f206541258197038a07cc54381450056007427e81cb00820d040dc849d055e006c10c816c8057062429b88ed056a2382013c4630d2e0f7c0238656804700c40088005000e05ec01a89d9011a27840ef81dd063e17b427f898b0046010401589e30132223a011c9d913c20c7c27f898b0022118c002802301ce01440138751111d00d6003803102f600d40028011008200fc17a803c8083072c0cf81d1048100d60bd80428047010407380d9033e139c01a83c1039e008a021c53711d2238439688ec807b23a4475862911c100c6003803100de00f44ee80eb0b52092c0e281bd11bd00f601e803f05ea239201ec0eb047616a412581c5037a2382018c007006200f44ec89dd13c20e5c46f403d802200f44f489f30c521cb44fa823913ed00f611d81988063158c002402580ee0162003c119000e00640028031143e256401d802480630014010817b12b6001404382b512c1009607d8718800f158c00c8007004a0c1448140258c6a0092013c44b0141009601280310095009601282b5010e031a012c0871472241c097803d146e0094519814b09260e92012c0871472289401e8027120e0b14517812f008605540cb802502c1010e5128907025e00fc04f402382de008a01eca25010e28e40a18a33120e04bc1138087147211f4512803d15ee06040c1819703460784243821d146228bc0a286970036118c25982c9084e01a404d403d838a0352003c019000e158c08c89bd1372271c1a7805f008a010c01e888d03aa03b40cb802b049602d201ec9bb138e26f403889c1069e07540768197033a092c4e280e9137e016c01e40439376236c4de89b9138e0d3c4e48043073200dc0e28749006e194c0268048808b26ec46d8037138e261c0cd8045139201c44e081d501da15ac0d981a70496054c0fd89c50d2e01b44df404d809a1232022c399008a0aac0ab80f1021a179c11a82590ae2187410d402380b205442e940078032017c4dc8563137a04644dd80070226261c39d89c903a2072c0cf80590b7e054412484650471001e446823511b6017c4dc89bb000e261c38682b51391001e01b847d06a205d400380230bde065c3298181139207140848105034100e601f803880bf00444dc405d816e00fc01b80b31239016e086805a804f241c0138a30807300dc4874027854206bc0f280390c4e2a24013404b80961c6202bc5630005014e4678635124501465468714809700fc01b8904805b00fc0164045864e0aaa021c0d10082032406d83dd076900f639c83e50d3d0036161895a800f003400340198032021c01e402f807e00dc48d402d806e2482012c145043900661ff801880370f9c34b4019803600640498085004a0ab43c78afd03ce015c01784610422132a012c01b007a009401682010006010c1628255118a05cc4684043804225f40b388c8804b006c01e8025005b0804044812f04f6095449240258032006c01e8201045e2b7c042802103ba2a340258053004a0a5c123825907d6233c162897e804b000c01282c5118a0b7c468402592de0b7c4c0401b8032037c00c803d003600b4021820103ca1774001802507da0a5c02281670512246a022ca59064625ea021c04300a209e41f68297040207942ee8003008a04342fc805d02ce0a2446b405d934a0c8c4994051882a08bc586804300060114087805d02ce0494028885c80bb22bc1918880808b03ac56a82d104c61d9c466402d808a096406e401b807a006400d802d04f2022c0228314805b00f41d588a3027e2442012c025021e0c4a012c2d112f60094494401b803200f40168279008a0804045800300ba059c521801b14a5017648c890f0286245a022c22f15be0402016c019007a00b4022805d10ca059c453405d845e043c1688917161a04bc07f876112d50116022805d10ca08a443b405d821e098c02e8149118500b6031808502420fcc10680c30c320a5c0ef805f05be00b40c9405f83de22ec0b3886e80a7259c16288c280330c0c00c4021807601e200cc019007a014c0108a670222098c4934021807a0064029802114c20b1448f4021807a01ec00c802100a603ac56a807304aa2abc0cb8201045e261402f80c5015501ce01f814114d9014e039813101260b4c029811114d629a403a8337124901ce1698053022201d401f807280eb08044b74073828208044c04021803201ec01e802100e6299c45982b9149501ce0418053835e00040588aad04fe065c07e81c50529) (ReplayFast.packedGroup 5 0x285c097848100160734006402182f6003c50a822f15be16340ac81b714261c4c131401782f6007c00b8a00801b0804006401f82f6047a004c00900521c2a004c00f00122812007c00f004e00a4012400f8042024c015802d000e007c017800f00ce004c150806504ca1204005400f803e00b40038021003200ac23e8265001e004c0e98860803f05ec0168007004200640188a1301d6164c2e4889904da00cc16c8103003d00ce0bd8a17058e23d200fc17b004200640188a1301d6164c2e48899005a001c16c88f5003e01fa018c021005f0eac00c402d8c6a00340108019059a00ac09881e51512056c15288fa805700fc01d80070c6a0032010c24d0041009e0988379030615f4005816b002100960c9803711dd0086008830500420062011c0090015008601f83ef002e23ba00cc17b000228244d48019006e0084011401980320464487401991e2006446e811d0b95008e0008010804303ac2c981e5151202f415381c5030615ac0a0800a803f117c2ec8aad01c2071457b8183054d00761128006803713cc0d4400b936e0c1448040098902185c000857d030600a400489a7036a23ba004c0090a0a07542df80150232001c005857d03060a7447a801b09e602542a2401b890213bc09c801a801314142df8015023205dc003857d03060022005c5050b7e15f40c18119052e00040038177002a0026014800b134e23bc0eb812f003a16441c8855f00aa034c004400b805204640bb80070afa060c24081d5003a0e44277800909e6034c00f89ad11ea04bc2cc800a803f0c7c0918544803b00a414385d9155a00740eb88f5009e23ba00ec9ad009e269a00dc44508820bf4218400983aa033c0048ac4802f0804191800c802b26cc18288fc80230464003c01113fe26ac10080eb001a001c10440119356005c0bb870a801b00344a588bf023214dc4a7400d802205fc0064011819a253c00281df00220aa4439400d92aa2534006812b12a1004600681d312a1003645f8483015e0012003c01311e500060008007001a005c1188291032500360068007000200540088019010e077c2f6801b025e059c16282c312be25744b082cd02ba256200dc0190042230200ac001000e003418280110032021c48681df0bda0b64485814b04ce05741678904802300640088015025e04fc1618874802b218c16588c080230064008810f05b2098c122890a80230c14431400d8002001c006801f00320c6a006c01105b2007c00a801b025e0564006401b803e241c0458924802b007c1628019120d004616c801f0022043c0c7813f020e231a008c01f0021001e00082230009000600a8001000e)) (q (ReplayFast.packedGroup 2 0xfc004800b073200a4008801508ee092c0ca801309420c740f44011801e001c01f80090016005c396800c801f001c01f8305001a003c47c801103e9005e18288ee8027071400d800a8023001c1cc8022801b00440bd88f5001a11f4057400d82f623d4009803f143207dc0bd801f140223d400b80190042) (ReplayFast.packedGroup 0 0x4003800504020004001801c800f04640068007001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17306 : (runProg 6 (evenMask 217) (s17306,get4 s17306 0) p17306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h70 h74 h77 h82 h83 h85 h89 h103 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u39 := (R u103 Z1977 103)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s17306 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6420 u83 83),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1634 32),(R Z7590 u83 83),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u112 Z2480 112),Z3758⟩,⟨⟨Z404,Z6744,Z404,Z404⟩,Z1870,(R u113 (R u89 Z2937 89) 113),Z4175⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R Z6970 u70 70) u83 83),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R u112 Z2073 112),Z3206,Z5194⟩,⟨⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z7162,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,(R u112 Z2273 112),Z3454,(R Z5978 u83 83)⟩⟩,⟨⟨⟨Z160,Z6542,Z160,Z160⟩,⟨(R u96 Z1657 96),Z7734,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2651 u50 50) u51 51),Z3797⟩,⟨⟨Z544,Z6848,Z544,Z544⟩,Z1934,(R Z2997 u114 114),Z4619⟩,⟨⟨(R Z1040 u83 83),(R Z7013 u70 70),(R Z1040 u83 83),(R Z1040 u83 83)⟩,Z2157,Z3264,Z5480⟩,⟨⟨(R u89 Z1398 89),Z7360,(R u89 Z1398 89),(R u89 Z1398 89)⟩,(R Z2321 u13 13),Z3517,(R (R Z6050 u70 70) u83 83)⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z6612,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R Z1737 u50 50),Z7771,(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R (R Z2782 u114 114) u117 117),Z3847⟩,⟨⟨(R u77 Z652 77),(R Z6891 u70 70),(R u77 Z652 77),(R u77 Z652 77)⟩,(R u103 Z2004 103),Z3052,Z4746⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R Z7090 u82 82),(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,(R u74 Z2181 74),Z3326,Z5706⟩,⟨⟨(R u96 Z1457 96),(R Z7526 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2362 48),Z3632,(R Z6114 u82 82)⟩⟩,⟨⟨⟨(R u103 Z336 103),(R (R Z6718 u70 70) u83 83),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1832,Z7803,Z1832,Z1832⟩,Z2866,Z3877⟩,⟨⟨(R Z746 u13 13),(R (R Z6952 u70 70) u82 82),(R Z746 u13 13),(R Z746 u13 13)⟩,(R u103 Z2026 103),Z3121,Z4912⟩,⟨⟨(R u32 Z1216 32),Z7136,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2226,Z3382,Z5858⟩,⟨⟨(R u96 Z1549 96),(R Z7543 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 (R u103 Z2432 103) 112),Z3670,(R (R Z6350 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6432 u83 83),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1645 96),(R Z7598 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2484 112),Z3762⟩,⟨⟨(R u74 Z501 74),(R Z6766 u83 83),(R u74 Z501 74),(R u74 Z501 74)⟩,(R (R Z1894 u39 39) u53 53),Z2959,Z4307⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6995 u70 70),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R Z2105 u9 9),Z3211,Z5298⟩,⟨⟨(R (R Z1330 u10 10) u25 25),(R Z7311 u82 82),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R u112 Z2280 112),Z3465,Z6002⟩⟩,⟨⟨⟨Z187,Z6562,Z187,Z187⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7744,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2677 u114 114) u115 115),Z3813⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z6856,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1953,Z3009,Z4671⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z7018 u70 70),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,Z2164,(R u112 (R u96 Z3306 96) 112),Z5586⟩,⟨⟨(R u32 Z1420 32),(R (R Z7492 u82 82) u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u77 Z2331 77),Z3525,(R Z6070 u70 70)⟩⟩,⟨⟨⟨Z262,Z6634,Z262,Z262⟩,⟨(R (R Z1762 u66 66) u114 114),Z7775,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z2787,Z3853⟩,⟨⟨(R u77 (R Z665 u73 73) 77),(R Z6895 u70 70),(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,(R u103 Z2013 103),Z3075,Z4769⟩,⟨⟨(R u21 Z1160 21),(R Z7094 u82 82),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2192,Z3333,Z5784⟩,⟨⟨(R u89 (R u77 Z1498 77) 89),(R Z7530 u82 82),(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,(R u112 Z2377 112),Z3642,Z6138⟩⟩,⟨⟨⟨Z356,(R Z6724 u70 70),Z356,Z356⟩,⟨Z1846,Z7820,Z1846,Z1846⟩,Z2887,Z3975⟩,⟨⟨Z775,(R (R Z6956 u70 70) u82 82),Z775,Z775⟩,(R u48 Z2041 48),(R Z3152 u117 117),Z4957⟩,⟨⟨(R u96 Z1232 96),Z7140,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2235,Z3390,Z5864⟩,⟨⟨(R u96 Z1561 96),(R Z7547 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2457 48),Z3701,(R Z6370 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6442 u83 83),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1649 96),(R Z7605 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2518 113),Z3767⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z6799 u82 82),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u103 Z1901 103),(R (R Z2968 u50 50) u57 57),Z4455⟩,⟨⟨Z993,(R Z7002 u70 70),Z993,Z993⟩,Z2110,Z3248,Z5381⟩,⟨⟨(R u89 (R u74 Z1339 74) 89),(R Z7318 u82 82),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,Z2295,Z3495,Z6012⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6574,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7749,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2748,Z3825⟩,⟨⟨Z574,Z6863,Z574,Z574⟩,Z1962,Z3031,Z4716⟩,⟨⟨(R u21 Z1102 21),Z7063,(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2170,Z3318,Z5671⟩,⟨⟨(R u32 Z1432 32),(R (R Z7496 u82 82) u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u77 Z2340 77),Z3595,(R Z6084 u70 70)⟩⟩,⟨⟨⟨Z269,Z6664,Z269,Z269⟩,⟨(R (R Z1789 u3 3) u51 51),Z7783,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R (R Z2813 u39 39) u51 51) u53 53),Z3860⟩,⟨⟨(R u77 (R Z670 u73 73) 77),(R Z6900 u70 70),(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,(R u103 Z2017 103),Z3092,Z4807⟩,⟨⟨Z1184,(R Z7100 u83 83),Z1184,Z1184⟩,Z2204,Z3351,Z5807⟩,⟨⟨(R u89 Z1505 89),(R Z7535 u82 82),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2389 112),Z3653,Z6154⟩⟩,⟨⟨⟨Z366,(R Z6734 u82 82),Z366,Z366⟩,Z1852,(R u113 Z2921 113),Z4023⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6962 u70 70) u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2050 48),(R Z3157 u117 117),Z5056⟩,⟨⟨(R u96 Z1242 96),Z7147,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2240,Z3424,Z5870⟩,⟨⟨(R u32 Z1580 32),(R Z7556 u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2472 112),Z3708,(R Z6380 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6538,Z141,Z141⟩,⟨(R u96 Z1653 96),(R Z7616 u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2646,Z3774⟩,⟨⟨Z518,(R Z6811 u83 83),Z518,Z518⟩,Z1927,Z2988,Z4563⟩,⟨⟨Z1015,(R Z7008 u70 70),Z1015,Z1015⟩,(R Z2134 u73 73),Z3258,Z5422⟩,⟨⟨Z1378,Z7353,Z1378,Z1378⟩,Z2312,Z3501,(R Z6038 u70 70)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6602,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1723,Z7753,Z1723,Z1723⟩,(R (R Z2756 u50 50) u53 53),Z3829⟩,⟨⟨(R u74 Z593 74),Z6873,(R u74 Z593 74),(R u74 Z593 74)⟩,(R Z1973 u70 70),(R Z3047 u115 115),Z4733⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R Z7086 u82 82),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,(R u74 Z2177 74),Z3322,Z5697⟩,⟨⟨(R u96 Z1446 96),(R Z7522 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2349 48),Z3617,(R Z6096 u70 70)⟩⟩,⟨⟨⟨Z308,Z6704,Z308,Z308⟩,⟨Z1818,Z7799,Z1818,Z1818⟩,Z2841,Z3868⟩,⟨⟨(R u77 (R u74 Z703 74) 77),(R (R (R Z6946 u70 70) u82 82) u83 83),(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,(R u103 Z2022 103),Z3104,Z4900⟩,⟨⟨(R Z1199 u83 83),Z7129,(R Z1199 u83 83),(R Z1199 u83 83)⟩,Z2211,Z3359,Z5816⟩,⟨⟨(R u32 Z1523 32),(R Z7539 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2408 48),Z3661,Z6262⟩⟩,⟨⟨⟨Z398,Z6740,Z398,Z398⟩,Z1860,(R u113 Z2930 113),Z4043⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6966 u70 70) u83 83),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 (R u103 Z2065 103) 112),Z3181,Z5137⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z7153,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u48 Z2254 48),Z3434,Z5934⟩,⟨⟨(R u96 Z1602 96),(R Z7564 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2476 112),Z3735,(R Z6409 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6422 u83 83),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 Z1636 32),(R Z7591 u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2481 112),Z3759⟩,⟨⟨(R Z405 u70 70),Z6745,(R Z405 u70 70),(R Z405 u70 70)⟩,Z1871,(R u113 (R u89 Z2939 89) 113),Z4176⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6992 u70 70),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R u112 Z2074 112),Z3207,Z5204⟩,⟨⟨Z1307,Z7165,Z1307,Z1307⟩,(R u112 Z2274 112),Z3456,(R Z5980 u83 83)⟩⟩,⟨⟨⟨Z161,Z6543,Z161,Z161⟩,⟨(R u96 Z1658 96),Z7737,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2652 u50 50) u51 51),Z3799⟩,⟨⟨Z545,Z6849,Z545,Z545⟩,Z1943,Z2999,Z4659⟩,⟨⟨(R Z1041 u82 82),(R Z7014 u70 70),(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R Z2158 u10 10),(R u48 (R u32 Z3280 32) 48),Z5505⟩,⟨⟨(R u89 Z1399 89),Z7361,(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2327,Z3519,(R Z6062 u70 70)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6616,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1749,Z7772,Z1749,Z1749⟩,(R (R Z2783 u114 114) u117 117),Z3848⟩,⟨⟨(R u77 Z653 77),(R Z6892 u70 70),(R u77 Z653 77),(R u77 Z653 77)⟩,(R u103 Z2006 103),Z3054,Z4751⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R Z7091 u82 82),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,(R u74 Z2182 74),Z3327,Z5707⟩,⟨⟨(R u96 Z1458 96),(R Z7527 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2364 48),Z3635,(R Z6118 u83 83)⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z6721 u70 70),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1839,Z7809,Z1839,Z1839⟩,Z2867,Z3878⟩,⟨⟨(R Z747 u13 13),(R (R Z6953 u70 70) u82 82),(R Z747 u13 13),(R Z747 u13 13)⟩,(R u103 Z2027 103),(R (R Z3130 u53 53) u57 57),Z4921⟩,⟨⟨(R u32 Z1218 32),Z7137,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2229,Z3384,Z5859⟩,⟨⟨(R u96 Z1556 96),(R Z7544 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2433 112),Z3675,(R (R Z6352 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R Z6434 u83 83),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u96 Z1646 96),(R Z7599 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2485 112),Z3763⟩,⟨⟨(R u74 Z504 74),(R (R Z6793 u82 82) u83 83),(R u74 Z504 74),(R u74 Z504 74)⟩,(R Z1896 u53 53),Z2962,Z4383⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6997 u70 70),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R (R Z2107 u9 9) u57 57),Z3222,Z5309⟩,⟨⟨(R Z1333 u10 10),(R Z7312 u82 82),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 Z2285 112),Z3467,Z6004⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6564,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7746,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2678 u114 114) u115 115),Z3820⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z6857,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1955,(R (R Z3021 u51 51) u57 57),Z4707⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z7022 u70 70),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,(R u74 Z2166 74),(R u112 (R u96 Z3309 96) 112),Z5597⟩,⟨⟨(R u32 Z1424 32),(R (R Z7493 u82 82) u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2333,Z3564,(R Z6072 u70 70)⟩⟩,⟨⟨⟨Z263,Z6636,Z263,Z263⟩,⟨(R (R Z1763 u66 66) u114 114),Z7777,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z2796,Z3854⟩,⟨⟨(R u77 (R Z666 u73 73) 77),(R Z6896 u70 70),(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,(R u103 Z2014 103),Z3077,Z4775⟩,⟨⟨(R u21 Z1161 21),(R Z7097 u83 83),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2200,Z3335,Z5785⟩,⟨⟨(R u89 Z1499 89),(R Z7531 u82 82),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2385 112),Z3644,Z6142⟩⟩,⟨⟨⟨Z357,(R Z6725 u70 70),Z357,Z357⟩,⟨Z1847,Z7822,Z1847,Z1847⟩,Z2888,Z3987⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6957 u70 70) u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2044 48),(R Z3153 u117 117),Z5001⟩,⟨⟨(R u96 Z1235 96),Z7141,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2236,Z3394,Z5865⟩,⟨⟨(R u32 Z1574 32),(R Z7548 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2461 48),Z3703,(R Z6372 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6534,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1650 96),(R Z7612 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z3769⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z6802 u82 82),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u103 Z1912 103),(R (R Z2970 u50 50) u57 57),Z4463⟩,⟨⟨Z999,(R Z7003 u70 70),Z999,Z999⟩,Z2115,Z3250,Z5413⟩,⟨⟨(R u89 Z1340 89),(R Z7319 u82 82),(R u89 Z1340 89),(R u89 Z1340 89)⟩,Z2300,Z3496,Z6020⟩⟩,⟨⟨⟨Z194,Z6584,Z194,Z194⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7750,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2749,Z3826⟩,⟨⟨(R Z588 u10 10),Z6864,(R Z588 u10 10),(R Z588 u10 10)⟩,Z1967,Z3032,Z4720⟩,⟨⟨(R u21 Z1104 21),Z7064,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u74 Z2171 74),Z3319,Z5679⟩,⟨⟨(R u96 Z1440 96),(R (R Z7498 u82 82) u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u77 Z2341 77),Z3613,(R Z6086 u70 70)⟩⟩,⟨⟨⟨Z270,Z6672,Z270,Z270⟩,⟨(R (R (R Z1791 u3 3) u39 39) u51 51),Z7793,(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R (R Z1791 u3 3) u39 39) u51 51)⟩,(R u103 Z2821 103),Z3861⟩,⟨⟨Z671,(R (R Z6919 u70 70) u83 83),Z671,Z671⟩,(R u103 Z2019 103),Z3099,Z4808⟩,⟨⟨Z1194,(R Z7101 u83 83),Z1194,Z1194⟩,Z2205,Z3352,Z5811⟩,⟨⟨(R u77 Z1508 77),(R Z7536 u82 82),(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u112 Z2390 112),Z3654,Z6160⟩⟩,⟨⟨⟨Z378,(R Z6735 u83 83),Z378,Z378⟩,Z1854,(R u113 Z2924 113),Z4027⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6963 u70 70) u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 (R u103 Z2058 103) 112),Z3158,Z5057⟩,⟨⟨(R u96 Z1244 96),Z7148,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2242,Z3427,Z5871⟩,⟨⟨(R u96 Z1599 96),(R Z7558 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2473 112),Z3710,(R Z6384 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z153,Z6539,Z153,Z153⟩,⟨(R u96 Z1654 96),(R Z7619 u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2647,Z3793⟩,⟨⟨Z519,(R Z6812 u83 83),Z519,Z519⟩,Z1930,(R Z2993 u114 114),Z4583⟩,⟨⟨Z1034,(R Z7009 u70 70),Z1034,Z1034⟩,(R Z2135 u73 73),Z3260,Z5453⟩,⟨⟨Z1380,Z7354,Z1380,Z1380⟩,(R Z2317 u13 13),Z3505,(R Z6040 u70 70)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z6603,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1727,Z7755,Z1727,Z1727⟩,(R (R Z2757 u50 50) u53 53),Z3830⟩,⟨⟨(R u74 Z605 74),Z6880,(R u74 Z605 74),(R u74 Z605 74)⟩,(R Z1974 u70 70),(R Z3049 u115 115),Z4735⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7087 u82 82),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u74 Z2178 74),Z3323,Z5701⟩,⟨⟨(R u96 Z1450 96),(R Z7523 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2359 48),Z3618,(R Z6098 u70 70)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u39 39),Z6708,(R (R Z322 u3 3) u39 39),(R (R Z322 u3 3) u39 39)⟩,⟨Z1821,Z7800,Z1821,Z1821⟩,Z2862,Z3870⟩,⟨⟨(R u77 (R u74 Z704 74) 77),(R (R Z6949 u70 70) u82 82),(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,(R u103 Z2023 103),Z3105,Z4903⟩,⟨⟨Z1201,Z7130,Z1201,Z1201⟩,Z2217,Z3373,Z5849⟩,⟨⟨(R u32 Z1532 32),(R Z7540 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2428 112),Z3663,Z6272⟩⟩,⟨⟨⟨(R Z400 u70 70),Z6741,(R Z400 u70 70),(R Z400 u70 70)⟩,Z1865,(R u113 Z2933 113),Z4044⟩,⟨⟨Z895,(R (R Z6967 u70 70) u83 83),Z895,Z895⟩,(R u112 Z2067 112),Z3184,Z5189⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),Z7154,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,(R u48 Z2259 48),Z3436,(R Z5956 u70 70)⟩,⟨⟨(R u96 Z1605 96),(R Z7566 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2477 112),Z3737,(R Z6412 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6426 u83 83),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1642 32),(R Z7592 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2482 112),Z3760⟩,⟨⟨(R u74 Z497 74),Z6747,(R u74 Z497 74),(R u74 Z497 74)⟩,Z1880,Z2946,Z4191⟩,⟨⟨Z941,(R Z6993 u70 70),Z941,Z941⟩,Z2083,Z3208,Z5207⟩,⟨⟨Z1322,Z7166,Z1322,Z1322⟩,(R u112 Z2275 112),Z3460,Z5992⟩⟩,⟨⟨⟨(R Z164 u3 3),Z6552,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1659,Z7741,Z1659,Z1659⟩,(R (R Z2675 u114 114) u115 115),Z3800⟩,⟨⟨Z548,Z6851,Z548,Z548⟩,Z1945,Z3005,Z4663⟩,⟨⟨(R u21 Z1045 21),(R Z7016 u70 70),(R u21 Z1045 21),(R u21 Z1045 21)⟩,(R Z2159 u10 10),(R u48 (R u32 Z3284 32) 48),Z5508⟩,⟨⟨(R u89 Z1402 89),Z7373,(R u89 Z1402 89),(R u89 Z1402 89)⟩,(R u77 Z2328 77),Z3521,(R Z6064 u70 70)⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z6620,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R Z1759 u114 114),Z7773,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R (R Z2785 u114 114) u117 117),Z3850⟩,⟨⟨(R u77 Z658 77),(R Z6893 u70 70),(R u77 Z658 77),(R u77 Z658 77)⟩,(R u103 Z2009 103),Z3060,Z4762⟩,⟨⟨Z1148,(R Z7092 u82 82),Z1148,Z1148⟩,Z2183,Z3328,Z5748⟩,⟨⟨Z1466,(R Z7528 u82 82),Z1466,Z1466⟩,(R u112 Z2375 112),Z3639,Z6130⟩⟩,⟨⟨⟨Z353,(R Z6722 u70 70),Z353,Z353⟩,⟨Z1843,Z7810,Z1843,Z1843⟩,Z2870,Z3880⟩,⟨⟨Z749,(R (R Z6954 u70 70) u82 82),Z749,Z749⟩,(R u103 Z2029 103),Z3141,Z4937⟩,⟨⟨(R u32 Z1219 32),Z7138,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2230,Z3385,Z5862⟩,⟨⟨(R u96 Z1558 96),(R Z7545 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2434 112),Z3697,(R Z6362 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6437 u83 83),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1647 96),(R Z7600 u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2487 112),Z3764⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z6796 u82 82),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R (R Z1897 u39 39) u53 53),Z2965,Z4403⟩,⟨⟨Z989,(R Z7000 u70 70),Z989,Z989⟩,(R (R Z2108 u9 9) u57 57),Z3223,Z5312⟩,⟨⟨(R u89 (R u74 Z1336 74) 89),(R Z7314 u82 82),(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,(R u112 Z2286 112),Z3488,Z6006⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6568,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7747,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2679 u115 115),Z3821⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6858,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1956,(R (R Z3023 u51 51) u57 57),Z4711⟩,⟨⟨Z1095,(R Z7023 u70 70),Z1095,Z1095⟩,Z2167,(R u112 (R u96 Z3310 96) 112),Z5649⟩,⟨⟨(R u32 Z1426 32),(R (R Z7494 u82 82) u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u77 Z2334 77),Z3566,(R Z6074 u70 70)⟩⟩,⟨⟨⟨Z266,Z6648,Z266,Z266⟩,⟨Z1765,Z7778,Z1765,Z1765⟩,(R (R (R Z2808 u39 39) u51 51) u53 53),Z3855⟩,⟨⟨(R u77 (R Z667 u73 73) 77),(R Z6897 u70 70),(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,(R u103 Z2015 103),Z3078,Z4801⟩,⟨⟨(R u21 Z1164 21),(R Z7098 u83 83),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2201,Z3337,Z5788⟩,⟨⟨(R u77 Z1502 77),(R Z7532 u82 82),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u112 Z2386 112),Z3649,Z6148⟩⟩,⟨⟨⟨Z359,(R Z6726 u70 70),Z359,Z359⟩,⟨Z1848,Z7836,Z1848,Z1848⟩,Z2891,Z4011⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6958 u70 70) u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2047 48),(R Z3155 u117 117),Z5042⟩,⟨⟨(R u96 Z1238 96),Z7145,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2237,Z3397,Z5868⟩,⟨⟨(R u32 Z1575 32),(R Z7550 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2465 48),Z3704,(R Z6374 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1651 96),(R Z7613 u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2628,Z3771⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6805 u82 82),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,(R Z1922 u117 117),(R (R Z2971 u50 50) u57 57),Z4511⟩,⟨⟨Z1004,(R Z7004 u70 70),Z1004,Z1004⟩,(R Z2131 u73 73),Z3252,Z5414⟩,⟨⟨(R u89 (R u74 Z1343 74) 89),(R Z7322 u83 83),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,Z2306,Z3498,Z6024⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6600,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7751,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2750,Z3827⟩,⟨⟨Z590,Z6865,Z590,Z590⟩,Z1971,Z3044,Z4723⟩,⟨⟨(R u21 Z1105 21),(R (R Z7082 u82 82) u83 83),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u74 Z2172 74),Z3320,Z5692⟩,⟨⟨(R u96 Z1444 96),(R (R Z7499 u82 82) u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2342,Z3614,(R Z6092 u70 70)⟩⟩,⟨⟨⟨Z272,Z6680,Z272,Z272⟩,⟨(R u103 Z1796 103),Z7797,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2835 u115 115) u117 117),Z3863⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R Z6922 u70 70),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,(R u103 Z2020 103),Z3101,Z4848⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7105 u83 83),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2208,Z3353,Z5813⟩,⟨⟨(R u89 (R u77 Z1511 77) 89),(R Z7537 u82 82),(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,(R u48 Z2402 48),Z3656,Z6166⟩⟩,⟨⟨⟨Z379,Z6738,Z379,Z379⟩,Z1856,(R u113 Z2927 113),Z4031⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6964 u70 70) u83 83),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 (R u103 Z2061 103) 112),Z3163,Z5058⟩,⟨⟨(R u89 Z1281 89),Z7149,(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u48 Z2243 48),Z3432,Z5872⟩,⟨⟨(R u96 Z1600 96),(R Z7559 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2474 112),Z3716,(R Z6386 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z158,Z6540,Z158,Z158⟩,⟨(R u96 Z1655 96),(R Z7627 u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2648,Z3794⟩,⟨⟨Z522,Z6840,Z522,Z522⟩,Z1931,(R Z2994 u114 114),Z4587⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z7010 u70 70),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,Z2136,Z3261,Z5477⟩,⟨⟨(R u89 Z1389 89),Z7355,(R u89 Z1389 89),(R u89 Z1389 89)⟩,(R Z2318 u13 13),Z3506,(R (R Z6046 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6604,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1735 u50 50),Z7769,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R (R Z2759 u50 50) u53 53),Z3831⟩,⟨⟨Z616,(R (R Z6887 u70 70) u82 82),Z616,Z616⟩,(R Z1975 u70 70),(R Z3050 u115 115),Z4736⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R Z7088 u82 82),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,Z2179,Z3324,Z5703⟩,⟨⟨(R u96 Z1451 96),(R Z7524 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2360 48),Z3619,(R Z6100 u70 70)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u39 39),(R Z6713 u70 70),(R (R Z323 u3 3) u39 39),(R (R Z323 u3 3) u39 39)⟩,⟨Z1822,Z7801,Z1822,Z1822⟩,Z2864,Z3874⟩,⟨⟨Z741,(R (R Z6950 u70 70) u82 82),Z741,Z741⟩,(R u103 Z2024 103),Z3108,Z4905⟩,⟨⟨(R u32 Z1206 32),Z7131,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2223,Z3375,Z5852⟩,⟨⟨(R u32 Z1533 32),(R Z7541 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 (R u103 Z2429 103) 112),Z3665,Z6284⟩⟩,⟨⟨⟨(R Z401 u70 70),Z6742,(R Z401 u70 70),(R Z401 u70 70)⟩,Z1866,(R u113 (R u89 Z2934 89) 113),Z4047⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6968 u70 70) u83 83),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R u112 Z2070 112),Z3189,Z5192⟩,⟨⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z7159,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,(R u48 Z2261 48),Z3437,Z5957⟩,⟨⟨(R u32 Z1628 32),(R Z7588 u83 83),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2478 112),Z3741,(R Z6414 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R Z6428 u83 83),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1644 96),(R Z7593 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2483 112),Z3761⟩,⟨⟨(R u74 Z498 74),(R Z6765 u82 82),(R u74 Z498 74),(R u74 Z498 74)⟩,(R Z1893 u39 39),Z2958,Z4299⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6994 u70 70),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2084,Z3210,Z5213⟩,⟨⟨Z1325,(R Z7310 u82 82),Z1325,Z1325⟩,(R u112 Z2279 112),Z3462,Z6000⟩⟩,⟨⟨⟨Z186,Z6554,Z186,Z186⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7743,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2676 u114 114) u115 115),Z3810⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z6852,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1951,Z3006,Z4667⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z7017 u70 70),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,(R Z2162 u10 10),(R u112 (R u96 Z3300 96) 112),Z5531⟩,⟨⟨(R Z1411 u83 83),(R (R Z7491 u82 82) u83 83),(R Z1411 u83 83),(R Z1411 u83 83)⟩,(R u77 Z2330 77),Z3524,(R Z6066 u70 70)⟩⟩,⟨⟨⟨Z261,Z6624,Z261,Z261⟩,⟨(R (R Z1761 u66 66) u114 114),Z7774,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R Z2786 u114 114),Z3852⟩,⟨⟨(R u77 Z664 77),(R Z6894 u70 70),(R u77 Z664 77),(R u77 Z664 77)⟩,(R u103 Z2010 103),Z3067,Z4768⟩,⟨⟨(R u21 Z1159 21),(R Z7093 u82 82),(R u21 Z1159 21),(R u21 Z1159 21)⟩,Z2189,Z3331,Z5749⟩,⟨⟨(R (R Z1489 u13 13) u25 25),(R Z7529 u82 82),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,(R u112 Z2376 112),Z3641,Z6134⟩⟩,⟨⟨⟨Z354,(R Z6723 u70 70),Z354,Z354⟩,⟨Z1845,Z7818,Z1845,Z1845⟩,Z2878,Z3881⟩,⟨⟨(R u77 Z761 77),(R (R Z6955 u70 70) u82 82),(R u77 Z761 77),(R u77 Z761 77)⟩,Z2030,Z3147,Z4938⟩,⟨⟨(R u32 Z1221 32),Z7139,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2232,Z3388,Z5863⟩,⟨⟨(R u96 Z1560 96),(R Z7546 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 (R u103 Z2435 103) 112),Z3699,(R Z6368 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6440 u83 83),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1648 96),(R Z7601 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z3765⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6798 u82 82),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u103 Z1899 103),(R (R Z2967 u50 50) u57 57),Z4407⟩,⟨⟨Z992,(R Z7001 u70 70),Z992,Z992⟩,(R (R Z2109 u9 9) u57 57),Z3235,Z5362⟩,⟨⟨(R u89 Z1337 89),(R Z7316 u82 82),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u112 Z2287 112),Z3491,Z6008⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6572,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7748,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2734,Z3823⟩,⟨⟨Z565,Z6859,Z565,Z565⟩,Z1958,(R (R Z3025 u51 51) u57 57),Z4715⟩,⟨⟨(R u21 Z1101 21),Z7060,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u74 Z2169 74),Z3317,Z5652⟩,⟨⟨(R u32 Z1431 32),(R (R Z7495 u82 82) u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u77 Z2339 77),Z3589,(R Z6076 u70 70)⟩⟩,⟨⟨⟨Z267,Z6656,Z267,Z267⟩,⟨(R (R (R Z1788 u3 3) u39 39) u51 51),Z7782,(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z1788 u3 3) u39 39) u51 51)⟩,(R (R (R Z2810 u39 39) u51 51) u53 53),Z3859⟩,⟨⟨(R u77 (R Z669 u73 73) 77),(R Z6899 u70 70),(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,(R u103 Z2016 103),Z3080,Z4804⟩,⟨⟨Z1167,(R Z7099 u83 83),Z1167,Z1167⟩,Z2203,Z3339,Z5803⟩,⟨⟨(R u89 (R u77 Z1504 77) 89),(R Z7534 u82 82),(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,(R u112 Z2388 112),Z3651,Z6152⟩⟩,⟨⟨⟨Z360,(R Z6730 u70 70),Z360,Z360⟩,Z1851,Z2892,Z4015⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6961 u70 70) u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2048 48),(R Z3156 u117 117),Z5053⟩,⟨⟨(R u96 Z1241 96),Z7146,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2238,Z3422,Z5869⟩,⟨⟨(R u32 Z1578 32),(R Z7551 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2471 48),Z3706,(R Z6378 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6537,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1652 96),(R Z7614 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2645,Z3773⟩,⟨⟨Z512,(R Z6808 u83 83),Z512,Z512⟩,Z1924,Z2982,Z4512⟩,⟨⟨Z1005,(R Z7005 u70 70),Z1005,Z1005⟩,(R Z2133 u73 73),Z3253,Z5417⟩,⟨⟨Z1360,(R Z7326 u83 83),Z1360,Z1360⟩,Z2309,Z3500,(R Z6030 u70 70)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z6601,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1712,Z7752,Z1712,Z1712⟩,Z2754,Z3828⟩,⟨⟨(R Z591 u10 10),Z6869,(R Z591 u10 10),(R Z591 u10 10)⟩,(R Z1972 u70 70),(R Z3046 u115 115),Z4732⟩,⟨⟨Z1114,(R Z7085 u82 82),Z1114,Z1114⟩,Z2176,Z3321,Z5693⟩,⟨⟨(R u96 Z1445 96),(R (R Z7500 u82 82) u83 83),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2348,Z3615,(R Z6094 u70 70)⟩⟩,⟨⟨⟨Z300,Z6684,Z300,Z300⟩,⟨(R (R Z1815 u67 67) u115 115),Z7798,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2840,Z3866⟩,⟨⟨(R Z697 u10 10),(R Z6924 u70 70),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u103 Z2021 103),Z3103,Z4870⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z7128,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2209,Z3357,Z5814⟩,⟨⟨(R u32 Z1520 32),(R Z7538 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2405 48),Z3658,(R Z6238 u82 82)⟩⟩,⟨⟨⟨Z385,Z6739,Z385,Z385⟩,Z1858,(R u113 (R u89 Z2928 89) 113),Z4035⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6965 u70 70) u83 83),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 (R u103 Z2064 103) 112),Z3179,Z5064⟩,⟨⟨(R u89 Z1287 89),Z7152,(R u89 Z1287 89),(R u89 Z1287 89)⟩,(R u48 Z2248 48),Z3433,Z5930⟩,⟨⟨(R u96 Z1601 96),(R Z7560 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2475 112),Z3733,(R Z6388 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z159,Z6541,Z159,Z159⟩,⟨(R u96 Z1656 96),Z7733,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2649 u50 50) u51 51),Z3795⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6841,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1932,(R Z2996 u114 114),Z4607⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z7011 u70 70),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,Z2144,Z3262,Z5478⟩,⟨⟨(R u89 Z1390 89),Z7358,(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R Z2319 u13 13),Z3510,(R (R Z6048 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z6608,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R Z1736 u50 50),Z7770,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R (R Z2781 u114 114) u117 117),Z3842⟩,⟨⟨(R u77 Z646 77),(R (R Z6888 u70 70) u83 83),(R u77 Z646 77),(R u77 Z646 77)⟩,(R Z1976 u70 70),(R Z3051 u115 115),Z4742⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z7089 u82 82),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R u74 Z2180 74),Z3325,Z5704⟩,⟨⟨(R u96 Z1452 96),(R Z7525 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2361 48),Z3620,Z6106⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u39 39),(R (R Z6717 u70 70) u82 82),(R (R Z326 u3 3) u39 39),(R (R Z326 u3 3) u39 39)⟩,⟨Z1828,Z7802,Z1828,Z1828⟩,Z2865,Z3875⟩,⟨⟨Z742,(R (R Z6951 u70 70) u82 82),Z742,Z742⟩,(R u103 Z2025 103),Z3115,Z4906⟩,⟨⟨(R u32 Z1210 32),Z7133,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2224,Z3378,Z5853⟩,⟨⟨(R u32 Z1535 32),(R Z7542 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2430 112),Z3668,Z6288⟩⟩,⟨⟨⟨(R Z403 u70 70),Z6743,(R Z403 u70 70),(R Z403 u70 70)⟩,Z1869,(R u113 Z2936 113),Z4119⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z6969 u70 70) u83 83),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R u112 Z2071 112),Z3205,Z5193⟩,⟨⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z7161,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,(R u112 Z2269 112),Z3452,(R Z5974 u82 82)⟩,⟨⟨(R u32 Z1629 32),(R Z7589 u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2479 112),Z3756,(R Z6418 u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17306 ok17306)
