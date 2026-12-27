import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s39677 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3457393) (lf 909811794372542490) (lf 548875)) (node (lf 128104984289447) (lf 7527082313574408159256) (lf 128104984289447) (lf 128104984289447)) (node (lf 50033081294923) (lf 141302814277665) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792478765) (lf 74774576201736) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95118293049477) (lf 756690503801831452) (lf 107763280150566) (lf 95118293049477)) (node (lf 20535787572) (lf 7379454321087469649950) (lf 20535787572) (lf 20535787572)) (node (lf 7583965257) (lf 1107974028549603342) (lf 7583965257) (lf 7583965257)) (node (lf 69827243499579) (lf 882782500563746828) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1252030385236410391) (lf 837768491234181172) (lf 13288439878) (lf 1252030385236410391)) (node (lf 8389107757) (lf 9298239969427482083368) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 1125991174495322145) (lf 14564384969) (lf 14564384969)) (node (lf 3260681) (lf 9224119712466432475150) (lf 3260681) (lf 3260681))) (node (node (lf 122606218076303) (lf 6198808649475800924176) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111478853765) (lf 9371900852629469298742) (lf 117111478853765) (lf 117111478853765)) (node (lf 106390194915959185433296928) (lf 630578721870413832) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375425) (lf 107759387836438) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3473785) (lf 137449289236506) (lf 11208351879)) (node (lf 12483674284) (lf 7527172385566955733016) (lf 12483674284) (lf 12483674284)) (node (lf 14631420107) (lf 1157552656710696968) (lf 14631420107) (lf 14631420107)) (node (lf 1153054011328954544) (lf 9076437672385918910476) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 43433863667727) (lf 756691603313459230) (lf 1044926380263669798) (lf 43433863667727)) (node (lf 7986421815) (lf 9297978755151535980574) (lf 7986421815) (lf 7986421815)) (node (lf 14698586259) (lf 17247928342) (lf 14698586259) (lf 14698586259)) (node (lf 68727732019293) (lf 1044912087149379596) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 32437673631771) (lf 954865381221621818) (lf 111058459918410) (lf 32437673631771)) (node (lf 4228309039) (lf 9298113870836938735660) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139083) (lf 909835987185123398) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195157) (lf 111060204470286) (lf 3195157) (lf 3195157))) (node (node (lf 1315079681447624741) (lf 7379508356586416799760) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762757849154) (lf 9298140900131284402234) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 876611) (lf 9126985736) (lf 876611) (lf 876611)) (node (lf 3342663) (lf 1126010965704917014) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110512261111943) (lf 702640711203520528) (lf 107763145932836) (lf 110512261111943)) (node (lf 846773498580074636) (lf 6198817663272125448220) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 747686058225090572) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826975031351) (lf 7305604284502109274124) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 927837190414786694) (lf 810740296400142376) (lf 891820485607211076) (lf 927837190414786694)) (node (lf 8120639543) (lf 9372080983420424912926) (lf 8120639543) (lf 8120639543)) (node (lf 7852499029) (lf 88521021751322) (lf 7852499029) (lf 7852499029)) (node (lf 9445881521099733975230) (lf 1044913185855029262) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 102815008776339) (lf 1135019264605519939) (lf 16778215532) (lf 102815008776339)) (node (lf 516145) (lf 9372080992216517935150) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 13557309514) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 1125977980356427790) (lf 3277083) (lf 3277083))) (node (node (lf 1368103) (lf 9371873810140984098832) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 8855419052257054507084) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108013067185733798) (lf 7305649318299359805448) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3457359) (lf 7305649328194964455450) (lf 3457359) (lf 3457359)))) (node (node (node (lf 5033287691) (lf 774702703288090648) (lf 9224281854147646013476) (lf 5033287691)) (node (lf 7583703081) (lf 7379517370382741323804) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 141296773808142) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440393833) (lf 9076536751577721241612) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7674566190327676371080) (lf 954857684640227372) (lf 13154287684) (lf 7674566190327676371080)) (node (lf 9150418326558640242840) (lf 8855256902879259574312) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804250415303) (lf 141298250973220) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 9224065669270903930894) (lf 3227907) (lf 3227907))) (node (node (lf 846764701413228684) (lf 1080983764853276739) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2105505) (lf 9298113875234985246772) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 135250735710316) (lf 8523604055) (lf 8523604055)) (node (lf 3309863) (lf 1044925280483049494) (lf 3309863) (lf 3309863))) (node (node (lf 1035923583082487942) (lf 7600770210677578252312) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 119310502125705) (lf 9372026966613175435342) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803241) (lf 882780301540491272) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195235) (lf 7305793443383040573466) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 9224281848650087874586) (lf 1204359)) (node (lf 97318121808009) (lf 8855247886883911794712) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829040082955) (lf 725157614459142152) (lf 58829040082955) (lf 58829040082955)) (node (lf 62129722466349) (lf 137448081276936) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 774704907479523460) (lf 819740898585133084) (lf 7453376409769309945894) (lf 774704907479523460)) (node (lf 434213) (lf 6715398556030482104350) (lf 434213) (lf 434213)) (node (lf 14027448521) (lf 141298250317846) (lf 14027448521) (lf 14027448521)) (node (lf 13946306040904549089338) (lf 891789699281633292) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1253401) (lf 1080962874132160564) (lf 13288505414) (lf 1253401)) (node (lf 12685107357) (lf 9372080988917983051816) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 909834887673495620) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 882783599538503694) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104910) (lf 6641539514444890226704) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840311429) (lf 9298140897932261146678) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105567) (lf 6051171642093026263048) (lf 2105567) (lf 2105567)) (node (lf 3522881) (lf 1126007667169984534) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3219847) (lf 7231871364596804927524) (lf 1122313)) (node (lf 1523886) (lf 7600977376260437671960) (lf 1523886) (lf 1523886)) (node (lf 59928551710789) (lf 17248092168) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867093) (lf 747674506507763724) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9961593105864873598986) (lf 837756396606275614) (lf 9224416963235979001894) (lf 9961593105864873598986)) (node (lf 7986405415) (lf 9297996769550045495326) (lf 7986405415) (lf 7986405415)) (node (lf 16309215379) (lf 738678859909857306) (lf 16309215379) (lf 16309215379)) (node (lf 140754468946108) (lf 1107962482066817036) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 50031738724379) (lf 1116994970222878778) (lf 137452510462026) (lf 50031738724379)) (node (lf 8523341871) (lf 9298276000423524368428) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 1157552660871446598) (lf 138003676356811) (lf 138003676356811)) (node (lf 3162391) (lf 1044913186124136462) (lf 3162391) (lf 3162391))) (node (node (lf 99517413531813) (lf 9150404794865009737744) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 9298077857433082495048) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 6125012661583527231496) (lf 1990887) (lf 1990887)) (node (lf 3490121) (lf 1108013059601661974) (lf 3490121) (lf 3490121)))) (node (node (node (lf 110512261177481) (lf 810727102260609040) (lf 7453376408669798318116) (lf 110512261177481)) (node (lf 11879702671) (lf 7895918118056491204636) (lf 11879702671) (lf 11879702671)) (node (lf 990906280989769868) (lf 909815644810723340) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140204444672215) (lf 84671790792716) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9346855575561) (lf 954855485616971816) (lf 8560199085085080240196) (lf 9346855575561)) (node (lf 8120639529) (lf 9150368779262130241576) (lf 8120639529) (lf 8120639529)) (node (lf 14832804037) (lf 747687708901818404) (lf 14832804037) (lf 14832804037)) (node (lf 1056895) (lf 1107963581577740302) (lf 1056895) (lf 1056895))) (node (node (lf 837756402579759250) (lf 1135020364117164099) (lf 16778215540) (lf 837756402579759250)) (node (lf 1564849) (lf 7822257255745224917044) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 1126010968322555978) (lf 16980353243) (lf 16980353243)) (node (lf 3359007) (lf 882790193923571734) (lf 3359007) (lf 3359007))) (node (node (lf 161631833489447) (lf 6198808653873847435288) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259970569) (lf 9372026965513663807564) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 7231871349203642138632) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424599) (lf 90170288537626) (lf 3424599) (lf 3424599)))) (node (node (node (lf 42333143932939) (lf 837753098071392280) (lf 11006738468) (lf 42333143932939)) (node (lf 11879702673) (lf 8043618171436002656284) (lf 11879702673) (lf 11879702673)) (node (lf 8191291231262545068174) (lf 747686058359308302) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136904835801273) (lf 7453232280287582666764) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269907) (lf 1135001672419401772) (lf 1126007667170377796) (lf 1269907)) (node (lf 11585104751533025091610) (lf 8043618178033072422952) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804653068487) (lf 882796797234806822) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293443) (lf 7453223274187839537166) (lf 3293443) (lf 3293443))) (node (node (lf 990895282853224588) (lf 1135039055815114819) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 614467) (lf 9297996782744185028662) (lf 614467) (lf 614467)) (node (lf 8523603999) (lf 16510099574) (lf 8523603999) (lf 8523603999)) (node (lf 3522857) (lf 1107975676205760534) (lf 3522857) (lf 3522857))) (node (node (lf 22542605918217) (lf 6641584554839210524696) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 9372026969911710318676) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063144) (lf 8560181037701221892104) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342691) (lf 107762474844186) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 13221568645) (lf 3211639) (lf 9076843004048964386842) (lf 13221568645)) (node (lf 128104447385737) (lf 7527091320773662916632) (lf 128104447385737) (lf 128104447385737)) (node (lf 99739700883462732043010058) (lf 738678858701897736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788191944845393964) (lf 6124958620587021942796) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 918828892453707908) (lf 927827290380328988) (lf 891803993469665318) (lf 918828892453707908)) (node (lf 103366442524836) (lf 7600869293167915466782) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948557) (lf 108862456250390) (lf 16174948557) (lf 16174948557)) (node (lf 140204578660539) (lf 8560199054298754662412) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107210760) (lf 900819985864613942) (lf 1126008766682005574) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 9150404810258172526636) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 141300398391364) (lf 16711884953) (lf 16711884953)) (node (lf 3293455) (lf 9224254820455253835790) (lf 3293455) (lf 3293455))) (node (node (lf 270365) (lf 8855148803294062952464) (lf 270365) (lf 270365)) (node (lf 1026937276696404100) (lf 9372062982216054931510) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2105565) (lf 639585921125171208) (lf 2105565) (lf 2105565)) (node (lf 3227973) (lf 13288128534) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 747687705345048612) (lf 40134926082057)) (node (lf 11068316686594672459788) (lf 7896134288639582126104) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 100344237589254090412032012) (lf 1125988426656464904) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1675407239156768852) (lf 1044912086343401484) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 113810124972175) (lf 954849988058832926) (lf 1125991174495895590) (lf 113810124972175)) (node (lf 135802102669479) (lf 9150485867354883948574) (lf 135802102669479) (lf 135802102669479)) (node (lf 133055269994642) (lf 909815645750247450) (lf 133055269994642) (lf 133055269994642)) (node (lf 2089087) (lf 137448349712396) (lf 2089087) (lf 2089087))) (node (node (lf 10404224882845128286218) (lf 963880277192015939) (lf 15570141288) (lf 10404224882845128286218)) (node (lf 12819325087) (lf 7600959373956556062766) (lf 12819325087) (lf 12819325087)) (node (lf 138003407790235) (lf 108862456627270) (lf 138003407790235) (lf 138003407790235)) (node (lf 3293463) (lf 9530343438) (lf 3293463) (lf 3293463))) (node (node (lf 125906229469349) (lf 7527172381168909221904) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393151111) (lf 8855401035659521736776) (lf 118211393151111) (lf 118211393151111)) (node (lf 15369543845) (lf 8559982879317617229832) (lf 15369543845) (lf 15369543845)) (node (lf 3244363) (lf 137447141638166) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7379454313395251101828) (lf 963849490866397200) (lf 891802893958037540) (lf 7379454313395251101828)) (node (lf 105015105872015) (lf 7379454319987958022172) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139655) (lf 141296640294924) (lf 44535523139655) (lf 44535523139655)) (node (lf 140204310192311) (lf 6125057699778824273932) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 82209907429036952849072136) (lf 1134999473396146216) (lf 9076707919149887209540) (lf 82209907429036952849072136)) (node (lf 12416639129) (lf 7600869298665473605672) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907527) (lf 909817295487451172) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105599) (lf 7231817309306648477710) (lf 2105599) (lf 2105599))) (node (node (lf 981886983952621714) (lf 1117009263874179139) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548465) (lf 8855355988668131672116) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 17248878696) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 84669643309078) (lf 3227941) (lf 3227941))) (node (node (lf 127005338443943) (lf 7379400274593406222360) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877768) (lf 9150539936938691559502) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361843598065704) (lf 91268592222216) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3375457) (lf 7231871359099246788634) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9887652997286160605194) (lf 954846689523949592) (lf 11006804004) (lf 9887652997286160605194)) (node (lf 16174686381) (lf 9298122869240100470812) (lf 16174686381) (lf 16174686381)) (node (lf 999912930287337614) (lf 909815644944941070) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9445854497302006923448) (lf 747674511742386188) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5704687645) (lf 900815587818102830) (lf 111063962566726) (lf 5704687645)) (node (lf 16845889723) (lf 9150503887250951602216) (lf 16845889723) (lf 16845889723)) (node (lf 5973401673) (lf 91270270517286) (lf 5973401673) (lf 5973401673)) (node (lf 3416479) (lf 738668411999256590) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915351) (lf 1144052852273938499) (lf 52228882915351) (lf 52228882915351)) (node (lf 11953868503918762827842) (lf 9371846809433940754486) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 14967070879) (lf 141303753916532) (lf 14967070879) (lf 14967070879)) (node (lf 3162419) (lf 1044926379994693654) (lf 3162419) (lf 3162419))) (node (node (lf 57727112224777) (lf 7895963151853741735960) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 9372062999808240975958) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052578913616040) (lf 909801898767892488) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342697) (lf 7453376403172240179226) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 882795696314450053) (lf 3375481) (lf 1107970178648211482) (lf 882795696314450053)) (node (lf 8560118005452542083208) (lf 9150404799263056248856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 120410416455883) (lf 891801246032773128) (lf 120410416455883) (lf 120410416455883)) (node (lf 111225898279994892218925104) (lf 8559928838321111941132) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 25839664226315) (lf 1080949679992627228) (lf 111061815083046) (lf 25839664226315)) (node (lf 12617949348) (lf 7600878300367170224158) (lf 12617949348) (lf 12617949348)) (node (lf 14698602709) (lf 17247862806) (lf 14698602709) (lf 14698602709)) (node (lf 1135045111048782010) (lf 9076707888363561631756) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 972878685320454280) (lf 963870381587324982) (lf 1044946172009840714) (lf 972878685320454280)) (node (lf 1564735) (lf 8043699245025388494892) (lf 1564735) (lf 1564735)) (node (lf 12765696389844770185290) (lf 141300398456900) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3457297) (lf 891790799330131982) (lf 3457297) (lf 3457297))) (node (node (lf 1319069) (lf 7527028265980833103888) (lf 1319069) (lf 1319069)) (node (lf 12027664488512367419458) (lf 8043708259921224646714) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1777825) (lf 9224011622776840503304) (lf 1777825) (lf 1777825)) (node (lf 3162439) (lf 111057922768918) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188989886728962057) (lf 3383707) (lf 9224119724561060380708) (lf 1188989886728962057)) (node (lf 11879686285) (lf 9371909843336049639448) (lf 11879686285) (lf 11879686285)) (node (lf 121509793849541) (lf 88520081457164) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023543) (lf 1107962482066112524) (lf 2023543) (lf 2023543))) (node (node (lf 113811198697607) (lf 1116979577060089886) (lf 1107976775718043686) (lf 113811198697607)) (node (lf 135252682408119) (lf 9371873817837565493278) (lf 135252682408119) (lf 135252682408119)) (node (lf 64327403610181) (lf 1157552657918656538) (lf 64327403610181) (lf 64327403610181)) (node (lf 14093889002893577273406) (lf 738668406630432782) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 87421711769747) (lf 1144024264971190339) (lf 137454523727976) (lf 87421711769747)) (node (lf 17114325175) (lf 9150512897748741242926) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 1126008769299300422) (lf 6241869853) (lf 6241869853)) (node (lf 3473689) (lf 9530408974) (lf 3473689) (lf 3473689))) (node (node (lf 1026919682631073957) (lf 9150485859658302554128) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1035941177416278150) (lf 9298276015816687157320) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638257831) (lf 9076491713382424199176) (lf 15638257831) (lf 15638257831)) (node (lf 3440973) (lf 135247850012694) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1006739467) (lf 1143993478645571600) (lf 909817291930681380) (lf 1006739467)) (node (lf 3288703017) (lf 6715425576528734748700) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300615) (lf 141296640360460) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150697582724241866934) (lf 8560027917512914272268) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 97316511015049) (lf 837764093187670060) (lf 9076843027138708570180) (lf 97316511015049)) (node (lf 16711622837) (lf 9150395800859894513704) (lf 16711622837) (lf 16711622837)) (node (lf 12617996333166656798742) (lf 141298250907684) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3162371) (lf 693632415188598798) (lf 3162371) (lf 3162371))) (node (node (lf 6241624093) (lf 1080981565829988419) (lf 6241624093) (lf 6241624093)) (node (lf 1515681) (lf 7822347327737772490804) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 1319020) (lf 6376087639) (lf 6376087639)) (node (lf 3162407) (lf 747687700647411734) (lf 3162407) (lf 3162407))) (node (node (lf 127005875364007) (lf 6641539518842936737816) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 9150548944137946316878) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 7453367386077380771848) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490145) (lf 747682207786909722) (lf 3490145) (lf 3490145)))) (node (node (node (lf 95117487743109) (lf 1116976278525206552) (lf 7305793449980110340134) (lf 95117487743109)) (node (lf 8855234388183685070992) (lf 9372026939125384740892) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465169) (lf 10805690382) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979483) (lf 7453367388276404027404) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 30238650343447) (lf 1116988373153112110) (lf 1044943972449714246) (lf 30238650343447)) (node (lf 4094124061) (lf 9150512894450206359592) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 91270270582822) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 7453232281387094294542) (lf 3547567) (lf 3547567))) (node (node (lf 52228882882575) (lf 6715299469142098378768) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747322053) (lf 7896134305132256542774) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 6124949611188743929864) (lf 17114587343) (lf 17114587343)) (node (lf 3309875) (lf 1125991174495322134) (lf 3309875) (lf 3309875))) (node (node (lf 97318121824421) (lf 7379481339386699038744) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262138234951729288) (lf 9372063014101892137072) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930667) (lf 9224281838754483224584) (lf 68727060930667) (lf 68727060930667)) (node (lf 3285391) (lf 891797396399898650) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 17314627594) (lf 3482023) (lf 111061009776666) (lf 17314627594)) (node (lf 101716168335497) (lf 7600869289869380583448) (lf 101716168335497) (lf 101716168335497)) (node (lf 58829174317131) (lf 17247928353) (lf 58829174317131) (lf 58829174317131)) (node (lf 59930564993069) (lf 1125974681821478920) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 112710479093893) (lf 774704902311346204) (lf 882796794214907942) (lf 112710479093893)) (node (lf 20535787574) (lf 7895963155152276619294) (lf 20535787574) (lf 20535787574)) (node (lf 5436416017) (lf 1125988427059118094) (lf 5436416017) (lf 5436416017)) (node (lf 13946306041455445885018) (lf 9224254819355742208012) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1252047977422454807) (lf 918833285130903604) (lf 108859436662854) (lf 1252047977422454807)) (node (lf 8389107741) (lf 9372026945722454507560) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 1125991177113255974) (lf 16711885015) (lf 16711885015)) (node (lf 3293449) (lf 7305793436785970806798) (lf 3293449) (lf 3293449))) (node (node (lf 855771900802187406) (lf 6715317483540607893520) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125907571875973) (lf 8855401025763917086774) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827037) (lf 630578722407284744) (lf 1827037) (lf 1827037)) (node (lf 3440961) (lf 13153894422) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3506553) (lf 1107970178648277018) (lf 13355835527)) (node (lf 12483674284) (lf 7822320290746845429784) (lf 12483674284) (lf 12483674284)) (node (lf 1679437) (lf 88519813726216) (lf 1679437) (lf 1679437)) (node (lf 16846348531) (lf 9224011624975863758860) (lf 16846348531) (lf 16846348531))) (node (node (lf 9961448981879765196810) (lf 783713201077731358) (lf 127554489745446) (lf 9961448981879765196810)) (node (lf 4228309015) (lf 9371765731446508404766) (lf 4228309015) (lf 4228309015)) (node (lf 16309198995) (lf 135250735710230) (lf 16309198995) (lf 16309198995)) (node (lf 114852675792889672121417788) (lf 9224416948942327840780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50029859676187) (lf 963872580610580538) (lf 1107996566927278154) (lf 50029859676187)) (node (lf 4228309023) (lf 9298140892434703007788) (lf 4228309023) (lf 4228309023)) (node (lf 14967070923) (lf 909835985037639750) (lf 14967070923) (lf 14967070923)) (node (lf 3277077) (lf 909805197839646734) (lf 3277077) (lf 3277077))) (node (node (lf 160531650773029) (lf 7379517363785671557136) (lf 160531650773029) (lf 160531650773029)) (node (lf 118211393167559) (lf 9371927876426256826426) (lf 118211393167559) (lf 118211393167559)) (node (lf 23757406274) (lf 74774575497224) (lf 23757406274) (lf 23757406274)) (node (lf 3408201) (lf 127550597431318) (lf 3408201) (lf 3408201)))) (node (node (node (lf 92918464454789) (lf 711647910458277904) (lf 882795694703280164) (lf 92918464454789)) (node (lf 1433647) (lf 6715326497336932417564) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 882794047046451212) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1684415537923154006) (lf 7453178237092054122508) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 927837191354318991) (lf 819747495654899752) (lf 108864805060676) (lf 927837191354318991)) (node (lf 3825639449) (lf 7379481348182792060968) (lf 3825639449) (lf 3825639449)) (node (lf 7852433477) (lf 1107974029354909722) (lf 7852433477) (lf 7852433477)) (node (lf 1153061709118423230) (lf 78072573509646) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 120407194820755) (lf 1144026463994478659) (lf 135247850012780) (lf 120407194820755)) (node (lf 96718788214909369626001440) (lf 7600878312461798129716) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 17248632906) (lf 8389369885) (lf 8389369885)) (node (lf 3293467) (lf 9224480000436622770190) (lf 3293467) (lf 3293467))) (node (node (lf 30239724216359) (lf 9372026932528314974224) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 9298140910026889052236) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 7453223270889304653832) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 7453223280784909303834) (lf 3391829) (lf 3391829)))) (node (node (node (lf 5033385995) (lf 783709902542848024) (lf 127554355527716) (lf 5033385995)) (node (lf 7583703057) (lf 7896026204447548293148) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 725164211931660302) (lf 122609439694991) (lf 122609439694991)) (node (lf 113643749955258445145505848) (lf 9224110704167666089996) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674638256168252850316) (lf 963864884029186092) (lf 135253084520516) (lf 7674638256168252850316)) (node (lf 1531963) (lf 9150404808059149271080) (lf 1531963) (lf 1531963)) (node (lf 14967038151) (lf 1107975679092113444) (lf 14967038151) (lf 14967038151)) (node (lf 3252619) (lf 6125057700878335901710) (lf 3252619) (lf 3252619))) (node (node (lf 990879889489084556) (lf 1135026961187029059) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9445588753034933305504) (lf 9372026952319524274228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 137449758998636) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 90167201529878) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981128999046) (lf 7895918115857467949080) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128106595147913) (lf 9298276019115222040654) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 9076680864566774104072) (lf 132506789159081) (lf 132506789159081)) (node (lf 3228003) (lf 7453367395972985421850) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 9798992004) (lf 3277173) (lf 1044919783193903130) (lf 9798992004)) (node (lf 128104984289445) (lf 9150395792063801491480) (lf 128104984289445) (lf 128104984289445)) (node (lf 58829979639883) (lf 1157503178686709768) (lf 58829979639883) (lf 58829979639883)) (node (lf 68726792233005) (lf 639588114377064460) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918820095555379332) (lf 837755297094647836) (lf 8560181054193896308774) (lf 918820095555379332)) (node (lf 7852171301) (lf 7379481342685233922078) (lf 7852171301) (lf 7852171301)) (node (lf 16174948559) (lf 91270269943830) (lf 16174948559) (lf 16174948559)) (node (lf 140204713140443) (lf 108861046964236) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1677910025) (lf 1116991671687995444) (lf 135253218738246) (lf 1677910025)) (node (lf 16980091067) (lf 7822230229749414133804) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 1044942876494856260) (lf 14564368537) (lf 14564368537)) (node (lf 3326221) (lf 107761669537806) (lf 3326221) (lf 3326221))) (node (node (lf 999903581619609742) (lf 6715326490739862650896) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1026937276964864197) (lf 9150666024534118629430) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1826977) (lf 7231763262812585050120) (lf 1826977) (lf 1826977)) (node (lf 3547567) (lf 909835981346619414) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 3244411) (lf 7305658340891777351716) (lf 22541666230281)) (node (lf 1417261) (lf 7896125281440327368728) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 88519813791752) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867061) (lf 882782497342144524) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87420906365063) (lf 900806791725080606) (lf 11140956198) (lf 87420906365063)) (node (lf 7986405399) (lf 9371783745845017919518) (lf 7986405399) (lf 7986405399)) (node (lf 16309248147) (lf 747686059164614682) (lf 16309248147) (lf 16309248147)) (node (lf 1153060609606779068) (lf 1125976880844734476) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 32437673615371) (lf 1135009369000796218) (lf 1107996566927343690) (lf 32437673615371)) (node (lf 8523341855) (lf 9372080991117006307372) (lf 8523341855) (lf 8523341855)) (node (lf 16846119115) (lf 108862456561734) (lf 16846119115) (lf 16846119115)) (node (lf 3211543) (lf 127552879132686) (lf 3211543) (lf 3211543))) (node (node (lf 95119098552453) (lf 9371765723749927010320) (lf 95119098552453) (lf 95119098552453)) (node (lf 118210990497927) (lf 9371864833728054919240) (lf 118210990497927) (lf 118210990497927)) (node (lf 16242229476) (lf 7231817306008113594376) (lf 16242229476) (lf 16242229476)) (node (lf 3539273) (lf 884758) (lf 3539273) (lf 3539273)))) (node (node (node (lf 110512261243017) (lf 900799095143686160) (lf 8560181053094384680996) (lf 110512261243017)) (node (lf 12819226791) (lf 8855148809891132719132) (lf 12819226791) (lf 12819226791)) (node (lf 990904631520952460) (lf 1044923633632083980) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905775308983) (lf 693631316213841932) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 26939175854093) (lf 963862685005930536) (lf 909834884116725828) (lf 26939175854093)) (node (lf 8120639513) (lf 6715425583125804515368) (lf 8120639513) (lf 8120639513)) (node (lf 120960776315076) (lf 882795697723179044) (lf 120960776315076) (lf 120960776315076)) (node (lf 1056893) (lf 1125977980355657742) (lf 1056893) (lf 1056893))) (node (node (lf 981871590655615122) (lf 1144027563506122819) (lf 137455463252086) (lf 981871590655615122)) (node (lf 1564833) (lf 8043618184630142189620) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 127554154233960) (lf 14832853149) (lf 14832853149)) (node (lf 3490079) (lf 891797393312530454) (lf 3490079) (lf 3490079))) (node (node (lf 161631833538599) (lf 6346382606463792283672) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485877828) (lf 9298276018015710412876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 7453232278088559411208) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473751) (lf 738675009069023258) (lf 3473751) (lf 3473751)))) (node (node (node (lf 24740957921293) (lf 900803493190197272) (lf 90167738990628) (lf 24740957921293)) (node (lf 16174686383) (lf 9297996768450533867548) (lf 16174686383) (lf 16174686383)) (node (lf 936862535504150670) (lf 882794047180668942) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153058410315186392) (lf 8560036924712169029644) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3557007385) (lf 1144008871808360492) (lf 9224480030123436720196) (lf 3557007385)) (node (lf 12685107355) (lf 7600959370658021179432) (lf 12685107355) (lf 12685107355)) (node (lf 1108007568621101254) (lf 891803996489564198) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3318163) (lf 8560027918612425900046) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 1144046255204073539) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 7896107283534492270646) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 17248993398) (lf 14967070935) (lf 14967070935)) (node (lf 3391789) (lf 1125990074983677974) (lf 3391789) (lf 3391789))) (node (node (lf 57727112241189) (lf 6715371531134182948888) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 9372081013107238862932) (lf 119310502109321) (lf 119310502109321)) (node (lf 8855486620552901755048) (lf 108860778528776) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178857) (lf 882790197145141274) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 11074117765) (lf 3252619) (lf 9224416956638909235226) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 7600878297068635340824) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99740291179273090748661770) (lf 747686057956655112) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722695761) (lf 7231763265011608305676) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7527046286980976582788) (lf 954848888547205148) (lf 9224263840848648126502) (lf 7527046286980976582788)) (node (lf 103366442524836) (lf 7822230222052832739358) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027432081) (lf 111061479538710) (lf 14027432081) (lf 14027432081)) (node (lf 1144052860663513306) (lf 909804097791148044) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 101165808427144) (lf 918834384642531382) (lf 9224480031222948347974) (lf 101165808427144)) (node (lf 12684992669) (lf 9371765739143089799212) (lf 12684992669) (lf 12684992669)) (node (lf 9150562459341049888920) (lf 13154656324) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3375377) (lf 7453376396575170412558) (lf 3375377) (lf 3375377))) (node (node (lf 270361) (lf 6641584550441164013584) (lf 270361) (lf 270361)) (node (lf 1026937276964839556) (lf 9372080996614564446262) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1810593) (lf 78074452492296) (lf 1810593) (lf 1810593)) (node (lf 3260741) (lf 108859436351510) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1188972293469110281) (lf 3391869) (lf 91270471270436) (lf 1188972293469110281)) (node (lf 11068532865974057410572) (lf 8855401009271242670104) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100344827939109294114947084) (lf 1157562552315494408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1675407239156768820) (lf 76973061881868) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 113811198713999) (lf 963857187447791646) (lf 11141021734) (lf 113811198713999)) (node (lf 135802505322663) (lf 7896134291938117009438) (lf 135802505322663) (lf 135802505322663)) (node (lf 133055538430098) (lf 1044919782924886042) (lf 133055538430098) (lf 133055538430098)) (node (lf 69827243728991) (lf 1107962482066882572) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 10404368998033204142090) (lf 1080973869248479299) (lf 127551134335080) (lf 10404368998033204142090)) (node (lf 17114325179) (lf 8855337970971087274030) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029609626) (lf 141300532674630) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326231) (lf 78073111085070) (lf 3326231) (lf 3326231))) (node (node (lf 125905424130181) (lf 7600959357463881646096) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023044231) (lf 9150548940839411433544) (lf 127008023044231) (lf 127008023044231)) (node (lf 127558718357668) (lf 693629116653715464) (lf 127558718357668) (lf 127558718357668)) (node (lf 3293515) (lf 950294) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7379454317793297612932) (lf 1080943082922860560) (lf 9076689887159191650340) (lf 7379454317793297612932)) (node (lf 855780697969049742) (lf 6641602571436743295004) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232104534087) (lf 10805673996) (lf 52232104534087) (lf 52232104534087)) (node (lf 9372063017957968363734) (lf 7231862344203410636812) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 82209907429036952849055752) (lf 1144006672785104936) (lf 9224281871739832057924) (lf 82209907429036952849055752)) (node (lf 16711622839) (lf 7822230227550390878248) (lf 16711622839) (lf 16711622839)) (node (lf 52232641372183) (lf 1044925284308811812) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105597) (lf 7305604285601620901902) (lf 2105597) (lf 2105597))) (node (node (lf 1286173) (lf 1135023662652096579) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 9150503893848021368884) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 127554154299496) (lf 16980353229) (lf 16980353229)) (node (lf 3260709) (lf 10334978070) (lf 3260709) (lf 3260709))) (node (node (lf 127005875314855) (lf 7526974227183351070744) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 9298113889528636407886) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404841) (lf 747672312719130632) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408225) (lf 7305658335394219212826) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9887797112474236461066) (lf 963853888912908312) (lf 135250937036836) (lf 9887797112474236461066)) (node (lf 11879653521) (lf 9371909845535072895004) (lf 11879653521) (lf 11879653521)) (node (lf 1712209) (lf 1044923633766301710) (lf 1712209) (lf 1712209)) (node (lf 1153058409375531192) (lf 9076545758776975998988) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 151736094523416) (lf 927837185984978990) (lf 909835984165224518) (lf 151736094523416)) (node (lf 16845856923) (lf 9371864816135868874792) (lf 16845856923) (lf 16845856923)) (node (lf 8120901719) (lf 141298385125414) (lf 8120901719) (lf 8120901719)) (node (lf 3449251) (lf 9076536752677232869390) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870927) (lf 5829855753602429288464) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459208065542299714) (lf 7896125297933001785398) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14967038159) (lf 137449758998644) (lf 14967038159) (lf 14967038159)) (node (lf 3195187) (lf 91266713174038) (lf 3195187) (lf 3195187))) (node (node (lf 57727649128457) (lf 6641602569237720039448) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769540) (lf 9372081014206750490710) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8255283307) (lf 111059801817096) (lf 8255283307) (lf 8255283307)) (node (lf 3178861) (lf 8560181047596826542106) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 9597689991) (lf 3408249) (lf 1125984577426128922) (lf 9597689991)) (node (lf 8560118009301034123400) (lf 9371765728147973521432) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119860593524939) (lf 1157533965012746248) (lf 119860593524939) (lf 119860593524939)) (node (lf 140753663492304) (lf 639588120148426764) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 25840603766799) (lf 1116978477548462108) (lf 909818391979180070) (lf 25840603766799)) (node (lf 103366442524836) (lf 7896026205547059920926) (lf 103366442524836) (lf 103366442524836)) (node (lf 16309215445) (lf 1318934) (lf 16309215445) (lf 16309215445)) (node (lf 1144052310303523002) (lf 9224281840953506480140) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 972878685320454280) (lf 1116992771199623222) (lf 9076843030437243453514) (lf 972878685320454280)) (node (lf 4228341815) (lf 9150503889449974857772) (lf 4228341815) (lf 4228341815)) (node (lf 14832853195) (lf 1107993271278157892) (lf 14832853195) (lf 14832853195)) (node (lf 3490065) (lf 9224263827654508593166) (lf 3490065) (lf 3490065))) (node (node (lf 1319065) (lf 6715398548333900709904) (lf 1319065) (lf 1319065)) (node (lf 12027664488512367419458) (lf 8043744288718243676218) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2105553) (lf 693629111150755848) (lf 2105553) (lf 2105553)) (node (lf 3211591) (lf 13556596758) (lf 3211591) (lf 3211591)))) (node (node (node (lf 84122371432583) (lf 3506559) (lf 7305793448880598712356) (lf 84122371432583)) (node (lf 12684992677) (lf 9372026936926361485336) (lf 12684992677) (lf 12684992677)) (node (lf 112713566560397) (lf 725164211797442572) (lf 112713566560397) (lf 112713566560397)) (node (lf 69827109511255) (lf 6051225687487578062860) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 113811198828687) (lf 1134993975838007326) (lf 9224480013630762303526) (lf 113811198828687)) (node (lf 135252279746726) (lf 9298140884738121613342) (lf 135252279746726) (lf 135252279746726)) (node (lf 7852466261) (lf 88521021685786) (lf 7852466261) (lf 7852466261)) (node (lf 14093889002893308837950) (lf 747675606019391502) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 102814874558611) (lf 963882476215304259) (lf 9224480049914646020200) (lf 102814874558611)) (node (lf 12819226783) (lf 9371873826633658515502) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 1044946175029739594) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 135249460641806) (lf 3490073) (lf 3490073))) (node (node (lf 1026915284316102788) (lf 9371864802941729341456) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1035945575462789254) (lf 9372062992111659581512) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781959) (lf 9224065665972369047560) (lf 16577781959) (lf 16577781959)) (node (lf 3457357) (lf 137447141703702) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1812045835) (lf 702645109250031640) (lf 111061680865316) (lf 1812045835)) (node (lf 3288702993) (lf 7379508363183486566428) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 1107974028415385612) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372063017957162926262) (lf 738667311950757900) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 114908697059465) (lf 900814488306475052) (lf 13154222148) (lf 114908697059465)) (node (lf 12416524441) (lf 7379517376979811090472) (lf 12416524441) (lf 12416524441)) (node (lf 12618104419557713690646) (lf 11007172644) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3187075) (lf 84671925010446) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 1117010363385823299) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 9150512901047276126260) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 2105452) (lf 8523604059) (lf 8523604059)) (node (lf 3211559) (lf 882795691481792534) (lf 3211559) (lf 3211559))) (node (node (lf 127005338427527) (lf 6715326495137909162008) (lf 127005338427527) (lf 127005338427527)) (node (lf 110514274869385) (lf 9298122896727891165262) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899561) (lf 8560172030501967134728) (lf 136904835899561) (lf 136904835899561)) (node (lf 3514795) (lf 91269800181786) (lf 3514795) (lf 3514795)))) (node (node (node (lf 95118293082253) (lf 1134990677303123992) (lf 7453367402570055188518) (lf 95118293082253)) (node (lf 3959873589) (lf 9372080982320913285148) (lf 3959873589) (lf 3959873589)) (node (lf 5436448841) (lf 17248141326) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979451) (lf 8560172032700990390284) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47830836387863) (lf 1135002771931029550) (lf 127556637229126) (lf 47830836387863)) (node (lf 8389107771) (lf 8855401018067335692328) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 141298385190950) (lf 5973286937) (lf 5973286937)) (node (lf 3383707) (lf 747675610717143054) (lf 3383707) (lf 3383707))) (node (node (lf 52231030431767) (lf 7379382255796850196496) (lf 52231030431767) (lf 52231030431767)) (node (lf 125907840344261) (lf 9150512902146787754038) (lf 125907840344261) (lf 125907840344261)) (node (lf 14966972575) (lf 7231754255613330292744) (lf 14966972575) (lf 14966972575)) (node (lf 3326259) (lf 891820483057057814) (lf 3326259) (lf 3326259))) (node (node (lf 101716168335525) (lf 7527055291976643887128) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 9372081028500401651824) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722712141) (lf 127552476479496) (lf 62129722712141) (lf 62129722712141)) (node (lf 3375473) (lf 9076689881661633511450) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 1106053) (lf 3506545) (lf 909811794909413402) (lf 1106053)) (node (lf 128105521160359) (lf 7822230218754297856024) (lf 128105521160359) (lf 128105521160359)) (node (lf 43435877294091) (lf 725156514947497992) (lf 43435877294091) (lf 43435877294091)) (node (lf 68727060930637) (lf 9127755784) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835717) (lf 783712101566103580) (lf 9076680881059448520742) (lf 112711552835717)) (node (lf 1482805) (lf 8043537107742221467678) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 88521021014038) (lf 7583965201) (lf 7583965201)) (node (lf 13946306041455445884986) (lf 7453376395475658784780) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1252047979033067543) (lf 927840484519862324) (lf 1107994367904022598) (lf 1252047979033067543)) (node (lf 12685107381) (lf 9298275998224501112872) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 891820489163980868) (lf 14564384921) (lf 14564384921)) (node (lf 3326217) (lf 7453367389375915655182) (lf 3326217) (lf 3326217))) (node (node (lf 999887088878043278) (lf 7379400270195359711248) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 125908377247941) (lf 9150548930943806783542) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827033) (lf 9076428662987640897544) (lf 1827033) (lf 1827033)) (node (lf 3473729) (lf 107759924707350) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 1125984577426194458) (lf 13356032135)) (node (lf 1425580) (lf 7896107267041817853976) (lf 1425580) (lf 1425580)) (node (lf 44535388921925) (lf 141296371859464) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023667) (lf 693631310174011404) (lf 2023667) (lf 2023667))) (node (node (lf 9961593097067841052682) (lf 810734798842003486) (lf 1044926380800540710) (lf 9961593097067841052682)) (node (lf 7986470967) (lf 7896044219945569435678) (lf 7986470967) (lf 7986470967)) (node (lf 16309248215) (lf 141303753916438) (lf 16309248215) (lf 16309248215)) (node (lf 114852675792886373586534460) (lf 9396125708) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 32437539397643) (lf 981886979388497978) (lf 13556940874) (lf 32437539397643)) (node (lf 8523341879) (lf 9150666019036560490540) (lf 8523341879) (lf 8523341879)) (node (lf 16846151899) (lf 1157536168196784198) (lf 16846151899) (lf 16846151899)) (node (lf 3293461) (lf 9076707889463073259534) (lf 3293461) (lf 3293461))) (node (node (lf 160532187643941) (lf 7527091316375616405520) (lf 160532187643941) (lf 160532187643941)) (node (lf 127007486189767) (lf 9372080998813587701818) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 1107960283042856968) (lf 1892581) (lf 1892581)) (node (lf 3424585) (lf 15570108438) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110512261111941) (lf 756683906732064784) (lf 9076680879959936892964) (lf 110512261111941)) (node (lf 1360121175547961358) (lf 7379409283991684235292) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8117504253868195217548) (lf 1157532865769537548) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1684412239320891446) (lf 8559982881516640485388) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 927837191354310790) (lf 900812289283219496) (lf 891820486144081988) (lf 927837191354310790)) (node (lf 8120639541) (lf 7600842277067709333544) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262711230532) (lf 1107970179386490906) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1153061708849987774) (lf 9529638926) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120409073901723) (lf 963883575726948419) (lf 137447141703788) (lf 120409073901723)) (node (lf 1564861) (lf 7896026217641687826484) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 111061479882826) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 738675003700232214) (lf 3391773) (lf 3391773))) (node (node (lf 1324087980348211239) (lf 9372080975723843518480) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 40136939708425) (lf 9150666036628746534988) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 90169080578056) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424597) (lf 8560027925209495666714) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155085) (lf 810731500307120152) (lf 9076843009546522525732) (lf 1155085)) (node (lf 11879702701) (lf 9150404801462079504412) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 738678859104550926) (lf 122609439662223) (lf 122609439662223)) (node (lf 113643749955257345633878072) (lf 7231871351402665394188) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252850312) (lf 1080958476085649452) (lf 137452107808836) (lf 7674638256168252850312)) (node (lf 8254890043) (lf 9297978760649094119464) (lf 8254890043) (lf 8254890043)) (node (lf 16577716439) (lf 1125990077601628196) (lf 16577716439) (lf 16577716439)) (node (lf 3260675) (lf 7231862345302922264590) (lf 3260675) (lf 3260675))) (node (node (lf 990895282853224602) (lf 1144034160575987779) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 565315) (lf 9372080995515052818484) (lf 565315) (lf 565315)) (node (lf 8523604047) (lf 1319028) (lf 8523604047) (lf 8523604047)) (node (lf 3424553) (lf 11006148630) (lf 3424553) (lf 3424553))) (node (node (lf 1035927981531652230) (lf 8043492068447412797464) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035269) (lf 9372062995410194464846) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 9224254817156718952456) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260771) (lf 8560172040397571784730) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 9463472261) (lf 3342709) (lf 127553684439066) (lf 9463472261)) (node (lf 101716168319113) (lf 9297969744653746339864) (lf 101716168319113) (lf 101716168319113)) (node (lf 58829174300683) (lf 88519813021704) (lf 58829174300683) (lf 58829174300683)) (node (lf 13429788193594314407980) (lf 5682236762817187397644) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 918828891648401540) (lf 900805692213452828) (lf 891803992932794406) (lf 918828891648401540)) (node (lf 958517) (lf 6715425577628246376478) (lf 958517) (lf 958517)) (node (lf 14027448465) (lf 141298384551958) (lf 14027448465) (lf 14027448465)) (node (lf 139105067229371) (lf 891789699818504204) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 3825410071) (lf 1135006070465912884) (lf 137452242026566) (lf 3825410071)) (node (lf 12685058221) (lf 9150395803058917769260) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 1157552660737228868) (lf 16711885001) (lf 16711885001)) (node (lf 3211535) (lf 882783600075374606) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 7379409277394614468624) (lf 1318945) (lf 1318945)) (node (lf 954875284611965060) (lf 9372026953419035902006) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1810649) (lf 7453124191697502322696) (lf 1810649) (lf 1810649)) (node (lf 3178821) (lf 1044943972181000214) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133852274697) (lf 3277179) (lf 7453232293481722200100) (lf 40133852274697)) (node (lf 59926672416781) (lf 8855355973274968883224) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710733) (lf 141296371925000) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528305913909) (lf 891789696731103244) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 96216999387271) (lf 918821190502998046) (lf 91267250618406) (lf 96216999387271)) (node (lf 34638307581975) (lf 7600959365160463040542) (lf 34638307581975) (lf 34638307581975)) (node (lf 133055538446548) (lf 882794047985975322) (lf 133055538446548) (lf 133055538446548)) (node (lf 1153060609606779068) (lf 9396191244) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 50029859659787) (lf 1144016568389754938) (lf 1126010965705261130) (lf 50029859659787)) (node (lf 12819325111) (lf 7600878309163263246382) (lf 12819325111) (lf 12819325111)) (node (lf 14698504347) (lf 13288874054) (lf 14698504347) (lf 14698504347)) (node (lf 3227927) (lf 1044913186661007374) (lf 3227927) (lf 3227927))) (node (node (lf 125905692598437) (lf 7896044212248988041232) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007083520135) (lf 8855365006862502707272) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241477) (lf 7305604282303086018568) (lf 15638241477) (lf 15638241477)) (node (lf 3162443) (lf 7785512982) (lf 3162443) (lf 3162443)))) (node (node (node (lf 6198790635083801870468) (lf 927820693310562320) (lf 891802893421166628) (lf 6198790635083801870468)) (node (lf 11745419407) (lf 9371657643955939688476) (lf 11745419407) (lf 11745419407)) (node (lf 990906280989720716) (lf 1157552656979132428) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140204310323415) (lf 9076491715581447454732) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 82208726765350394861289480) (lf 1080956277062393896) (lf 111063828348996) (lf 82208726765350394861289480)) (node (lf 12416639157) (lf 7379508369780556333096) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 891802890870751265) (lf 1761367) (lf 1761367)) (node (lf 1056889) (lf 6051225688587089690638) (lf 1056889) (lf 1056889))) (node (node (lf 981886983952629915) (lf 963886874261880899) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105535) (lf 9297996781644673400884) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 141302814310504) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 909811792090447894) (lf 3178789) (lf 3178789))) (node (node (lf 100617059377319) (lf 6641530511643681980440) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135164195684672269221896) (lf 9372062994310682837068) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361844068098088) (lf 8560036922513145774088) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3490139) (lf 9076536759274302636058) (lf 3490139) (lf 3490139)))) (node (node (node (lf 42333143965709) (lf 918817891968114712) (lf 1107975676206350372) (lf 42333143965709)) (node (lf 11879686313) (lf 9371783744745506291740) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728590) (lf 1157532865903755278) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153058410315186360) (lf 747674511205515276) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5704491033) (lf 810743594935025710) (lf 8560199086184591867974) (lf 5704491033)) (node (lf 16845873339) (lf 7896107275837910876200) (lf 16845873339) (lf 16845873339)) (node (lf 1777753) (lf 909818394999078950) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 738668411462385678) (lf 3326211) (lf 3326211))) (node (node (lf 17044242358287) (lf 1135043453861691459) (lf 17044242358287) (lf 17044242358287)) (node (lf 46734412161093) (lf 8855337975369133785142) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 16778535034) (lf 14967070927) (lf 14967070927)) (node (lf 3359023) (lf 882796790993436694) (lf 3359023) (lf 3359023))) (node (node (lf 26940786663433) (lf 7379454317788934766616) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 9150666042126304673878) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150634525732254580904) (lf 9076689871766028861448) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211625) (lf 9076680874462378754074) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 13221601413) (lf 3277175) (lf 10335649818) (lf 13221601413)) (node (lf 8560118009301034123428) (lf 7896026202248525037592) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99740291233316286277107722) (lf 882794046778015752) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132188794928) (lf 7305550241306580729868) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1171471) (lf 963856087936163868) (lf 8560199068592405823526) (lf 1171471)) (node (lf 12617973941) (lf 7896017198347805163550) (lf 12617973941) (lf 12617973941)) (node (lf 16174948553) (lf 127554154201110) (lf 16174948553) (lf 16174948553)) (node (lf 1144052860663513274) (lf 111060070252556) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 118757994471560) (lf 927841584031490102) (lf 1044946171472969802) (lf 118757994471560)) (node (lf 16980091053) (lf 8043618180232095678508) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 17248583748) (lf 1794139) (lf 1794139)) (node (lf 3408145) (lf 891790798793261070) (lf 3408145) (lf 3408145))) (node (node (lf 270353) (lf 6715371526736136437776) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 8043681238323460374586) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 639585921662042120) (lf 1777873) (lf 1777873)) (node (lf 3293509) (lf 1126008766681628694) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188989885655154697) (lf 3416479) (lf 747687705881919524) (lf 1188989885655154697)) (node (lf 90673421238059478307602444) (lf 9150548914451132366872) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082885) (lf 725157614727577612) (lf 114912724082885) (lf 114912724082885)) (node (lf 1675405039931916340) (lf 9395421196) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 96217938911367) (lf 981871586225709086) (lf 135251071254566) (lf 96217938911367)) (node (lf 104465954168998) (lf 8855364983772758523934) (lf 104465954168998) (lf 104465954168998)) (node (lf 133055538446482) (lf 1044923634571608090) (lf 133055538446482) (lf 133055538446482)) (node (lf 69827243728959) (lf 1125976880844800012) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 10404369013426366930954) (lf 1117002666804314179) (lf 15570206824) (lf 10404369013426366930954)) (node (lf 12819292335) (lf 9150485876150976970798) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 1107994370789785670) (lf 6241869901) (lf 6241869901)) (node (lf 3408153) (lf 1107963581578444814) (lf 3408153) (lf 3408153))) (node (node (lf 125906229502117) (lf 7822320286348798918672) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865450695) (lf 9298239987019668127816) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16577798375) (lf 84671522357256) (lf 16577798375) (lf 16577798375)) (node (lf 3342667) (lf 16509747222) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7379454317793767399558) (lf 1116971880478695440) (lf 9224263839749136498724) (lf 7379454317793767399558)) (node (lf 3288719377) (lf 7822194192156302082076) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 17248124940) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372063017957968363702) (lf 7305649320498383061004) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 79724190736521) (lf 810742495423397932) (lf 127556503011396) (lf 79724190736521)) (node (lf 12416622761) (lf 7896017203845363302440) (lf 12416622761) (lf 12416622761)) (node (lf 65426780905495) (lf 1157552658589745188) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105593) (lf 7453178238191565750286) (lf 2105593) (lf 2105593))) (node (node (lf 1946378253) (lf 1144030862041055299) (lf 1946378253) (lf 1946378253)) (node (lf 2105533) (lf 9298077846437966217268) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 141302814376040) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 84670180179990) (lf 3309861) (lf 3309861))) (node (node (lf 127004935774343) (lf 7895909108658213191704) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455614661) (lf 8043744299713359953998) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 9076545756577952743432) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440993) (lf 7453232287984164061210) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9887797121270329483274) (lf 981868287690825752) (lf 137449960325156) (lf 9887797121270329483274)) (node (lf 16174686377) (lf 9298140883638609985564) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 1157552657113350158) (lf 5436465225) (lf 5436465225)) (node (lf 2056315) (lf 9224119711366920847372) (lf 2056315) (lf 2056315))) (node (node (lf 151738242203672) (lf 963865983540813870) (lf 9076707920249398837318) (lf 151738242203672)) (node (lf 1126004373065261210) (lf 7896134297435675148328) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385289) (lf 11141390374) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 9224110705267177717774) (lf 3482023) (lf 3482023))) (node (node (lf 52228882915343) (lf 6198790635077291409424) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463588810818) (lf 9150503894947532996662) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 17114587351) (lf 5239505895649074839560) (lf 17114587351) (lf 17114587351)) (node (lf 3227955) (lf 11140382742) (lf 3227955) (lf 3227955))) (node (node (lf 89464347826477860678582280) (lf 7527046284777389129752) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7969930299079227113608) (lf 9372081016405773746266) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742795) (lf 909801899304763400) (lf 7315742795) (lf 7315742795)) (node (lf 3244397) (lf 891797395863027738) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 11208302727) (lf 3424633) (lf 10335715354) (lf 11208302727)) (node (lf 8560118009301034107016) (lf 7379535382582227583000) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13826097355) (lf 909815644542287880) (lf 13826097355) (lf 13826097355)) (node (lf 140753663492272) (lf 78074720927756) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 43432789811215) (lf 1134992876326379548) (lf 9076707902657212792870) (lf 43432789811215)) (node (lf 1499191) (lf 8855256897381701435422) (lf 1499191) (lf 1499191)) (node (lf 14430150803) (lf 2105366) (lf 14430150803) (lf 14430150803)) (node (lf 68727732084845) (lf 1044912086612508684) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 1135007169977540662) (lf 9224416983027188301898) (lf 1269787)) (node (lf 4228341791) (lf 9371864818334892130348) (lf 4228341791) (lf 4228341791)) (node (lf 16846135515) (lf 1126007669787672644) (lf 16846135515) (lf 16846135515)) (node (lf 3522833) (lf 8560199055398266290190) (lf 3522833) (lf 3522833))) (node (node (lf 1319057) (lf 7379481334988652527632) (lf 1319057) (lf 1319057)) (node (lf 1468216364308684866) (lf 8855419042361449857082) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1712289) (lf 909801896485765128) (lf 1712289) (lf 1712289)) (node (lf 3260743) (lf 111058459639830) (lf 3260743) (lf 3260743)))) (node (node (node (lf 92918464454791) (lf 3539327) (lf 7453367401470543560740) (lf 92918464454791)) (node (lf 11611185293) (lf 9298275989428408090648) (lf 11611185293) (lf 11611185293)) (node (lf 121509793849485) (lf 738678858970333196) (lf 121509793849485) (lf 121509793849485)) (node (lf 69827109511223) (lf 6125012663782550487052) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 783713206245908614) (lf 1144001175226966046) (lf 7453376426261984362564) (lf 783713206245908614)) (node (lf 1107989974287311014) (lf 9371927861033094037534) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327672045637) (lf 10805788698) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204578889919) (lf 882783596853772302) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 120407060603027) (lf 1080976068271767619) (lf 950380) (lf 120407060603027)) (node (lf 17114325167) (lf 9150666020136072118318) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 1157552661139882058) (lf 8389369941) (lf 8389369941)) (node (lf 3195163) (lf 137448483930126) (lf 3195163) (lf 3195163))) (node (node (lf 1026919682362613892) (lf 8855364976076177129488) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1035945575865442438) (lf 9372081006510169096264) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577781927) (lf 6125057697579801018376) (lf 16577781927) (lf 16577781927)) (node (lf 3539277) (lf 6125057707475405668378) (lf 3539277) (lf 3539277)))) (node (node (node (lf 5033271307) (lf 711652308504789016) (lf 909817292467552292) (lf 5033271307)) (node (lf 7583703085) (lf 7527082315773431414812) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 1125988426924900364) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372058511608756486326) (lf 90169349013516) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 114908697043081) (lf 918828887084392492) (lf 107759925035076) (lf 114908697043081)) (node (lf 16711622825) (lf 7600878305864728363048) (lf 16711622825) (lf 16711622825)) (node (lf 14564384967) (lf 17248321572) (lf 14564384967) (lf 14564384967)) (node (lf 3195139) (lf 693632415725469710) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 1135024762163740739) (lf 103914386186381) (lf 103914386186381)) (node (lf 1450145) (lf 9298086853637220974644) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 10805477484) (lf 6376087583) (lf 6376087583)) (node (lf 3227943) (lf 891802890870751254) (lf 3227943) (lf 3227943))) (node (node (lf 819750800968704134) (lf 7379409281792660979736) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128107132035271) (lf 9371909873022863589454) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 882780301003620360) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539297) (lf 747682208323780634) (lf 3539297) (lf 3539297)))) (node (node (node (lf 112710479126669) (lf 1143997876692082712) (lf 8560172046994641551398) (lf 112710479126669)) (node (lf 168229171806260) (lf 6641584558137745408030) (lf 168229171806260) (lf 168229171806260)) (node (lf 7583965261) (lf 88520216444942) (lf 7583965261) (lf 7583965261)) (node (lf 68727732002875) (lf 882782500026875916) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 47832447000599) (lf 1144009971319988270) (lf 1044943972986585158) (lf 47832447000599)) (node (lf 8389107765) (lf 9150548923247225389096) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 1107976778603741222) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 91268994875406) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614550798350) (lf 7526956208386795044880) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 112713432342661) (lf 9371873831031705026614) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587295) (lf 7453115184498247565320) (lf 17114587295) (lf 17114587295)) (node (lf 3359035) (lf 909834881834975254) (lf 3359035) (lf 3359035))) (node (node (lf 92919941079177) (lf 6715425574329711493144) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 9372081032898448162936) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722712109) (lf 1044909888126124040) (lf 62129722712109) (lf 62129722712109)) (node (lf 3408241) (lf 9224263834251578359834) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 1204357) (lf 3539313) (lf 9076707896060143026202) (lf 1204357)) (node (lf 128104447402121) (lf 7896017195049270280216) (lf 128104447402121) (lf 128104447402121)) (node (lf 50032947060747) (lf 1157502079175065608) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930605) (lf 135249057988616) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552966797) (lf 810733699330375708) (lf 9224254833649393369126) (lf 112711552966797)) (node (lf 466997) (lf 6641611579735509680158) (lf 466997) (lf 466997)) (node (lf 14027448525) (lf 90170758299670) (lf 14027448525) (lf 14027448525)) (node (lf 13946297033705294348346) (lf 8560181039900245147660) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1252047979033116695) (lf 954862082686738484) (lf 1126008766681940038) (lf 1252047979033116695)) (node (lf 12685107373) (lf 9372062974519473537064) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 1157533969039278148) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 8560172033800502018062) (lf 3178765) (lf 3178765))) (node (node (lf 999903581619609754) (lf 6198817656675055681552) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 117111747289221) (lf 9298122883533751631926) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827025) (lf 5682236760618164142088) (lf 1827025) (lf 1827025)) (node (lf 3506497) (lf 1107993268392067094) (lf 3506497) (lf 3506497)))) (node (node (node (lf 891803995215036551) (lf 3187075) (lf 9224480007033692536858) (lf 891803995215036551)) (node (lf 1523884) (lf 8043681219631762702360) (lf 1523884) (lf 1523884)) (node (lf 51132458688581) (lf 10805641224) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056435) (lf 738667307118805004) (lf 2056435) (lf 2056435))) (node (node (lf 9961593105863934074890) (lf 819741998096760862) (lf 9076843010646034153510) (lf 9961593105863934074890)) (node (lf 3691307031) (lf 8043618172535514284062) (lf 3691307031) (lf 3691307031)) (node (lf 14698602643) (lf 137449758998550) (lf 14698602643) (lf 14698602643)) (node (lf 140754468946140) (lf 76973599457292) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 50029725442059) (lf 1080966172667043898) (lf 135253487173706) (lf 50029725442059)) (node (lf 4228243487) (lf 9372026947921477763116) (lf 4228243487) (lf 4228243487)) (node (lf 14967070875) (lf 1044943976006484038) (lf 14967070875) (lf 14967070875)) (node (lf 3326229) (lf 9224281842053018107918) (lf 3326229) (lf 3326229))) (node (node (lf 160532187676709) (lf 7896026197850478526480) (lf 160532187676709) (lf 160532187676709)) (node (lf 113812943986823) (lf 8855355999663247949896) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990885) (lf 6051225685288554807304) (lf 1990885) (lf 1990885)) (node (lf 3457353) (lf 127551134302230) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110511187435657) (lf 783705504496336912) (lf 9224254832549881741348) (lf 110511187435657)) (node (lf 11879702695) (lf 7526983236581629083676) (lf 11879702695) (lf 11879702695)) (node (lf 936861435992506508) (lf 891801246301208588) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1684415537855774774) (lf 693631315676971020) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1187857) (lf 927833887450095656) (lf 9224263857341322543172) (lf 1187857)) (node (lf 3825541145) (lf 8855220874082240544808) (lf 3825541145) (lf 3825541145)) (node (lf 14564368581) (lf 1157560354500165658) (lf 14564368581) (lf 14564368581)) (node (lf 2105473) (lf 78073110380558) (lf 2105473) (lf 2105473))) (node (node (lf 120409073868947) (lf 1080977167783411779) (lf 16509747316) (lf 120409073868947)) (node (lf 1564857) (lf 9371765743541136310324) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 1107996569813041226) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 747682203089190934) (lf 3522845) (lf 3522845))) (node (node (lf 161631296618535) (lf 5829873772398985314328) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259986953) (lf 9298239989218691383372) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 738665113464373256) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359063) (lf 738675008532152346) (lf 3359063) (lf 3359063)))) (node (node (node (lf 15944059559947) (lf 819738699561877528) (lf 9224416962136467374116) (lf 15944059559947)) (node (lf 11879702697) (lf 9371765730346996776988) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378728646) (lf 1157515273717448718) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 136905775456473) (lf 7305658327697637818380) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7674638256168252833928) (lf 1116987273641484332) (lf 1107993268392460356) (lf 7674638256168252833928)) (node (lf 8254873627) (lf 9371765736944066543656) (lf 8254873627) (lf 8254873627)) (node (lf 16577650887) (lf 1157562554194542628) (lf 16577650887) (lf 16577650887)) (node (lf 3285391) (lf 7305649321597894688782) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939724) (lf 1117024657037197379) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 8043618185729653817398) (lf 581699) (lf 581699)) (node (lf 6375989279) (lf 2105460) (lf 6375989279) (lf 6375989279)) (node (lf 3457321) (lf 90167738400790) (lf 3457321) (lf 3457321))) (node (node (lf 1384489) (lf 6346436649659320827928) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 9372081009808703979598) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063176) (lf 7453376393276635529224) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309923) (lf 882790196608270362) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 11074084997) (lf 3162487) (lf 1044919783730774042) (lf 11074084997)) (node (lf 128105521160357) (lf 7379517368183718068248) (lf 128105521160357) (lf 128105521160357)) (node (lf 99740291233317385855918146) (lf 725164211529007112) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429734148749316948012) (lf 6051171644292049518604) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 918828892453732493) (lf 918820090991370268) (lf 108862791794726) (lf 918828892453732493)) (node (lf 7852171301) (lf 7379508364282998194206) (lf 7852171301) (lf 7852171301)) (node (lf 14027432137) (lf 107762944606230) (lf 14027432137) (lf 14027432137)) (node (lf 139105067032763) (lf 9224263826554996965388) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 5972893719) (lf 1144013269854871604) (lf 1107994367904088134) (lf 5972893719)) (node (lf 12685058205) (lf 9297969755648862617644) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 107762944933956) (lf 14564270233) (lf 14564270233)) (node (lf 3244303) (lf 9076680867865308987406) (lf 3244303) (lf 3244303))) (node (node (lf 270367) (lf 7895918111459421437968) (lf 270367) (lf 270367)) (node (lf 1026932878649892996) (lf 9298276005921082507318) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1810641) (lf 8559928836122088685576) (lf 1810641) (lf 1810641)) (node (lf 3195205) (lf 108858899480598) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926016521) (lf 3309947) (lf 8560036937906308562980) (lf 40134926016521)) (node (lf 59926403915789) (lf 9371864807339775852568) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1107974028146950152) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329169461) (lf 909804095509020684) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938927759) (lf 927828389891956766) (lf 1107976775717978150) (lf 96217938927759)) (node (lf 65424633159703) (lf 7896107270340352737310) (lf 65424633159703) (lf 65424633159703)) (node (lf 119861130461330) (lf 891801247240732698) (lf 119861130461330) (lf 119861130461330)) (node (lf 140754468700348) (lf 135249326424076) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 50031738740763) (lf 954873077803057219) (lf 9224480033421971603530) (lf 50031738740763)) (node (lf 12819325103) (lf 7896026214343152943150) (lf 12819325103) (lf 12819325103)) (node (lf 16846119067) (lf 17248600134) (lf 16846119067) (lf 16846119067)) (node (lf 3277079) (lf 9076842997451894620174) (lf 3277079) (lf 3277079))) (node (node (lf 99517145063557) (lf 8043618164838932889616) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023109831) (lf 9150512912042392404040) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241445) (lf 7453178234893030866952) (lf 15638241445) (lf 15638241445)) (node (lf 3195211) (lf 135247849947158) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7379382255801213173892) (lf 954842291477438480) (lf 108862657576996) (lf 7379382255801213173892)) (node (lf 12819226767) (lf 6641584557038233780252) (lf 12819226767) (lf 12819226767)) (node (lf 1695823) (lf 88520082161676) (lf 1695823) (lf 1695823)) (node (lf 140204310323383) (lf 9224065668171392303116) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 82209907429036952849072140) (lf 1116985074618228776) (lf 909834884653596740) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 7527082322370501181480) (lf 12416639145) (lf 12416639145)) (node (lf 48934106488855) (lf 891802896977936420) (lf 48934106488855) (lf 48934106488855)) (node (lf 1056881) (lf 6125012664882062114830) (lf 1056881) (lf 1056881))) (node (node (lf 981886983818403986) (lf 1080980466318344259) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548473) (lf 7600977391653600460852) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 15570575464) (lf 16980353237) (lf 16980353237)) (node (lf 3195173) (lf 1044919782924828694) (lf 3195173) (lf 3195173))) (node (node (lf 96218610196615) (lf 6715317487938654404632) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754491495030974873608) (lf 9372081008709192351820) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1621357445551554600) (lf 747672312182259720) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3318163) (lf 9224110711864247484442) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42334217707533) (lf 927825091357073432) (lf 1125990074984267812) (lf 42334217707533)) (node (lf 11879686289) (lf 9371864809538799108124) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378695822) (lf 891801246435426318) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1153058410315055288) (lf 91268860657676) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5704687641) (lf 819750794189783086) (lf 909835983628353606) (lf 5704687641)) (node (lf 12819325083) (lf 9371846801737359360040) (lf 12819325083) (lf 12819325083)) (node (lf 5973401685) (lf 1044926383820439590) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 90169483231246) (lf 3350935) (lf 3350935))) (node (node (lf 34636696870935) (lf 1144050653250650179) (lf 34636696870935) (lf 34636696870935)) (node (lf 11953868503918762827842) (lf 9150485880549023481910) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 17114587355) (lf 17249026170) (lf 17114587355) (lf 17114587355)) (node (lf 3506479) (lf 909818389160312854) (lf 3506479) (lf 3506479))) (node (node (lf 57727112241161) (lf 7527028270378879615000) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 9372026971011221946454) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579047833768) (lf 8560199052099731406856) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260777) (lf 9224254827052323602458) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 13221798021) (lf 3342711) (lf 84670180851738) (lf 13221798021)) (node (lf 8560081976655523119240) (lf 8043600154838469885976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99740291233317385788735498) (lf 1157532865501102088) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161131920359472) (lf 7453124193896525578252) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 17043571204107) (lf 981870486714081308) (lf 909818391442309158) (lf 17043571204107)) (node (lf 12349513892) (lf 7379517371482252951582) (lf 12349513892) (lf 12349513892)) (node (lf 14027399313) (lf 141302814277654) (lf 14027399313) (lf 14027399313)) (node (lf 1144052860663316666) (lf 909804098328018956) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 118759605141657) (lf 954863182198366262) (lf 127556905664586) (lf 118759605141657)) (node (lf 16980091037) (lf 7527172396562072010796) (lf 16980091037) (lf 16980091037)) (node (lf 67626072629275) (lf 107762944999492) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440913) (lf 108861181181966) (lf 3440913) (lf 3440913))) (node (node (lf 1319071) (lf 7379454313390888255504) (lf 1319071) (lf 1319071)) (node (lf 47834058006599) (lf 7896134307331279798330) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 9076437670186895654920) (lf 2105561) (lf 2105561)) (node (lf 3342661) (lf 1044946171204288534) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188989886728896521) (lf 3359103) (lf 9076545771971115532324) (lf 1188989886728896521)) (node (lf 11879686309) (lf 9298122867041077215256) (lf 11879686309) (lf 11879686309)) (node (lf 114912724082829) (lf 1157503178955145228) (lf 114912724082829) (lf 114912724082829)) (node (lf 1675407238955171892) (lf 76973598752780) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 113810124955783) (lf 1080950779504255006) (lf 137450094542886) (lf 113810124955783)) (node (lf 1107989974287311014) (lf 9150512888952648220702) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1744981) (lf 1044919784603189274) (lf 1744981) (lf 1744981)) (node (lf 115457138711704186634616894) (lf 693632409685639182) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10404369013426501148682) (lf 1135017065582231619) (lf 135255500439656) (lf 10404369013426501148682)) (node (lf 12819292319) (lf 8855364992568851546158) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 1126008766681628705) (lf 8389369947) (lf 8389369947)) (node (lf 3424537) (lf 1125977980356362254) (lf 3424537) (lf 3424537))) (node (node (lf 810742502202318980) (lf 8855337954478412857360) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 963883583378350214) (lf 9372026963314640552008) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15638257863) (lf 693629117190586376) (lf 15638257863) (lf 15638257863)) (node (lf 3391821) (lf 16778215446) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7379454317793767399556) (lf 1134986279256612880) (lf 8560199067492894195748) (lf 7379454317793767399556)) (node (lf 7583703087) (lf 7379481341585722294300) (lf 7583703087) (lf 7583703087)) (node (lf 12322848423588720623686) (lf 88520082227212) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 9372063017957968232630) (lf 7453223273088327909388) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 97316511015053) (lf 819749694678155308) (lf 1044942873474957380) (lf 97316511015053)) (node (lf 12416622745) (lf 8855247895680004816936) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856315822150) (lf 90170758889508) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2105585) (lf 8559982882616152113166) (lf 2105585) (lf 2105585))) (node (node (lf 6241361947) (lf 981902372551442499) (lf 6241361947) (lf 6241361947)) (node (lf 1515697) (lf 9371864822732938641460) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 1157562558757945448) (lf 16980353181) (lf 16980353181)) (node (lf 3326245) (lf 1125984577425457174) (lf 3326245) (lf 3326245))) (node (node (lf 100617059360903) (lf 6198817661073102192664) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125765) (lf 8855401038958056620110) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789388489) (lf 7305793433487435923464) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473761) (lf 8560036932408750424090) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9887797121271134789642) (lf 1080947480969371672) (lf 1107975676206415908) (lf 9887797121271134789642)) (node (lf 16174686353) (lf 9371927859933582409756) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 88520216379406) (lf 7583965263) (lf 7583965263)) (node (lf 69827377979499) (lf 7305793435686459179020) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 151738242203676) (lf 1080959575597277230) (lf 9224281872839343685702) (lf 151738242203676)) (node (lf 1548349) (lf 8855364989270316662824) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 17248337958) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 7305658328797149446158) (lf 3514795) (lf 3514795))) (node (node (lf 34636696838159) (lf 6641512492847125954576) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857246274) (lf 9371864823832450269238) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14967038111) (lf 5682227753418909384712) (lf 14967038111) (lf 14967038111)) (node (lf 3277107) (lf 91267250044950) (lf 3277107) (lf 3277107))) (node (node (lf 89464347826477860678565896) (lf 7822194189957278826520) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560226109437932765320) (lf 9298276037806919712880) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255266891) (lf 9076707886164538376200) (lf 8255266891) (lf 8255266891)) (node (lf 3342701) (lf 108861986488346) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 13355786375) (lf 3449251) (lf 135250265948186) (lf 13355786375)) (node (lf 12550791341) (lf 8043618169236979400728) (lf 12550791341) (lf 12550791341)) (node (lf 14631403723) (lf 1044923633363648520) (lf 14631403723) (lf 14631403723)) (node (lf 140753663295664) (lf 639588120685297676) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 43433863553039) (lf 1144000075715338268) (lf 9224281855247157641254) (lf 43433863553039)) (node (lf 3825655831) (lf 9150404802561591132190) (lf 3825655831) (lf 3825655831)) (node (lf 16309248213) (lf 10805477398) (lf 16309248213) (lf 16309248213)) (node (lf 68727732084797) (lf 127552744914956) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 17044376608779) (lf 1144014369366499382) (lf 13556875338) (lf 17044376608779)) (node (lf 8523341883) (lf 9150539918246993887276) (lf 8523341883) (lf 8523341883)) (node (lf 14832853147) (lf 909835981346619425) (lf 14832853147) (lf 14832853147)) (node (lf 3178773) (lf 909805197302775822) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 6715425569931664982032) (lf 1351717) (lf 1351717)) (node (lf 1468220762355195970) (lf 9150566947541339553850) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9445732885817342951584) (lf 1044909887320145928) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3293511) (lf 1107996566926999574) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110510650499207) (lf 684626312694005776) (lf 8560172045895129923620) (lf 110510650499207)) (node (lf 12684992653) (lf 9372080980121890029592) (lf 12684992653) (lf 12684992653)) (node (lf 114912724033677) (lf 1157515273583230988) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528440148023) (lf 7231817308207136849932) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 927828394321764486) (lf 774711499381112872) (lf 8560181070686570725444) (lf 927828394321764486)) (node (lf 135252682399910) (lf 9372026940224896368670) (lf 135252682399910) (lf 135252682399910)) (node (lf 6241820741) (lf 17248239642) (lf 6241820741) (lf 6241820741)) (node (lf 1153061709118619870) (lf 909805195020648462) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 120409073885339) (lf 1117004865827602499) (lf 16509747308) (lf 120409073885339)) (node (lf 17114325151) (lf 9372026949020989390894) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 111061479817290) (lf 6241820701) (lf 6241820701)) (node (lf 3244315) (lf 1107963581578510350) (lf 3244315) (lf 3244315))) (node (node (lf 1026919682631049348) (lf 9150512881256066826256) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 9371900864724097204300) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 7231862342004387381256) (lf 15503777959) (lf 15503777959)) (node (lf 3359055) (lf 7231862351899992031258) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1812062219) (lf 756688304778575896) (lf 9076707901557701165092) (lf 1812062219)) (node (lf 3288670225) (lf 7822230220953321111580) (lf 3288670225) (lf 3288670225)) (node (lf 122609439695047) (lf 88520215674894) (lf 122609439695047) (lf 122609439695047)) (node (lf 2039929) (lf 738667312487628812) (lf 2039929) (lf 2039929))) (node (node (lf 6493974569610265067656) (lf 927836086473351212) (lf 1126007667170312260) (lf 6493974569610265067656)) (node (lf 16711622809) (lf 7896026211044618059816) (lf 16711622809) (lf 16711622809)) (node (lf 16577667287) (lf 90170758955044) (lf 16577667287) (lf 16577667287)) (node (lf 3219847) (lf 9076491716680959082510) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 1144031961552699459) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105521) (lf 8043735278220454035508) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 17247928428) (lf 6376054863) (lf 6376054863)) (node (lf 3260711) (lf 909817289648668694) (lf 3260711) (lf 3260711))) (node (node (lf 1035927981531660455) (lf 7526983234382605828120) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107668906183) (lf 9150666037728258162766) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 107761266884616) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162467) (lf 9224119719063502241818) (lf 3162467) (lf 3162467)))) (node (node (node (lf 112711552868493) (lf 711654507528044572) (lf 882796793678037030) (lf 112711552868493)) (node (lf 20535754804) (lf 6715371534432717832222) (lf 20535754804) (lf 20535754804)) (node (lf 5436448785) (lf 141296774578190) (lf 5436448785) (lf 5436448785)) (node (lf 68727731871803) (lf 107761535320076) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47832447049751) (lf 819754092724666420) (lf 9224416980828165046342) (lf 47832447049751)) (node (lf 4094009373) (lf 9371909852132142661672) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 1157560355305472038) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 9076545759876487626766) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550765582) (lf 7895891089861657165840) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125908377215173) (lf 8855392018564662329398) (lf 125908377215173) (lf 125908377215173)) (node (lf 778321) (lf 8559919828922833928200) (lf 778321) (lf 778321)) (node (lf 3350935) (lf 1044942872669356054) (lf 3350935) (lf 3350935))) (node (node (lf 128104447402149) (lf 7379508360984463310872) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 88519813898248) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 9127690248) (lf 68726792478797) (lf 68726792478797)) (node (lf 3441009) (lf 8560199061995336056858) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p39677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16441b0835b06aa0de45c0811b143603b492d42338da21b545c886d7171a1b4c5c9835f06b62df42e185c715ce08cc612821d0c0e2c4c0d48b470c5630b2119c6d10dae2e3436a8b9116fa171c57386d317261b1c932804b0092286c4d58193090a08cc5bb860524c60194069871b0dee201430a52638da21b5c5c686d317261814628806d24c508ce36886d7171a1b545c88b7d0b8e2b9c02489ab0096286c9349265046648fa931d24114cd08ce36886d7171a121436a8b9109fa064c3698b9300ca034c38a87170e321bc437986f50e8a1dac39b87850fae04440bd8a67010e2c4c3038301046505ee36986d117261b1c2c48361069a150c181858102b60d0c0bd811d030e2a8a5bed25716fa498c93052578da21b545c8859706c20d6c165926924ad2df636886d517222e043698b930c5230b436886d517222e0427b86d3172618a43638665103a1bcc38b86d7171a2df43028b770c0e2c4c2cd859124ca497c22683ed1aa9497e032807f1356065492f4b7d8da21b545c886d7171a1b4c5c986c7184a35341f183ed24ca2df43ff86f3103a49a49338b810c5213dc332526ba2e61e62934c2c905962b9c0258a1aa4cf30946a683ed24c12df636886d7171a1b1c2cd85910b12186423e8477090a2ddc5be89ab089a0354237526584c2098c57380491355498e36886d7171a1b4c5c9837916ee181461283ed1a9949862cb85910995497e24280d2a4bb132c5c0525b94ce021c0b446a58606150c33286a524b3206c419c8351065495e08d8a1aa4ab166c1b0835f00fe039a929c36f0f2e1d5c0d352518eaa1e563e78794a49b49345a3524f8c560a24670524d83520a42925d1e9103549261b992478b461e34922c8270fbd490e2cb836106b6045a91fc6d1248248fc53352418b220d841aa8168a47f1b442cb836106b60d5414a8117168e03ac50d523d86aa0d348c482f4a4770da40308412a3931d6437ec8270df91d8e3b191c9073d48e61538776a46f03a40055235851e069a919c6d10af2167a918c26d0352084a2acc6cd09e615642c0521389e61b3416083210c7e0d0c33192130f05489e2479226a45f1624237522d869a16240c4413b8276002a915c19902c920de2c086b7106e1f42912c1990a964892914c19906120cb41b1522786f20fd2912c56d0b3d485e244856d2442485c2cf84190a0e0e4a310c6d7092a1882622cc43188a0d8a911c6d70c4148862a285470725487e20c8468a42f122490b859ea43b12bc25886270a652a2e90e809f013a2a2a90ecaad01362cc290dc213043a48662dc81e4a417482c1a1521787ae11a232dc3a70015195e32b85a90cb5485637c87dca35f073415a472ba35e1caa909c6f3103948462c08745106a1f4a907c1990aaa021c0b347c3906a1f0a3ecc6f70fb21602906c58508d1482e3c08837907220da904c73d240f20a43955205843600941fd473f90261cfa901c5ad072148062f28672a3ff09b418681a9187f30fc61e836299cf33946738362a3fb188c2d551fb835247e61868292a3ef16c422141138336044a0c1c197030547d6283848f06f20ff28f9c5530d5d47c60cb819b13ad47be0cd8118a3db065c19881828ebb02a43ae91eb90261c3a3bec8390ef91aee36486baa3d320d43a251e7868620044018784a3cb20d43fe482b902620aa8f1c3d90769478611e80888f8f20e43e347bf8ff620e43df47f3904e1fca8efd1b3038d47763f085a2a3b7139c32c51d98ebe1cbe3fc872e828716241b0834d0286061a8ebc35f06aa005c00a8240a3ab166c1b0835f00fe038a8d3c625234d474e3e7879ea3a3006c05f51cfa31e1d628e6c6e10e7d472e0b58136a38b1b5c36a91c48ddf1bbc3b151c98dde1e828e1c16d026e02a439e870d90521c328d2c36708aa470a3bbd1a503951b9e3bb86e70dcb1b9400151c78022002a8d1d1a30f352e2e36b86d50b92172c5c551c58b92172c5f651c38bea45e23d8c8130f61462636986d12312189c34951c186ee46fe3c686db0db31b6400151bd8f1a209c3b847578dde1d5a8ddc01508760e4a8dcc05b22cd46de1ad8355052945a60019169034d1c7e413871e826b016c0aa8134a36b0f642f351b38b461d6c41487e0a3630aa48ca51af90521dca8d6c5f51ab546ae15491838b46460c14151a9802a002a8d3c6d50da20d6c1a682b50ca9462636986d10c4e1a542959188a34b1d6c8d1c6df0ee60a0a8d0c15501ed467e13e81cb233b45443b9519b84fe46663b991978dbe1d6c0e45195854e32928c9c2a905051f963f285a2a3231dc48c7c8270e9946368c591830b45462e1458280a31346246a14707904e1c1a8a9d1530f6146261718d5b0bea0da46b39187851a46162d1828123071f948c0c7f90eed1b8640986e0a2ff00fc072517d81aa006c060517b8b6a35aa5f2c63f17c945e68ab84168f671f3c3d946e3882a1ec437191778dc2000a8abd1570f6145d68ac87ae8f5b1eb48b9c8270f1945c636a86d109ce194a8b7c3690b4545b60e5915fa2be1d6a375c5a30fce1ba637586e9000545ae00191698e9a209c36c516782aa01da8b2c01b0015458e1d091618f36457e36f86dd8dba000a8aec5a30742456e3f0915990521e6a8abc6e322ab1f8c2d1515390261f8a8a8c8290eb5453e1e18d149a4b0d9c1b48d24a29b120413085c90c2d) (ReplayFast.packedGroup 6 0xb1433249ab943626ac68383c71a190e6667d835b069a328415a839895df1b5c3688aef0b8a2bca577c6d70da22bbc5db42fd8b8e0bf25c6cb570fa12e063a4817c96af20e43a44b478ee620464148810963b0b9c8c14a2f86be0d540458240943726ac1e48a1a8fc31b5c36986d10fc228bc5fd4af38b962c0a577c5c715dd29be0178c2094cf1b5436986d117fa18fc5f94a2f8c122caa3f0c6d70da21f8250dc3c51a5126ee36b86d50bde1b445fc8a3b16062edc2e5803118411ffe8ca8cfe8fc318143058b26846b1b443698bcf046a1b545e6835b06aa0a4c9278b568eb70fb41c746db86ee185692881a487330a9c0bd42fd8056308211ac6d10daa2f343698bcf0dae2f2417e8013046a2bcc2e38399163a06ec30385af1a990e6611e82fc84bb0e648ad85a2846b0bf4032819f0da21b545e686d3179e1b5c5e486c70c2a2eac24085c5046a2c740d481ad16ae18ac6aa86db0bcd08d612e8607060208d430c91e50ed51856368875b009218544dd475b85fa004c368859706c20d6c30a89bb0eb629bc04881a90fc22d5a3adc36105fa1b443698bcf0dae2f242cb835b00f62c743038c25023632645174615818e0bf4009861485fb1b543688bcd0dae2f242cb859106c20d6c1aa82fd0b8a171c5d58af30eb606a45ab8169168d1f8608d80eb145d1e362cd859706be0d6c02092048ecf009410d475b8da21b545e686d717920bf42e28bab0b8e2bcc36f89bb0da62f3c2c8836106aa2c743038c5100d61d6a36fc59b06c20d7c02480e685fb1b442c8836106aa1b7c17e875b82d229ba36fcb810da21b545e686d3179e1b5c2cd85970b220d841af835b15e617bc36f8629177e132c1f680e7023626ec517802b184a462434e8c328dbf2e0436b86d50da22f3457982c90bde067c36883610b2e0d6c36f89bb0eb600a4533475b8dae1b445e4848504c21b1c0fb87650de61ffc30b46df8dae1b445e482610daa2f34363859b06c20d7c0738029008e07dc517876709fa1bd4410866485fb1b4417e8b5717021b4c5e786d71792166c1b0835f035206bc1088b1d01ce286c4dd45f98b5e1b5c36a85b903fe17a217ec6d50da22f343698bcf0c56357c5c086d50da22f343698bcf0c561b5c5e485f912861b6c17e85a28db70d6c1a685b90b6a33ec6b882b7055205ea17ec7e10dbe1e6c3ad87df0db61e3436a86d1179a1b4c5e7862b18060bf45c085af12861b5c5e4859b06c20d7c2f485e703ce08440ff83bf01ce33ec4dd81c70392098c1b992131a320e7c1ec8d3297031b4436b8bc90da62f3c6a685f912861b545e68d550c561a746ab86270da61b4434a82e323092dde923837696e31f7c2d14b4794de03ac517804b02352c4e2d191530825299e0158a6695cf49440d14a67823628ba50dc1530456181c035809318a117c636b86d51aaa338410885ef8be216942f749ab9836305c1e18c20903719941e987fd90421d1640187a68df3004c00546f1802e004410e46a586be0d6c10a821b0467003c8b2417b8dae1b5436986d10d8e165c2c88b93171a2e441198b71090213e42e2881b02f62c4c12e86070c321ffc37987a50d4a1be41e946a58d4a01943689243143608cc5b8859b06c20d7c014802d01ce26aa352c6d10dae2e341198b7109021b545c885c50da62e4c0bd8b130c0e1b1c12e86190ffa1bc43b58d5f0c562d1c180835b06aa08d40cf829a82f71b4436b8b8d0daa2e441198b710b8a1b4c5c9835b06aa1a943158b4702f62ddc3028d4d05361b5c36a81b5035217c237cc36b099505ee36886d51722490c50d82cb032608cc5b884f90dae2e342408b810df20194043807f14ce26ac131925f0e2a1c5c38c86f10de61bd43a287370f0a1f5c0bd81108df32e0436886d517221b4c5c986a50c562d1c9218a1b05961b5c5c6823316e2171427c84810b3616441af8355089a09041b5819f03520f4c57387ab04c207dc37c87688d4b1b4436a8b912486286c16586d7171a08cc5b885c509f212043698b930d8e166c2c88d5f0cca18144108b770dea1e9c5c083d30d4a0dac2264b818da2490c50d823316e200a4016925513551bde10881ba8d4b019436886d7171a1b545c8823316e2171427c84810d8e0b2c332881d0de61a940c9871714ce01ec4d5826301a51a9603286d10dae2e3436a8b9104662dc42e284f90da62e4c36386a50dee18144d5807f16ed206e36886d7171a1b545c8823316e217143698b93170218a440d924d002a48fa926d2031aa9206e36986d117261b545c88b810c521b5c5c6823316e217142cd859106b60d5492b8b77089a01946af8607162601fc04389ab14ce206c16482c5249a2b9a92bc60506da344230ac23d011908ce11980290b2e1b4436b8b8d0da62e4c30a8b770c0a0d841ad811b143632660858c988c2b18546af86d10daa2e443698b930b2e16443148b8116fb0de42654615846600a436886d7171a1b4c5c9859b0b2e16443039257162649544d58615089a0ff403280870b86299c40d925c8def1b4c3688b930606150c36b8b8d090a098c0ca86d517221b1c1b086f690371b4c3688b930606150c36b8b8d090a098c0ca86d517221b1c1b0862909ee1bde332881b103a1bc437987450e2e1f540ad80cf0b0204740ba8095245a2a8a30ac6d10dae2e343698b930c0e2c4c11980290b2e)) (q (ReplayFast.packedGroup 6 0x2d943168bea807f1b4c3688bbd00520d842c4834d03162b049218a3f0232355463a803f192d046636886d3248628fc5de80290dae1b542f7821102321b4c36886d517fa0b2c05586c70b2e16441ad835505362d94147881b06d603bc59341198da21b4c9218a3f0b120d341b0818b15822ef401485f11912319c01fc1790f4d00ee36986d10daa2ff405583610b3616241a6803f177a171408c8029003e062c5608a3b1aaa31d464b81790f4e28fc01d89c5013a11bc5f347a7831e1b4c36886d517fa13e405585c509021b1c2cb85910b120b2c07d8bf309d618e4331881d1042207c40187d50f4e16041e984c106d62c9e2658bea94771b4c3688589069a046400e801f0b360d7c01e89c5135711bc5c041198da61b4401f8bbd06c2166c2cb858906be0d6c1a680e5138a26ac0128119031628fc560802d1816026c1298b40935702ac36986d10daa2ff401f8bbd0b8a166c2c48a3b18ea34a44d58d3d08d211545f34a3b8da21b4c2cd835f06c203944e2803f0dae1b542c4834d0bde11bc5df8b6293571b44369859b06be0d8407289c501561b545fe803f177a17140028c75184228ec4d580c90b620e3c21d8c4c807f00fc5934b8184a62d8e36986d117ce2fbc5a04b278da61b445f38b27138a0d842c4834d03162b0404e8c7a967f1f6c38d4b2786c2166c1af917e807f166c2c483a708dd00f636b86d506c2166c1af80e5007e00f42f74b03831605e45604abf86c2166c1af80e70036038a55ec4eb17e52aae24e800a94f31b5436885b50ca51e1636986d106b60d343c24a77801a48da17ec2fd161129be006800a94db0b241658b09009628fa40dc4810b8a13e440d478585721e12533c52d083d1e163c28b92949b16d42d545d58baa16aa51dc0ab0da61b442cd859706be0d6c10e83fb16121bee5378bbc846b1bec11a49c380220f6c1c747858da61b44533878517e526ee1de83b70b6e0ff240cc6d70daa16dc2f447e187b6014a3c2c0fd19491dae1aa834d05e9033e0678a7714da04bc52640cf819e2aac0918ba28e6f16fc129471788c2108230cc5c70592479c30c471587b60142067c12902422af2055c6d70da216441b083550156033c0b48a788df71f8462846f583ba1bce1ad834d056a16f415c457f8942107a2b3c5b10721033e36886d7019e46dc5b140cf8da21b5c0759243147502ae36886d7236e2d8c06780ab248628ec0758a79068348dc2c8836106aa0592191c4e705710c8640f873684ab2e4469942318f060d0a09cc59106c20d5409c8164819f1b4436b92431476165c2c8835b06aa004c00a84cb05362fa40778b62817316b42f340ab993a1b4436b80b9248628ec06780ab157e00841ad834d182d033e36886d50dae2fe42cd858906c20d7c1ad834d01ca007401f803d03162bbc2f78abf182e325a05cc6d10dae0d7c1a689c3137602e4014801b003e00740208bb70906033c2e1823104a62cfa118c6d10dae16241a6836103162afc36a8bf9248628ec16584fd0326019436382550136034c6308717179a1bcc31c881d0cc5033e36886d7138626ec05c8041176e120c00e802906be0d6c10a819f0da21b5c9218a3b032601943698bfb047a2c9c180825b0462034c3b588350e2902e636886d71386490c51d80b9176e00b461440b993761b4436b89c30daa2fe49218a3b059613f40c986d317f61b1c2c8836106b60d543c685c31792025401080b917c211e41908b3f016a2afc2b380cf0682096c593923116c618ac075866514f220640b286fb023a2e02067c6d10daa1b5c5fc924314760b2c27e819300ca1b1c1ad834d019e1c5c37a86f3064615fa190c6d10daa1b5c5fc924314760b2c27e819300ca1b1c1ad834d04aa033c38b86f50de60c842bfc81d02f6198c31c82bc81732f24010809513761e342e186d10dae490c51d89c316061b545fc82cb09fa064c03286d317f61b1c2cb80b701722afc59f832704aa1bd406780cd0afe11fc085823502fe489c3a48be90df618a440c86648deb1b4436a86d717f20b2c27e81930da62fec363835b0e2e1c6437986f5103a1e1433283430c560c045b19231164d2f2636886d7248628ec4e189bb1606166c91789bb0da21b5c4e18be117922cfc5f7c09f18f52f261af834d177f073c1294b038012001436b86d10daa16241b0835f06b60d3401180250316086c1098abf0b6e16bc5e485e717de196c07d8be1013a31824ddc6d10dae270c0048005248628ec0c98065160600ac12f8c031376306c379871701a6033423c809517c2196c5df4c1b84be00ac36886d50dae2fe416584fd03261b1c2cd85970e6e1d9440e811118360fec2e181f50cc6070431c8bcc9837002400286d70da216241b0834d0cb6008c5f08c0b0316027455f4c038da21b5c4e18b0304be490c51d802b0daa2fe416584fd032601942c4836106b60d3400d801f003a062c55f8c0301a61c5c37987370222305e07c82b502f5300e36886d70b36162423c846f17c12f3636b86d10b2e16241ad834d09d60af45f780fd02f52f2636b86d10b360d841af83b1003e0eac5f080e5176e270c016809d18152efe36886d70b360d7c1b080e51386165c2c48479090611fc5f08bb7046a11a421d83f497570644091855d2422056a39dc8230fb61cea5c8cc2d078a3462537c5c914dd2bce010800a9437) (q (ReplayFast.packedGroup 6 0xd6c1aa803f0016008414a80d30731024e3b181c8807f002401f86d30da20d842cb835b01260fb408d8a3f02322fac076834114f50466251849d14f21e12049c03f0b5a1b4c36886d70daa0d842cb835b0722179c2da849d0f0a045c51f403f8da61b4436a8bfd0156166c2cb835b06aa00fc08c8beb012617142e38bbd16120fec0258a3f01de05da049c6d10da604645f586d517fa024c6aa4119823200fc01d80950da61b4436a8bfd0156166c2cb85c50b8e2ef458483fb06f20e040208049005209845e7800b138a11f40ca80d10e3a1e2c3ee849d09422fcc5fa85350ab10bf6224838c807f02ac36986d10daa2ff401f8bbd0b8a00ec01182fd002e002c07480ab0da61b4436a8bfd177a171491e8cb90da61b445d282e72312355a12ac24d045100fe01d802307b600fc00b800b01d21b4c36883610b2e16441ad83550236059412a4047808e28fa08ccd550da61b441ad8355052a034e1468b64807f1b4c36886d517fa02ac1af835b043a2c242e382fc80771b4c36886d517fa02ac1af835b007e00ec069811907a631d42e285c7177a2c241ed821c87a71b5c36a85b701730f6405c42358b7608d208cc0d318fe00ec08c40d3807600fc06983d307c60f640fbc6d30da20d842cb859106b60d5414d811b099607dc5b243d381a600ec01f86d30da21b545fe80ab0b2e16441af835b06aa0a6c17e8b650b8e2c2410e83db0096132c0fbca3f01de2faa069c03b0da61b4436a8bfd01562ef42e280d303ee0bf66aa8cd50da61b441ad8355135507de05586d30da22ef424086d517fa13e401f83950b8a0f443d487db104600ec36b86c706b60d542db85e70b5a0a6c08c8a1b16c9034e36986d1177a0d842cd835f005203944e280c903ed01ee3128a788077067c01f86d30da21b545fe80ab06c2166c1af835b06aa00ec4e280e501c6003c03d8bbd0b8a17c417e85b1071e01fc14a81be80f71b4c36886d517fa02ac1ed83e300920bf458485c71aa900ee01f86d30da21b545fe80ab06c2165c2c8835500f6034c0b48a7b00760f6c1f184cb05fa2fac6aa8c5901e2171c0358b65161206a4595403b86c201ec00780c70076165c1ad8117009d034e01480ab090a098c0ca803f072a1b4c36886d517fa0194069871d0e321e2c40187dd0f561ce41e98bbd0b8a13e41e843d3805200fc36986d10daa2ff405586c706c2165c2c88589069a0f6c1f184cb17d613dc17e8c7f1aaa34642e384bf161216040258a3f05962c0c08842fd8da61b4436a8bfd0b2e16442658beb01270d6c1aa82c880f701ec0098092859318b40bb42358c4a45c2049c6d30da201940fb8bbd06c20d6c2cb811b147e031c01f803b0daa2ff40558591068229ec0768beb09960f6404982fc83ef1b44369836106b6165c08d8a3f0daa2ff4055802d03ee206c616407b8da21b4c1b0835b0b2e046c51f819f007e02ac2c8835502d229ec07680eb17d62d9426585b100f601ac0368b2b179e06a41bc8b0910321bea03dc36b0da61b4436a8bfd01560d6c1a68c0703ee00ac5de8b0906f247fc11a403f8da61b441b085970b220d6c1aa803f00f6046c0b48255947e29ec0758177852a2d920acc43b011501ee36986d100f629ec032859b06be0d8401f80e5138a1b545fe80ab0b2e0d6c08d8a3f02b205dc1b581f7177a095401580931611095601f8c2883ef13f42428263032a171401680d307a605e638e878b0f5505de36886d306c20d6c2cb811b147e164416441598da61b442cd8597002a004c1fa811904aa2ef203dc03b0da61b4403d800b002a020c0408abd165501ee1b0859106aa03a40b2403f80761b4c36886d517fa02ac1b0859b0b2e16441aa8029007e170c2e285c7177a2c2413083f3009601240228a3f138a064c16584fd090a01ec069871b0e3a1c643ed878b10061e1c3ee873902220564049923702c9024e36986d106b60d5453d80ed01d62fac5b28379053606a404941598da61b442c4834d06c2062c56086c70b220d5461b816902ee05e453d834302b2160203dc6d10da602ac36a8bfd007e17145de85c7161201244e2807b03fa1e9a03dc06501561b4436986d517fa00fc2e28bbd0b8e2c240258a3f0da61b441b0859106b60d540b4829b008f29ec0758b64807f1b4c36886d517fa00fc536803f04c207dc1f68a3b0da21b4c02389c500522074403878b0ed2200440188210daa2ff4363807b1612012c1088a3f09fa0464332481d81561b1c30b407b83ea07043d34047807e07dc1f686d30da20d842cd835f01c6011c51f881d24c22fac55e8b2b00f603b453d4abd8da21b4c5e780ab0c12357c40d8d10903b1b4c36885970b2201f440e4a3b8da61b4405583610b36165c2c8835f090a11f44e28bcf01c6011c03e8a3f103b29ec164c0ed164d07de01f826101561b4c36886c706c2166c2cb858906be0fcc0fb8617090a11dc23e89c517ce2f3c071843b08d107de01f8d5504c200a436986d10daa2ff41ad83551002201c401878b0ed2207451f804b16120b240fb819f13570a6c1478b64903b1ce44108c011a521b4c36886d517fa1b1c2cb8589059613f433181110c72135455e426181561b4c368826104c62c2402489c490371b4c36885970b220dac2618b268f4f166c2c4835f069a26aa08cc6d30da21b545fe85970b220d6c1aa829b0996) (ReplayFast.packedGroup 6 0x1da61b08079012a195c2df85890b3611bc379813f159248b420e86d7044a1da48ea809f014226444c685c9130d2ac62df85b90b36165c1f983fb137300748e3465780f202541af834d04a6195a3eeca9f013a26a23e6c6610c891eae558809d13711bce36b87ab0de6172c2e38bac8de71b5c36a8bdf0b922eba32bc7cd0cae16ec6b546578cae1f341148079012a166c2c4923d08de2b2409f8ac522f6354232bccf70f9a08a4112917b0de634bc1b385c1247a0b8c36a86d10fba195c1df84cd073e2b048d14ac98a5a1082410cb2d0daa1b4459d863d16711f3611487cd19ee18e41a6835b056e1b5436b85ef077e16dc171923d1a5e0d9c1548821099a2b241cf482182f603a42c4859b00f2025423786d5104204fc5bc863b16f52bde2cd8591157f08f422647cd84522bdc67b8639069a0d6c15b85a9247a1f346a880e909620aa43f483ad157e002a57bc6390b812bd62d48aef8da61b44576c52b0d252b8629582f495931e6c414877323251e76322879d102b1fe440a482d8ff220b2562c6d70daa2b1459c85c7166d2b0e1b08589069a062a0e9c5bd0b721b5c36a86d117ae2f745ec8d6b1aa218f42e38b7903a62bd251dcd6b055632724e2ca3b17b9208e2cd859706fa0fca3b4c6d50ed11f762c4859b00f2025423785b51aa21fa40e187ab027e027c050841d084247540a289868f571b5c36a87aa8f4f1b5c36a87dc827f04fc69747699046271456485c515851c6e36a8ae10daa1e9c8e28768827f11546a1407998f604fc010824d00f21b442d486d30d2a0bcc34983610b120d34295871b030e0312575c8290f362b8e1b3839c80f304fc2de835b06aa0d3463d824d15c6089411482f50572008400585bd0b7e165c2c481dd035613ac410807895c704fc1aa834d049a08a407482f495c31e9c5d985c715d91d360d381438b4649143a6413fa31204fc2dd85b70b52050c63d80230d4a002c3e684b1157e1b7e1a6835b056e1b7a55fc5970b220e0426547cd8b760d341ad82b70b6e0ea436fc7ff157d1ade2308c7a828704fc2d283610b2e0d6c1aa834d000e002463d86b702861f34230841d017e108c07484a705ea045c1db8227077e0a54115807f24aa1b7c3f081bd1a2a0d9468a8d6719ba130c14692528f9b16442c480e90a6519fe33f803b0f991ade2dd86b68f9b1b4c0bd867f0cf62e2235bc34d06b60adc1aa8d6f19ee35ac15480e905ea32fc173867e827f462409f45198a321adc3e687db10752b1e00b81ba80f3166c2c4835f06aa119c060807904811ce636986d117b62f7433c8bd48e33209c3a681a28e1f031c05f46e18b22162429986d70da6356c6a1870f0e321b8209fcc7b0e7204fa55ec44f08411ce62da8abd01d21a9439c86f315822afa411c6d70daa208a560ccf7054e327255fc7e91aa12af61aa834d05ea08a41218d6f19ee32fc64e82e7247104fe09f8c7a94f70bd4194c329045104fe69785970b1204fc12184eb14f30d341ad82b70ffe05ec3698d6f19ee18645c3867b0eed0ca61218d6f19ee35ac65f82a905ce1dda09fc34d06b60adc2d4859b0b2e16241af8355044a08a417a80e909d61ffc41084b508ce051409f80c3018a2afc00d823d00fe084c194876f9a5e18666b584d519390ca60bd86d70daa1b4c3638b8716f22cbc5c28b831536298c5b98adf08ee0ca412b818f0606181430c474b848a1d2c3ed876e94db19ec5c74a3f84861dda51dcb79143718f45ec48018dae1b545f6863d17051e9e36b87a68fff200464682ab0ffd1d2636b86d50da61d223d3cafb238a2ec2055c6d50da202ac57787a70b922eea4e2c5c70b922cd24d5c10b13d9208e59e8ac70b962cca410c5a90a5a12d240ec6d50da202ac5f885c715fd206e266915c90330d9c8b147e98dae1b543f48b8b16da171c5b7480185521ffa3f4c6d70daa2b8457185c515b51f8e8d981c88fbb2e0c56f85c717091eae57b8af90b8a2baa3d3c6d50da22bbc58347858dae1b5459c8b370b8a2cc23b4c5c515f91d8e3f485a28eb7003c005474997ee2c042e58bb48e73166c2cb83f307f61cde00d91c68cff1b4c0bd8b670cf22da201dc6810cfe00ea38ec5a5002a0e3a38dc59b0b1216fc233471998aa10b46ad4713962a19ec591470f997e145c6b746fb8fc645ba370cbc31782181c58c46ad951626ca02bc16d0152000c370870e80ab015c00280548d470c4c0b445f184de038a1fcc151096a15dc0c543f787ee16541fc4559862e1ab227bc487243d12fe24785470b3d0e6636786168683066c0c542c9892e038a0b4c19902d1098618186a283ef188c526417f802216b43ad41778b06161c22441658a0215cc244859e82730d5c1a38736823716045c6817e823313d41b683cc808f000c8e68130807f141408b403b8da21b4c08c81770076025436986d101560d842c88355007e00a400d80d500162714023819504c612140688a7b0e26059409d8139027a20e408e8ba515822fd43a4831d0aba05f201fc35b06aa1b443698597007e16442658beb0daa2ff416486d10da60d841ad8597023628fc616810b194105de01f800d002607da08cd241008e29ea069c6230d29011e01f86d30da2165c2c8835b06aa132c5f580f102ed00fe01f86d30da20d842cb859106b60d540088015002e05a414d811b008d00fe01d86d30da2)))) (q (q (ReplayFast.packedGroup 6 0x3860ce80e081bf067406f40e5833a0392071c19d01c5058e0cc816282c306640b041678332059a0c5c1970315061e0cb81868c3f1b5c30f461d8dae187230dc6d70c351abe367914c822b066c08a41178336045a355c6d30d5d19ce36a86728d531b4436246718daa19c2337c6d50cdd19b636a866c8cd71b543354185832e06120c4c19703111a9e36886c28c331b4436046178da21afa2fcc6d30d5511c636986a888d71b4c353439d8626483a0fac1f506861e0c40f8764856f0d0c2c092150f1109162aa844283af168c38c87de83ab1e041a1413f86861e2c3c440d380460ef2049c0d5011901ee238858708d500ee2cd858900f61b4404986250da61a4c2958467007a469c1a6803b06c2034c179818700f216ac2c885ad08860d541ad85af0526350c63d8cdd1ab634546b3828b027e075203dc6d5012600f436886250caa00ec03d859b0b2216241aa834d056e16ac2d68245073a11bc564841d08420bd422684a70452089c0eb86f4873b165c2c88355069a095417a80e90a5a1ce21b7c6d31ade33746ad8d151ace1a74261828f16c10ade0498245007617e4312803d0b5616b42c8859b08860d541ad82930da635bc6a18cdd1ab634546b3828b08521a745aa4245812600f48d34093a312024a0bdc0612349024e697817b0b12166c049846f06ce35bc51d836e82f70d6c1a682b902f507562148b4e82f71624049859709d616242cd846f0489024e3b48d2f02f60d541a680930a5a29ea049ccf70ffe35bc1a6835b056e0d9c01d803d0dae1b541aa867f05ea03a40ea85e70bd20efc0f386190125095e1b3809282f70d9c0bd8c7b027e35bc1ce881b0b361624233834d06b605ec15b824598f604fc3798d6a82f7166c2c484670076170c2cb84eb1a8635ac6b7834d06b60adc67b91b102f61ad404a86c70de629e430c84511002095c30b82450ff620e43b64739899612ca38dd1590e9d00ee01d8d2e86530b8c115822680770ca436a86d1007a189432984cd0da60d842cd8589069a00ec0698693234e0b8c17985150a56061c233807906ce327465f8d4300c631ec09f816d074204dc3cd88290e7901e61268021018900ee194803d234e18942d586d50da2194c2668655053a0d9c2cd85891aa235bc03c825508de31ec01d836f959232fc173836f230500ee1b38d43073a04fc03091830e7200ec20b40799ade0d9c1aa834d05c60bd48c180e9073a14b403c43298da61b44194871b0c4e2bb238dc71b1add0ca6194871b19ee1b4c3688d6f1a86189c34985150a5e32fc031876918f646946ad46f38de61b5436889c48e37165c2c484eb065233dc38d867506aa0d343b782f50452093411385890b3611bc20e91d506c2062463d8cbf05ce18645528b97013a26b23b7c59b0b122b243b4846e8e37350c1ce859b0b12119c1b3876918f604fc030881b0c321c6a39cc36722ad1c6e1b387390742145438d4769807a0d6c1a682b90d491c6e8ba84168e23090437ac08500151a96126802103c9195e179822880f30d9c2d38421083e12cc2278423070a12dc1d080791a290e762fb8d4281a71b4c36880d286530ca401e81c1234d0ca619480e90382166c2c48657159214b4237841f0d4a0e7436f4657a31235bc0e0834d06b60adc36a86d31aa235ac6b391b10cae1984536817a8caf34bc1b38d6b1a8617dc8d54329a47a07048c48328873b166c2cb83fb104645921b7c5f31ab5076e8ac877283ab165c2c485a709d612d20e9d161073902ae3e7871080f30f0c3cc917306dd010e26a83a0807b00f41ad85bf01560d7c2db821b003e0854007800b01d20d3403c80950fd100f601e80ab03a207542dc835f06b60d541128229008603a400581ab043a003412040438b12166c03c8095007a11bc05581d103aa16a436b86d50da61b441b08355069a48b40ed82f50d262bd409f804300162ac432b87850ed21bd2021c5890b3601e404a803d08de16f4253876f03a500f603c80950b3616241af834d08de094c114803d027e2b2491e403d80f202541a685890b3611bc1b087ab103a03a45648d251a5e45ec0c58079069a0d6c2da82b7012a0d7c12980ab03ce1b5436883610b36208437983a10f3e1f3c3b0803d04220394021403d869a0d6c2da82b700f202541af8253104202ac0f386d50da2084c01e80438e361bd431e81c919ed00f60558079012a00f4021800a903b0d3403c809506be1fa6129923d04511eae03c8095069a0d7c1298229044a16242cd846f01560d841ad821504361fa411e81ab01c648f4074800b00821eac3c28d508f571b5c36a87ab0de91fa603c809515851eae6a887698ed2026c4d985c513791da655a85c515591c6e55c809b13811bd655b809b137d015e02f80568de71b5436886f317ca05ea379c63b0c822dea32bc3610b360d7c072800d01c502ae32b85b9015635420edc5b91aa102ae32b85bd1ad6195c37a81db03b216fc2c4859b00f2025423786d506c20d541a6876901561bcc3f4813f0c8218f420e842115ea2b2438d82f5245a129c113800b23aa475c3d5914f1a5d1da632b86f503b607642df85890b3601e404a846f0b7a16e41b0859706be0d6c1f983fb0022045c02680e30ed204fc3d3c43b08391da62c4859709d61b546978619103a286c3d346f58cae16fc2dc859b0b2e1da41fd801d0de9) (q (ReplayFast.packedGroup 6 0x2bdc64c83bd06be0d542108227083a129c3884ba9809a177402746fb8bea1bea575c45515d648ea1cdc4cd07352e9e36b86d3174e181c5d4425d8c7609726d6c025077535ae11e80130375357e01e85aa8fa30aac3e846b986561ae26abc59b0b1209342364d55803a003c0fe80529a67003c6994767807a0d7c1ad83b9003e1d9a6a6c69d1acd1fce3f986108de30d7c1ad86f08e2b007c38a4d3d8c4e16aa582c1eb038d1d261df86d50da61d242e485c5160934ce0fe81ba9a5f0a3c0d24d2983d6068c8e781c69a4b1bbc3f84d19843e1a52688c3690dc534363bd918a9757079c5d54d07803e29ba67fd17306e933ee14e89ac8c8719843214aef8c4e2bba670c4c306e933561de84a5084132e611581a2994b0ae40f14c9986be0d34011802504a5325e2118372992b1de41414c8d80be1ba2644c01f077531fe3aa8c758f2a2f02636d24706e9319e00f800a8d3f1a7c15b407580b201d2630c0250425316611a8d6a98ab068c628d1970e9d313637985d0986f457c0e44aeb95d61eba619c1fd184930a601e8c28985b1a4c6b74c2983d607c40f38cf71852309600e81e098430f0c5844c1ba4d62b8a584cae316121e6260bc3c32491302e2a28532980f08a420e80bb0311300e00b838e980309ac30f4bfd804a07920c4c33b03112fee02582db23dd2fe628384ff07692fd66358c6d0b3d2fce313852f01d212ca5f8c0c5017e2fbe13480e697db0b3415c4beb866a0ae25f4cc97192a0d8a5f3c50523dd2cee2148b3a97cb12dc5f0c51509652f7e14e81e2970716bc10883e3170606ec1dc827116012f7615481c897b70abc0e44bd9899a2f5e25b84b097ab13345e7c4b709592f3629780e916252f261a8835705292f0e15582829783130c1bb4bbf830e03125dec30d04ca0d8a5b3c36916cd2eee15481c4976f0aa413f4bb58cc218ca5d9c0170b622e2413a838f176312449114baf86d2477a5d6c2710c3d2eae14281bc974b20543af4b918b722e425d1c49300a12e5e1e28db09727122c1dc4b9183fe07825c7d20b0d712e361e4878a97171ec420a4b89802e16c4310827504e206ea2f8c4930be12e1e26187c0970716bc10883e30bd52e0626683a096e716941dc4b6f8b6e0ee25b6d21b03b92da61a4821c956f0fb455b4b67a2ee2c1c3d887ba96cb46f41404b638c4e12cc25884dd16552d5634d869306161aaa5a7c2ab0fcd0c4618886aa95cf0b4c33747f995ce0dca15fc4b3095a001c26687f885770afc1a382ba96830f0c1b94b3d8486072a59dc4150a2a12cc25b8376967307bc0e44b378b5a0f641c747bb877e1eea59ac515099a2c4a599c2dd0cdd2cc63a28580965f2c542594b2b8a3a14942cf4b278d321aac1a286a88fe71fcc5b84b23a31e2ae258cc4b1162b001c1c94b138c4e12d2584d17306e52c1e8df83728df7104c3d886fa9607124430f4b018916187a57fc14b0332057c2cf4afd8cde17ba57dc2ab13592be60128aa48fab0ef41dd844f077e1f5257ac01107b60e42576c2cb056d2b161ea83b8958316dc1ec83b8957307a40d14ab78022480a55ac487071d2a962db8aa495630abc0e54aada2ea105a3b7c76f0b012a961ec83ba94f712dc1c94a7986d210a45894a6da48e1e2a50dc5ad002a480c1c784ff0a9a167a4e2c5030cdd27062d685aa8f5b1eb420949ad851609fa4c8c3c3073d20e61e3839e906b0a740f381e290530f246d6482783fa06da411c6610c69208622a841322ea0e8240fc10b103b041439786e490371ba43bc827e90270b3c15c480b851a09fa3dbc5b10f6d202624980e490071b1c3b8480188820e4a3ffc285036d1fee22a88188ff30e441df839e8feb0f141cf47bb8f760ee23f6c1e703451fae266844f07791fa618a86aa8fcf0a243ed47e183ce014a03ac0c922ee1bfc03a47df85161f6e13f87d7a322069a3eac4130f5a0dca3e9c28922d11f468ee87cf902219123e4c5b107251f162d8801707251f0621483768f77113c20947b7802e06fa3d5d159073d1ea613f87a58e5604123cfc3db003e013a3cdc42d08251e2e21483728f1311541d0478784f6069a1fcc0e907f114e629c8baa823311ec08c478580221f8238ac0110e29098636582608f070b3c8d747818daa48021bbc36506ed199636686648cc71b34331415b8322056a35cc6c90d7103360ca80cc86e30d941b8437586ca0dd21b9c36506e50e6e1b3839a873f0d9c1cf411183260442209c369082510561b4841488230da4208440f86d2103a20bc369082d1d1e3c587468eff1f6c3d440038efe000a3bdc77f0ef51cce3bf87328e4f1dfc393470b8efe1c2a382c77f0e091d0e3e787428e631f3c39847258f9e1c92381c7cf0e051dbe40187c08edb200c3dd4769903e1f223b2c81f0f891d0640f87a48e7b20d43db47398ff2202a391c7f90e811c663fc87228e13204c3fa46ff90261c22379c8290fd91bb641486fe8d8f209c40446c5904e1faa2d1c7e70b4516063eb85808d871f542c046a38fa616022adc7d10b010d0e3c3834280071bb400145198d96156c33c85370a3105f60c7817c81a3065406843a186ce0e821a0c5770681020604086a289ef15b427b45598da615622f8c19d0be10b260ce82c882b300540ac403f833600fa2b3c0170acd1b0600991e08d7f1b4c8f946b585aa47ea073c19d01cd) (ReplayFast.packedGroup 6 0x2c8c3ac4c6183d231643a78ab898b3065c0cd915922a20e840e480fd01fe275a518c19d032e066c518897f013a278a61bc5530bf130b62458c2984d6488a5e5c5bf07712f1624a861a977b15dc0c24b638e661e825a6c4ff165715cc1af4145866215c40a2818695ff17dc28b841695df0da48bc4ac3854e30da049c0d5001a024c55ec08b15770c4c915464b8c962b9a535c5030ce11e0616e8780949f0c542fc4a3b83de174469281c88bbb144408b45d58bba175250dc5110ce51fae4f48ad301da293a370c5af03711b7e1f485ec8daf14ac20f46d5844a0cbc11346d18a8e1534259467f8122022c13780e48cb71c3490380a90fd6041a01dc03b1779167e01d8a1a8b3700ec57f459780762d8a2c8c03b165512fe01d84be82cb00ec0b243d38076485a1b7c03b24490d8e01d922886bf00ec2cf429980760d8a14bc299069e0a5a01dc6d115de00ea1add1bf06e90d5628a8abc869b108c11ac44f083901160f381c4807b0b8c114403b807600f4368804508c21b840118cd4808b08d401d86d10dc2011401e86d70daa0d7c1ad8355069a094c112822905ea03a43128ac914ce2f14005865b003e179c10d86de846b00ec1aa834d004a08d411482f5246e1b4411a8229069a0d5417a8225178a299a11ac6e10c4a00ec0128235007a0d6c1a682b903c600ec00583d30b2e16441ad8355052a132c2cd801306dd166e01d83d30da2166c2c8835f06aa0d342268a6705ea089c0d58240836706cc55d4235849a356c01d82350cfd1b4e0918a6a8cff35bc369835b06aa0d3433f80e9052a35c417a8cc70d3a0a341738b4c8cff2b0c6b786d306b60d3463d80e90cfe327451d82b9197e1a740b68aa08cff1b846b7835b06aa0d3425580e919420ae417a82ab0cfd2f1e02c86e8978b475c2cd8591010a11325d7c77b05012e9e30a837494eb113c5714a6d86ca1baa41bc449002a110a378c569065620da368d1890da10f4e1e986f09493292407c89d49487290c07d89ce945f03a4297814a8f1b035402746d18da235ba3b3c2f3044d1b860228d5e8da3356c01d86d107a6011436b803d0daa179c1df8d430bee0da45368d148da3356c6b3869d007635446a185f706d231643f28739051a2ed22e6ca7f15be03ec4f541d7854e09fa0d9cba1024229d209dc70d014d01162e681d70bba1e3402281b3246e1b440eb8c290b9a01140d985970bba166c2d883fd009206b4046813b0dc11b462d386d30da21a54179923c808b075c2e6835b06be177410e8045042a1e343b3803b0276169c01e86d30da20d541a68225044e002c6ab80e9077a2e9c17a47678b9a075c2ee835b06be087402480450f1a30a42c88355145e48dc91541d78276075c6a14093801a024a2c4c7b30ea9075e3b385af0276173401e859b0b1200ec63083b908da075c1128243049a2eba0bcc17907a12ebe2e691ad03ce2ebc67b41d78ece16bc2e6803b18c200f41dc844f03ae16b48d681e70b4e1b4c368822b1ace337468a81a308521d543a887b30e12103c30885150d3a30b20ebc7670b5e46b41b485cd03ce33645e2822b03ad2f162e687670b5e166c09d91ad03ce00f42c4803b18c20ee42368225048609345d78cf29637463c0d24b17828606923b3cd510b9a1d9c0d8859b027616448fb81ad0b62359c6ad8d1508522f1458d85c5162d2c6e36a86d31796181c58d4bc58dae1b543698bc7178a18ac5a847678b9a0d7c1ad8215043a00742d983550076326412080110b9a04ec2cd85970b120d6c3b3846d01aa045c0274c998b9a04ec01d87671aae0892614c13b0b3616445dcc37b08852e9e253869296a7455c207460d8e121832592c02503c52bc63f28749a30209fa362c79506e917362e68c59007517366a68d511ab604ec6a185f506d2169c36b86d50da61b445a985b119ba359c3308b710d8a1d24578860b0d3a18146b78b250b9a1a5410f8c2895e32d4c09d8d431a9a356c2fa8d5106d216c466e8b710d8e359c1478bb48e9335346a8813b1a860da46ad85f516a645543d88d670cc21b543698af106f62e9c6b7869d0e922ee25d3cd5b0276350c2fa85a70da61b4434986950a2a10541798063197d2bc66a68d5116a6359c33085b119ba356c2d386d70daa1b4c3688bcb15e22f1434e8c9918512d4e6a68d511ab604ec6a185f506d21b5c36a86d30b36164468a844308522e9c6b3866117962bc45e28b710c0e17248b98b1b06e206d43178b52974f35342d94b17974e2c5a6a6c5ad1a2a1b5c36a85ef077e04ec6a18d5b1a3310a41b987950bea0da42d14c998c0e35bc68c8b1a98c30d7c1ad801f18c12bde12182248e2305b402f81372412041a35bc3670dd50fe600d923682771c4409d83f886c30074005413b95ee0d8428a813b14ce2bbc6ad8c9d1ade32fc2f9805f02da1ada57bc13b14ce2bbc6b782e7197d1dae02f91c28d6f04dc3a1882f1a9a1a1a1fcc6b700750d8620f813b8e221dac09d8461007504ee2cd85910b4e1c4420c80e909660e1422684b506c216241a6818b07f2052c041813b076200ea3b5c03b069a2bbc1aa876b05ea089a3b5c71108c231ec65f8aef193a113c3b5835f06aa08a457b8243048210ec68a836500ad1c465778355069a2b2417a871095ef16c457b471186be0d5438885b10f4e09041134711807a00ec1138229083a))) (q (ReplayFast.packedGroup 6 0x471c0a4898514a230ec4fc8c050256003c93786d8944f07644d08c43033a066452b8985144e03b467f8a618d8a1de252bc1d91342310c1ac835306ba0d2c93689f914ae310456d8a6114a20a7460281c5001e1d64937d26f187d295e0ec89f91342310c1ac819d06a60d741a5819b24e2301465f8055187e2e9c52b81cd14c149c60ec89a118860d945288a2719fe49c43bc52738dce0a0a937d173231e0dd407781a499ff03ac13e49f9833a066c0f3802b00aa30120ecc9a118860d940038005033a065c0cc819b12f627444ee8adb144e49b450789f903b249cc61c926f099a0eec6238625096212dc93a8cff0f3149d65718005033a065c227809d017e30d2937d26f103949ce0cd819913a2289c507835906960ae28e3c007032e06641718121029230ea513cadb000a16642c5819d032e066c14e8c39144e079c02a81e3180a16f42df8c5b09d6311c26a898f00562892513c19b187227b456d89a11886289c0fe81af180a042c01c89ff0dda03c48e34a278336065c61c8adb1342310c1b28359033a0d4c1ae834b187e2e9c4bd89dd144e03fc5128499144603c40d2875524e31ba4937c09724de30d25d3c0ed01d62e9a937c005194127b60cb819b150203e44f6526d800a06740cb927295b7066c4d08c430b32164c56d9270944f066c0cb89dd000e06640a58a27024630ea56dd26f033a066c02a926c934706740cd8adb141e00ac4d152718996315c2618a22a4df310493782a7187149be0f38005033a065c0cd926f12f6277493892738486026c05e8c34a4e32684621835906a60d741a59271180a003c61f81c50ec21d643ca918f06ea03c40d25271807247240e2526f83ce2684621835906a60d741a580ed01d62e9c61f800f24db49c46024a51805226846218359033a06641ae819b130a27440158a5114ae090c530829d039a084c62081af038a296c3b080ef0d8929860cd819913a2065c5228a6101f230e252bc199032e29140ce8985000a02f452b49a18332066c0088015180a268493889d094af49bc52b49a180220054602926d03ce2682936c011002a30149369271821630e2937c09b186949b60088015180a005c0028359033a065c1ae819b10d625ec4f689dd042600e437686dd012e327461a49a1802a005c93689a106960d741ac8353187e066c148828913fd26861ac819d06a603ac0158291134149b61ac8353033649b2622c35903320d4c1ae834b0336311400b8015187e084c6028c4103d22944936c9ed01d60a445664c4586b20d4c1ae834b033631146748c150026332c10981e913da49a60858c8ea4cf0f241e18c18a42b123490a526585aa0b340f1526386ca1ba2930c3e3003e0ee24c7c98f01f225fa92fc263090a0e62213c47f0a761b0a212c425084e1b0a92ec57d0315496e1b2836921791c7621d871ca4af141c27f83baa4ab160c2c7846c8ca30ce42ba86510d51494e230841ca4a309ac61686211795493e2de91fca49b140c33552458dfa00da921c4c306ea03d4920c7270f2d48fe24b80e4a47b122c30d523183c60cd4166803aa45f16c40de5191803a003c16482d705a246440de522d847a089a164c04d05923552914c3fd077546562a485f8904f007441382cd23292c261e28b0894d719c453585090961469e11b91a68dc3091c10f86e0a44f089c114823b046e47961258298a34f08ec2dc81ff0b5e087c5c881df000a0cb40de82cd05311b860ff85af044a089c8d386e104960b348f251d5847a4752912c48b185a089411b9222970716dc007801f1705487e2d781f6a437484435351d5844a089c36a91d4a42f154c235521584d202cc07152138ade1a4430c5211867a0ccc114520f8a1a14242b3520b866a33da904c33d22f5475e00b85b123ad48163e4841ca40315ac1af850109fe159a8ffc1650ae6159c27f835e8f93005c2d887c9083e300c283856d0a8a12241af51fb883a47de21083b9077a45362b5914ca3e710ac1b951e78daa094a8eac013047a35ac8de91d5037d47961828298a3c300148ebc227044a06ec0df87f7060a475a8eac30523a91eb63d68376a3af0cbc8eac267053147362aa8168a38f1e3c1ba47f7837e0b540dd470b801e08340dd460f8c1e1c2c3fb51c5801e08340de51c387920dca8dec23d002635ac16a81bea36f002458984b309fe13aa5e5c025179546c600781fd235946be2a6835ea35b06ec18681bca34f07fc2dc81bb000a078a8d2c0250779468e1858226a32f0c1411351959a6607f48c8c5a503c5112e243846c888f112c2c78446904f003c41351898d82004c04881b7092607f4072517f878a0dca8bdc5790d51080e00e820303b92ff62df8bfca2eb0f1c8b8c10b00712fee2878bfaa2df15b42b984b4a2c714ac589516184520c1c112515d8af21a9a8adc2eb0292455e1898226a2a7081c612514f82da041c05491eb0e59453628084be9ae305a40a64d6f85da089a6b3c43907ae0d7a6adc5bf004a356a6afc225065a0b3c6924d5b83c20b3c114832d1a87350c1144d578aee062a6a8c3370af6062a6a6c23f044d350e1128d2584da0c1c14c4d1583ba33de196822899e708dc1124cdd8042327266cc3a308d133566438c0d197f06740cd801d197d331e0aa8caa997f003c0fe804c994306740cb8c9d849a02f264cc0e9029131ee0f481c71647) (q (ReplayFast.packedGroup 6 0x180431b5287822a4a1628292838a1612b2940c41f090e108293fc01107190d061a08505068e045a93ec547089149ee379874ea4f3122c91152778dca1c648c080f702520a0293ac3db191149c63da8416849f151c2b3848f2401092612782490531200600a8800a4df10ec20d49bb8b0a161c4dd526d851249a60d3924986520a028e8c2e3044d1f2620c87c8a38f0f5c1c84b4d890e189c368862716262d342594cff86e6100c5714ce5898e480a653c00d22c932761b28b7698f716d44e04c618b6e0f642d685ea988b001c0454c31986201640308c48986331c402e8c3497ff08bc0d14bf5834e473c0e54ba7974e016402f8c3a974f30d402d8c6296a7072c59fc28315b7090c01e4a8f80aa013c007821495030b8c14049d1833a066c00689d1009d27860cb819b13c203f45594a5b851a1eba52bc59d0b26270422641af833a065c8e840998132295c0d743f38b3206742ce819b009a015400883f294af016c6294a51833a065c511c02308c202fa4e8c01f0b3206742ce819b07e604ac02a47f388461f5e1df924886b71a74261828f0c6d026604c81af00be31e20d7c35b0a5a32f204cc35b033a06643608159032e06bc3f98243049a08ac3eb852b0132108c20c8085017e45940118a51144633ac4e88c18944708ac6138cf5078a00044c28cd719ca17cc9244099833a06640ac80650b3216740459253001a0fd404c8a2314a330546658c7b19d1288e61383c519d6274663d8cce936b0f144c2c1e90ff11f5e0ce81970332001c00487d701151fce0ce81970332022404780050faf106405f435b86b635023d7c7d705010d6e1ad81970332018c0308c6301d2289c0a482e300c2017461a819d03321b046328001051246121adc35b0b1606740cb81990b3a1ebc23380c3017e01e412180050012022c3f98ced1892324c02d89b519611fce0cb819900ba018c61d898502911ebe1ad819d032e066401180bd1942090c3f9805d00c61ebc6208c3b01d226d461c47af86b206740cb819906ba066c360808f011608ac10f8007001a00540a48c0f042632b46558ca9197607a4214899913de00b43fc4589878a02621adc19d032e162405f80bd0b16167465084670fe60d6c4e8440f85120a021adc19d0332018c0cb8ca1017e113c2118515144e103c3d79151144632ac517835a944f065c0cc85f71ada28bc65e4a23833a065c05e82430396071c51180e9054e3212511c19d03321b04005800d054e287660681e9190d274602e8c528fe7090c0cb819919da324c3f98c4900b632c407489b582920b8c91c47f386b206740cc835d03361b043f9800d009a013c1f1821493430a244f447f3992606740cc86c119a233b41ac835d0696066c60e821303d20ad4153810b13d51626211819d0332145400280210036008c2c487f3044e08a41158243134232c46768c1d00b631243608c7b19a126860318cbc8fe70d640ce819703320d743f9805d00c6321461d8cab181e32bc04486c1043e084c6548cbb018607a42fa844f18b21ebc20747f3833a065c0cc8cb100b6312404486c10456087c061844f0fe52616171819d0332090c10f8089130925ee31285aa8b1316244bd4985987248e4620497b8b3a164c22447f386b20d741098ced183a34846498cd10fe607622c4c021004600240cc81970292001400d819d011208ac17184230a2a1b04179821f0186113c4bd8d391a42333c6758c190bee2ae42c4840e92f700044bd8ced192634fc6a482a70be6460a4bdc35906ba084c4bd835b86b6340a4bdc35b194e33946308c308fe707a462c874e86b700042fb8b52855b1a743f941d999da307455c8cd0835f06740cb8199017a030c0028419011504ae1ac835d043a007410a40998b3206740cc85930336268404c898512f603b426589b4819b15a4195817c813304ac00689a1000a16642c5819d032e16742c9819b013227740668097035e311464e8bf4835f066c0cb809913ba06644e889a10256033408f80970026001c002835906a606bc6548c65055a321c0cb81990296066c4ee83590696126451280ff141e328415a41af813204ac00981af06ea1e5c393828901e906be0cd819913a20d641a981d8819b00140038013001a03340cd819913a221ac0d780f106b506be1ac8353033606ba4ffc1e313f316642c585bd0b7e13aa066c19b10d6305466580cd05c61ba43bc86d90dfa00e40f381e903e233a468585b903c60a74144827c855b288c0ecc0f1035f0a444ff40cd8336065c4ee819913a2052450e812119590266095800d134202649348c14813304ac009800d13f200ac606812b000a004c00681af03b203ac4fc802b0132304c513819d032e29441ac819706a60ab204cc1d9000a04ac009800d035e03ac07683750f2e1d5c0d382ff0f1e45444fc825f00560b1c1ac819706a6289c04c80cd055b025c1488a8e819b2ffc0c680cd167e0d0c15681ca813306740cb8243013202f460441d98256004c00681d894a332746044a2786ca06740cc80030db22c1c3cb918f08460dd404780ef0456069a4fcc1af174e07660cc81af06b20d4c148828914b506be608810b190d04ae4d08359033a065c0cc835306ba0d2c62181d90256263452289f9150203ac5d38a8f035e30fa095c1d91342310c1b2800706b206740cb819906a60d741a58a2705c6) (ReplayFast.packedGroup 6 0x4cc6004800707c6014a997c199033a0222996c4ff09954cae31b93298d8e2dc2993c7030ea908061008298a64b0c348cb47098926110a343c69d0d0d18460d386110e121d42991c2a725b14c861e18c6d86ca31b296cc27f0fb61dcc1159151167a0892686d2d91a192d1e5a387cc99ff018c1b292bf0dd61e843cb8cfea63f1e841cf531d8f421e5c67f8762a6370f1458352db8bea4b6a652c34906ae080465243ef801a081c06e83ef00a14c662618edca3130cb414c4437886e46224ddc45f09c626ea55ec437083a123455e53178226144a98ac4a709be107c21e8b2aa6230cb49885313868a0d441a782b9043a078a987c5a70b4a4c3a3e8c6610fa14c461978bfca5270c24915468f969212b45af812f25250c2e347830aa61f137492b84b086170c2c2fc530d851a0aac578530b84ce0872595c42125022caa530ca6105014c262c1858509954c1e2c7859509954c1600e81e2968b1e5c1ba49fd968a2a3407d89fca60715c40c252ff8dce0a0253bc01d14ed2a5697f8a9501f2281a97fc0ff01fa276297ec4b125fa12d294bd2c309954a4e5de8a929a1b3bbc1448d0c940b04545024d0d9e623ce494b92931a1a3c8297bc3a325ee4bfa980c26901c94bfe1d18b010bdd4bf62a284caa5f713741ef8ae88e9306943a48752a5f30cf435352f784d617ba97ac54908d54bce246846ea5e30f1460452e58f8210a43cb92e50db54bbe14592e6a5cb1dec97252eda31e45cc36381a506ea172c31a4803900618da975c75525d31de4973c1a525cb079c5ef827ea5c71dec93652e1a5620f8c5a5820708b230940f18c010c9617ba96fc20700a54b7616e8672a5b7018c37552d989863ce296bc5f51e614b563b192d38eae34ba686cf310be63cf42958d0ca5a307a469752cf9e7a4b362f98f30a597169c8bd852b08424a042bc846e957b2af404652c9878a0dd2963c521083d4b163aa81a49a1b08fc79c85a7083e108c35f83770d321e5c1718d0ca58715142a6841ea58307ac5d252bf80c6000a5d2c2af03922e943e652bd898631f295dcc1b06e94a263bc879525121ba295cc1e91572071c95bc22b15ed4ad629586d7169a1082959c54506bd32261df8c88a563007c1f183baa55f481c08252ad8456474413e52ab8516075a58dc27f03d22c6c3b852a983d634ba94bc5f508523272944c40906ed180e949860306ee1e5c3c987570e724a240d346038c0617fc0d3925fa4be18da949c3650fca1d8c64e87390eae18dc30581a6a4c3018c374525f8e721d4a92ec42916ed496e92d85f70be63c7a92dcf270bea3cda909c763054e479637791b7a306469656d81caa323463c8c09268847f08fc6b75189887a0d7a8bdc52b0dae10f45aa42c783260b1a164c1fd059136b611e9188960f0d9458347fb80c21fea6b3c023236d1bc60c786f094f317d453c4d5b83fa4642213c195084d34561ea8d669043018441046db86ca1b6a679c367000533961258d149807356c5fe46df8b5a1b7a5d0c24719e51e36006878c973f0d9c021466589fa199210cc021252d085e10c8357042d2e761f48ce495ff018c57f4785803e1e12130c54304c11e0e19a87828cef0ccc33b4b9b86264a4a5ccc50925212e562df91a4969716dc9304aed867e4972574c5bf1b592aa61b3925a8f0314343c04a1b85be286a325c5030c952a9e1999212949f154c5274a698b62300a040c551010115662ab8558943f14544d7c4cd096924961e48374907b078c0f281fb03f24792412c2db022d038e24680e2900f16fc2d54713860a0a6a369c28903491aee26a839e8cc713e42e286628d1b0c2c34685f88ba709d42e992788d73169421a838f0d03122420e46778d2215bc35346658596198a015c02b184d17968d0871f0db1178636386368bbf1a6434b862322f50e6612180c28687189427384b4858f13f457642ad8be60ab2067c197033205340678cbc827f17d437540cf8b260d4c355813f019e1a5c6b6425d8d561a6212dc5690d7106ce2c5834b0c921aa209fc1b30b160d2c09f41b386a6164c355413f8d521a9c3118698819f162c1a586750d4e164c1a986750bf206740cb81990b3a033c0d986d3135e04fc12d82630e262eb45ce413f833229a42c983530cea17e45d085430606065c55385690656066c50f819d135e1b240c6859d06ba0b1c1a1813f107a209435d863907322e7491185c304ba2e7c2ef8b95090613ec15b425d833229a42c983530cea17e45d085430cee065c55385690336287c0ce89af124a1b240c6863b09fa2e6c3ec8665090611e434e8b9504ba2e641d18d2a8733063409f88070336287c0ce89af0b320d64242925f056e170c27e8671173d0b1e0cb8aa70ad2066c50f819d135e1b242cc818d058e0b2c1618ae9173e2d2c2f08b9d090a4a442e185e507322e5440284fb0fb117862ce835d0bc2488a0d9c19703321a0433d81b28da7065c0cc86790da62aa2953c19d03320d4c1ae8241002a022a952c43b002a1e9c20f925307a60e3a2eec009000e081c2dc81e300a617b416885dca547002429586d7095a1534950d25706bd4a7e0788376a53b0994120529b8a9648aa55dc54b157548a69459228a5331cfc0995297849a078294ac577030d4a4e04391cca5230b64339426f84de039a947c05f00054a3622c8420a5170eec24483bca513))))) (q (q (q (ReplayFast.packedGroup 6 0x4ece70593811c514e662178b4096c339c49c08e1e957b016c37446c58d8a4e92347c42f201504b609685b10b5a10ec3478b61012a03a455e813ca33b4aac8ce934aa69304dc3a1877896c30e549a48b60a7131de414053718a561082530c4c314c14d961e191d30f2a4e229a2cfbd1e8a4b6614681d6a5971084823c243089e015a096c0e9025a08f49169285044a209e36a843d887a4a4c41345dba726017c0b6844f22ee45a4210873f0456145411382e3026d04b62d985c30bb60e548239345025a4e04965908126ca4b6498ac2a71f054b2e9b8904321064e5c6f04c5198a21b4a823c5db01d20e5404a92cb27320a347f48c8d0ef24e9414082e7208d176e2ed823d087a03a49169293044a1b544139285847a089421e80e9245a4a4c36082690daa16bc003938101aa02cc210852b05ea0d3c9928acd843606da2edc5b3250a108c07483670bb6130c14683770f2e45cc393877b25c603d407b828102120b8c113807f17522b3409286d8959b3d149218da68bb70a5c1ca93b3273204b483885a70b4a0a249c2829d054e0aa464f8fb91b464c5432c83c503d217642ed8acca7674a142118395000e41c41449399268a04b49c08f771ba60f14085917f0f1e1e5c37687270eae00d407981a7018e054c1158088a73303a48388289273240729d7c2a7275d4ec626a8106904f1b04134823d000e094c4048dad104e4c9414a4a61851a29829d7c36723cb47943b153ad80be0d9c261828d26da4eae37591c1101a4ea62ff8636a74f1d5c36953a5851649a296cc28b25b14e8e261828f0c054e862618602a73f0a2c9a9539d85164c8a9cdd2e3101a0d6a979c53108414a161ca841f083a2d849428523012a4bca9c9c05f27254e666469268a72f0a249cac2a716354e4e8b492b700ad4e4602f86eaa71f0f0c5834235884608d4571538d899a12b2934c7550ef249a29c5c3c30f421e5c9c4cae3069a2d029c3c2a7270b0a2496c4b1d8be62c729b1c6d70a56108c9b153838cbe17422a5cf0d2702420a21ec007087a107c2a58090a70300246af4c8d86ce32329bfc6e926f54df62f990e4a6f707ac3aa876103464adc58253798396090c32b53778512169400492eaa4db1de43aa926ca6eb001c3b191df0fff1dec0f387ff05014d2e0f5934aa6e7079416781e0a6e33e142d68fa6a6df0354026536d86ce4a3a9a5c2a703914d0e0848104a1d30ac40f24d5f9942169412686a50432357c12a4e058eae1dec9344c1b983645fa5c5c1e103ca0b3c10e4b61a68a0d9c0968b611c0a2e2c874841d089e107c00384a1250a031c0599343077e0f1c1c690d4a68700242d28ae30f321bf48c78037006a4d2c0f381f103c2042c7b850e98b5a4db486e80e90dae3fac9a190e8a6db16b407486d70516439486d91851fd12e2e5b0841f083a2e2c22780070dae12841b385b3071a0efc571915923ba4dae83485f320e938161b38e051b894da6261907096c31074227836716c238141e28ae325761e6437e918f2696107400485a5250a031c059803703ce078426190b29c0b38146ff80e90dae0a2c6da91851c112d865b0841ea487042c9214b61a0e241a436b84a1052e41d497a828d09862d829b3c24d04494d9682085ad20c54d2e00381e915724d2c01b47f9809e01341df81e70ff14b8e3ab92e294eb29d43c75345a5963434096813d08763b94786828b1e1210f421180071e2217cc34e8611045603a411386d525260bd41a88808827b001c20f841d250a1234072867f06a204f49a24a75a2b229d29b1c421089e30829a9c7e523222dc29a8c7e516e2463c8c0926ca6870a248c2c2e70be646122e7c5fb0b9d4a160039285011a022c1899342825b03a409652a785122bc2942c007083e04f4045412da50a04b46378d0d157a3c0a942c5a701aa4d4c9a48ba903364a9c2108463250a10da953c41926a104b6096843b0d1e2af63d3843b083e15b40038abc8d1f001c953932e825b4d8c14482971a1a3af47688c6b1e1a0d9c2d3812d096e1a3c21084ad089e4c547878afb03b62e7a347cf091e1a0d9c2958f1105ce17cc8c6412d9da23af400480070b4e4d9c21e9365025a127426593090a0e142c0c28053152a079c3a4412d8d1e2d7c8f69277025a2a4a9b2cf091e1a14ac9b253679e123c3420f86d726cb128478892f516c31a745b05363800e31946868ee50876107c2918abd8a36128455e835f26c30fac93f4ba98012001c5d4535381aa001c20f935301254d7e0f892c58dd24b129aec3c519c14d6e2828114977345f42c185870b0a024c5dc882581aa00240038824a6b30f145715243878a490a412c78d104a014299ad357266a024a9abc5830b1e119a9aac28f098603d4920d24106ed4d460049350a69b07c49a69327a64e34ba9a9c54b01151afe35f8698a6a303548be8571017d4d3e2f99100a2fb00248be534d878e07c48b8534b8456031c0465349887616ca925d24b0cc946fe8df8924a2fb03548be9347817e0cec0c34b8b8b5a41023c8cb8b0f214d0e915808726854d16915807d2687152c20f53418226045c2878050a67f0224046855524554cf611c8226a5ef15b4605464b804a2d2c1038c2503c6192c97b533b877e13345744d8f83d607a46c75339886e0d7c22c841ca66f17d49235335890e110a999c45f086d202604488090121) (q (ReplayFast.packedGroup 6 0x490e9c08eeea48316bc8994e7da22a16bc82c4e5ba12e2a4e9c08f1e94bb2a4c52e813f80c604fa60bc367182d2bae096905a94bb29742d78bf5152604b4261828d15d637f474883c306ea1e5c393877b01ee0a040928cf29bfb10bc63ad24123412bae5fa828d098629741b3922d05c6461c14087790ee21e5436393a906ed29765fa8a93023a0dac0968aeb088e0a3414b81612746395c217815514b92bae5fa8a93023a0dac096828d27464eb46868f5f15d6490c6e14bf5825a44925b0c8350da52bae096839516c12a4e1b38a930b5e03a45758bb90bea10a45fa8c750b452fd68078dfd1c952ee60748bb895d72a4c07483671cb617d45fa8a9301d2396c21485f50b5e0d9c80783c3047a48b4575822505c63b74121938126ea3f7272dc5af025a40147ff922d07860b8c5304a81950248b26fec05d271d2a4e0968367152603a47e185f51f962fd6261925c952703a49d18a92977304b48014b61a66a2ee25a9c7550ef24ab40d34a93825a152c8024a75a7ca3b72347c24317e9152e2fa836726a10d5676a93811fa904fe1b3813e83af4f547e3412d83ae0d54096854b00b64da40968a9306aa152c02d8e5c8a97075c07493b701d22a4c7e441d786aa03a40968b530b5e152c3478a7500b6017c74e8e331c364e2c14693810ef6075c7364a75825a03a41aa8b530a9616bc7238f51201601649c58dfd27191a3e753805b202d152e5a985af1cb61a3c1aa805b025a0d9c2a583c326ca168c2f98eb10dae14ac211842114ea2d022a5c35500be016c09683671c6238649c0828d1cd60a9c8c2854b1d461e843cb93188d1f0d5472d805f00b62d4c2d7812d1c6e3a843478b609cb72d4c2d780e906ce396c80683c326ca4e642d1878f0be64564571844f084214ac8104e5b81d204b47244dfd854e152a5a9c355152604b45a98dfd00b6396a6fecb5301d22a4c7e34b53825a2a4c1aa836716a60a346fe805b00be389c9dc82a7230a4f0c73191d30f2a4c626fec12d152603a41aa8b5309863d1471d93c7085e0a9c1bb879527852d4e1aa8a93025a2d4c02d8e5e96a703a45498fca8d1f0a9c9b293c28a971bbc3bd8b5286ab0d9c2a58dfd0b621ba43bc86d90e3e1a3c074812d051a09fc9348e7d1f023f9c0aa835501e549a62a583670dd21de43478dfd0dd60a3414082e304fe16c436c871f0e0e03a409685f326d24edc0aa80f306aa49a47c453b78b623fa29b4c5b11cfd152e3478a931bfa04b49e880e927a605542d893d706ce1ba496593c50a9537f61b386e90ef203a4549812d1bfa396c7b18fc702aa4b2c8358eed051a4e0413f82a7206137f61b386e90ef21b6438f870701d22a4c0968dfd051a1bac13f82810be60b8c7e48e5d02aa03cc1aa8f6b24d3089c36b822b27b10d561b386e50e4603f407c881906aa04ca6fec3670dd21a3c0748a93025a4f5c9e98e5f02aa4b2c9e293ba8d1f0d9c36c871f24d24da42d780e9276e37f4261828d238246843474dfda6d249a42d793b706ce1b6438380030f2e03a40048007201e3e9c8998155085e4b2c039837322fe3cb406383bf1bfa4e0402890a503ce2b0a9b4d269276e0d9c36c871f01d22a4c9b48fc720d6130c9de5369a4d24edc1b380030f2e2a4c217936906ed4ede549812d276d4d1e9a380c0a59705b437280470e460b8c09982290a2a4b2a9d8c16d27614e8626191c08f3b1e7435d526999e64e2a549d3df051603a49d08a9306ce49a4374805b1ea54f7e07493a115260d9c9f18f54a7670a241b393dea7434fbc549812d274203a471293a5191a4ecc0f586d327e31d3c3a9915123022c1456d918aa7434fbc1458a93025a38c42d68e33274238aa9f7c12d152638da9f5d36526f54f862bd81869527067c096836701d22a4c9f093eb051646749d286e900b601649c6822f0e9a1ebc2f982e301d2169c1148227253a0c549f78fdf0a561a629f7d3811db54fb637493a4a7d74f840748367051249a4374805b20394f865498367025a03a49f0919d051639242ed8e6f270238729f0ce4b0512176c5b093dda69607ac3acc759231e1b4a549c0e915260d9c9ee93e1274a1ba402d805927d216b480653e9a73a4f229f0c28927c216b4807913327cf016c1179168a7c34374117916900b63faa9eeca93025a39fc2d68e9ea71b3b649c08fd8a633169c36b852b084610841bb844f096e4e341d04a9395264c649d2828b06ce1c943ca86e900d3130c07b806906ed2a4e0749319025a0d9c9d287950dd20d6c0cf82970f2a1c9414584c301ee0ddc08f812508461ebc20f822b0942089c0a28a9286b70a2c7238e05101a0d6c2618e4f06ee108c36b5319a7ba0d9c074828927c20a241b3901725c649a4217822f0f2e1ba43f3837700b20a9c98c93e5a7023f729f1c05b05124f7a9f0c05b27bf1ba493453dd825a0d9c0748e4b0512176c9918b60a7b74b8c9c553d9884601da9ebcf850b623d9a9eac5b11fcd4f4e7e585b11fd54f4674085b11cbd4f3e76193811ee5179602d828f0bc94f3602d8002a79708bc91a51578e3e1dc20b0c1610612455a071c27301c54f267e893811da14f1e02d805927814f1615393c38ec21de45a953c19f7a4e0476653bfa0524e0477253bd851a46829ddcef1270240d29dcce0f27023942138c27124454ede74f85af1cb94ed611281ad03c1) (ReplayFast.packedGroup 6 0x17d49ec53fb821603d2970c36527d92f0602f93ec86b74e8c200413d833e0dac2d992590f2e1694004835b25c204f42118bc0a4bb0a9c3ef822b044e08941718243233d2d4e1e4917088034f8c200926916a6017c03191f7a3ee4edc89251f7808600248fb8f2296a70a9c1b286e905122d4a200d0b327c6497420093f9a7023ce29fbc1f10da54fd62fa9098a6ef4c9493282908bb7139c951440180be0d9437485a500120a249bb85db22d24e4c5a9822b089e0aac9fa805f06ca1b94391816d044e08941718243026e015c200840b26c94da600481e303c20a749b453f5877a139c84e53f389ce0ef292ed3e324ba018c1b280430dd24ddc84853ef808642349c08f14a4bb0d9402190f324ba0a242ed53e9885217d45b353e588ca11741af53e381d24072951c0090b4a0ef494585a725454f7e3aa86d2a7b31e543d987bb8f760dca951c45f25454f560748fdaa7a71ba49bb53d18aee02fa9a4d34905051e463c88376a79f4e0485553c98a62107a9e3d2b703454efe02d8e169a5308ac1218d28a77b1d840e453bb86ca10bc02c91c0a7730d9402f816d0dca47043918423083e107428a844f026e2b6c02b53b78b4a002499153af826e4eb6171922c904b0efc049c09310494ce699a85290a424ce2325c64b25614ea602f8b06a73b0d948e05399885217d49bac5a500122d9a9b6c723026d4da6121865aa6cb1694004806116cd28fe11282e3147d4cd62109333083d138627083e107754c8e2308a5123f5411e8fd904718054c66999813ca5bf10847b9841c8edf1dbc22b4aad9dfa33d4556529580864e0478b527186624a5259fc2a70b4a002402f816d0dd21b743bc8b3f0cb549a60219108a36f0a9c8db51f78b4a44248fb8f38a4c30b8c5e1525d808642449c08f18a3ef3594556465f8cbe1ac43294aeb8b4a002457551e980863fda899c6591f470ce48ae4f7388322f2c8a68b9497eb13841dd4aeba5864a82556d25308c247da049c58d0b2a110c049454b80c611549b692708a870b4c33943638662061a055c455155a1e22021c3630b6202ac02190da88a70a9c209c6e927850d8e22980ab20d104fe17192fe8157114c09f85b101563d92096c0e91e8902ae1b380ab25b6150c09f40ab81d20d8c09f85b108a604b41b388310bea168c1469187275e474c0558af105c64f0411480610486104a1b1c043027e114c07493d30b6204b482e85f506ce168c9d780ab0f6640d41b193ba827f010c09f80e91e9204b41b392db1ef904fe2a5804306ce04fc7b985f5275e17d42d28009051a461c57882e3053a089c0d681e321012a4e17882288e6b169c5aa413f808604b4867845301d204fc9e9454b825a114c021903d0bea114c02180e91f7e04b481e8367275e168c81493bf01561ecc1b145438b622bac229c54b08a62a4c2a185ad025a3e647d180630e692a4e229854b1f5a2a4c9d24b6180121d8c578875716c12a4e021812d06ce3df407486e900c63d222a5d2e306ce1d8c2fa8453025a3e6a229c0430a96114c8998a9306ce4e9493080430a962fd422991330b5a03a47ec919d201544ce5dc93dd2159114e549854b06ce07049bb86e900c603a4229506b81d23f9a5fac0430a962fd48358a9306ce4e94374806300c203a49f4506b97724f748414bf583822a4c1b393770dd2018c07491e88f731d043dc4bb9a1ba16b48994a9397ea152c0968367274a41ac374919d212e2a4c02f924a906b1d543bc81a5106a09f22a5c54b177217d41b3939ea4b30a2c702441388aa1e2407f80a886c7018c2d28009000e11540b68413014a02a421180c704860894114916103ca07841368241059e0d8c0454bb98a9641ac2a5919d025a4e945dc8c8d21324e04790524b81d2400a835c28b008604b49d2924b023a323492c9323025a42542d6906aa4b304b40e0938120d616b478e524b94ba16b40748fe2a4830d9c920454b8a962fd2920c45500ad47a602183671fa210949e4506b808604b483d8fe327024ddc6468f049ee7010c09690cc95db4c0c8f68aed0d3533fe88c85ad219d29760748ffe90673f2c2d7900e906303a47e1477d81d23d3a39dc0e91e9919960c8819301e50446332873b02210c6e09b85150959098607490008087297492e80430786098467f82e981d2405a130c3c306ce130c14683750f2e1e4c3ca87270ef61ce42d180f704fe0a0431b85f70606098418d88310efa33fc17447358e6a4f3c9348f728e6b0d9c9bf454381d23d42229c3671fb24e34212d377080b01843744043a4ba297402182cb098610142128f630b5e3e8a212c063051a0d9c95f86e90db220343bc871f0c6e18d413f828101ee03d415582e70cca49641304405864216bc074900a864303a47e342cba48241aa021d25d14ba4b7c2618289274a4b8c39287950f66203407b80f526ba0dd41bb86370c6a06442a18303078210ac36582cb0086044439a8321106647a4212826102b6114c57f4043a3a60d9c3748063080a056c021924aa5bf0a241b380e9202e018c374937716a642b41538fac8d8b130c362525da4ba0f0c52e812d06ce03a4800912109860a341ba87970e4e1dec00180f7255b04941405269991a4dda92eca5d025a448473e84c3051a4b8c9d287970e4a4d741ba80f5077e04240968e7d2242002400391151be24b7c7cc939d212d))) (q (ReplayFast.packedGroup 6 0xb9c530440780d225ea200c00908c2494c2108423094e0dcc1df83b6808b46ac15482e315e208a41428243008a06f21adc069001216ac25484ab0776107c1df8c9686ab0a9c8b6431b81d2401a174c0e91e950b261469050827b1dc4363882280d3010c0348f9100d204f409fc0e91ea504f609e80691f5504f6004813d00c62d7a09ec13d05d204fc09e84c3276e01a41648ec285d301a47cc4171a51e3b1209ec13d02e204fc261828d1bfa0c6c14684c300d2169400482e90f2e1dec4058281053a0b8c113922d035a078c714431b89860a346fe806906d64e8c2d993b70b4a00247ac8c871c4e209c97d931923f50ba62d2800906aa0dda0b8c0691f3504f60e0806906ca04fc261828d02e22dfc1548f9b027a0b2602f82c8827b461409e4171827e130c0348171276e0b2402f835b1d710b261b286d922e610f20b8c13f051a130c03486031ebd04fe0348fb2827b4edc62f8ec90bb63b2a034c069008604fca0081710852010c034813d027e2ab41b287fd09860b8c8e0922d00ba03a4720413f82e204f4034804306ca018c164910309860a342008e89027e48b2164c1710852018c0348365274249a20b8c31b027a01a402182a702e2440c87780e9278a3fd43928e6709860a348d08f15250a3a220b8c31b054e0d940b884c3051a202c3bc87710f2a1b1c1bb86370bfe484a0b8c06924d104f60218069027a413a034c06901d204f47e480690592130c146829702e20c6c03185a500120d9495f92770f2e0dd41df840707750b26034813d20e105c60b881c1059201a4074813d06ca104c17484c31b5a4d12209c2a702e20d9420942c985920c6c2fa8429027a01a4074936517824f02164d04702e301a4074813d1f9204f403481711dde4edc82d417186ca2cfa034ca75227a29d4074901506ca29d4034831b09860a34031840102e24f3c79841718012001c04a816d0dca49dc38c8723026e03d417181090216089c91682371cda0b246c0406980d229d41b282a702e20ba4209c063082505c6074800906ca130c146880b0ef21c943ca86e901ea0dd4031805d00c2042408583bf1c8e36cc3c68ed882b70a9c40d406994ea0a9c03482e922424edc7338f3280d31694004836509860a3440587730ef21dc490387250f2a1ba436380f701ea19941bb837500d218dc2a0810f077e11ec365830308660eec3de873d099a1d1c351810702e2056a73ec305052929d673e831b085217d4074936521224e640318a74a12339f418d84290bea03a43fe937517820b8c02e922d1c9139f673e90478bea0d949094ef7847a28fc9164e7d838203a41538b7f203a07041538b7f06ca2cfc8fb4e6786ca017c0b693b90dca4b2c3978e5b81da04025bfc5af0b4a0024261828d10161de43b887950d8e0ddc1ba8637077e18141dc83bb244a127427382bb16fd36b694492129b2317d49094bc180c64e625b2c2a724e52ab60748ff8904f169432585b28ffb130c1468b650f8110f62d2800906ca47041aac37508460efc20f84a707750c6e0748043087a0c6c856908d212e3f6426193b727723bea18dc31b087a03a41b287fd104e2ab41aa909b051a130c6fe93f524ba39a2556c5a500122ab2413c0e90086424477b90891fa6130c942828d1bfa399a3fec31b087a03a41b287fd1faa426c02f816d051a130c8bb8dfd24ee1cfc9d78e688ffb03a485984c327723f6a18dc43d01d204f41b280430b4e1694004902b205a3ef466493b723f63b8c227845f08b24ee402f816d00ae2bac8bb86dd2596090c39f920701da08a408182e3099a0c6a21ec0e90ffa209c8238dad271a396c2d780e906d60d942d28009000e4edc5e08c771e523ccc22f845918062bac5d0828d0986092c21e81611c36485402d8155237e297c6c881b124ca4d041644dad9b5a130c8f480e9027a0d942d28e7d2002017c0b686dd237e4da40fe8df0a3d303a49dc9014887b03a421e4dad9b5a0ba2823d047104f1ff40748043220643bc7fa84c327724fba3fed1e90ffa209c9fc828d09864e047909295270203a476d8dfd24854a562d280092769490e9c080e90496387421ec23d087a48b2413d24309860d94146882700be4a3c9d5482789864eec04a80e9200603a465e8e49180608f4413922ca4874f8c6d6c3650b4a017c0b686dd26d206c40fc81ad00be1b94391816d012a089c11282e3048604dc09880570a2a054c0aa844f1b5a108474b47fda08e47a21e8c7fd07a1411e09e9243027a496409e83650b4a002482d8cdb208d49660748fc8a3d303a492c929500be47a292ed3ad230d4966934828d09860d9437291c10e7218dc2ff86ea98eb0a345784bc18b5e169400483bd0772107496f8501091e32fc1fe4b5f8b4a4fa2362c28f098610062158c74827b100409e8bc1274a1c94145819f0b4a002414b92e10d8a130c1df80f70776049c203c4a7093a2d7a1adc19f052e04749d287250516169400493b71a1a2e9c36284c323f60efc07b845f08b20eec0938aeb094e2d7a130c4c3234104f6200828b24ba2f0420092590f2e0d6c145819f06ca1694004813d052e03a436284c3077e0ddc1dd8423094e127420f8b5f27da101c1aa413d86ca02549f6805900c20984074813d1fb12f061ad84010516500c92e836517824fbaa01c35b008650060748ff4a7ff130c9fd53fd8852) (q (ReplayFast.packedGroup 6 0x78c13381e496a3153c3494a2d84e6039a37bc5af0ded05e607680f1145a2d4416b811681a313e401785cb02f20342a07c5b103755036249807d0aaa1122a05c5570d55088611e8220a81308dc10481baa77b2f1c9de51c98b7e1ef20b4c30f02d10b4616891ee82fb0c9c0be5189859a46225a9cb3903de47245a94a958b6e16aa4feca9513f9501e2a2856f06bd04de02f81369aa301ec6a8857b03122ff2a02d0751f92145c82d52a1a54211ba917c017245d4ed696193b4a807122c6005401801a0d829fccf6520e6135482753ef9f8e1a747e553e384a6099411353e18b1a13aa9e7c0bd27c203020eec02103b94f362a8922a86270c4c11140b18af602c40c253c784fe1dcc8ac86baa783143433553b98b52107c25984b50a9a4ed627f8b2aa75f0f1c0e953ad8a8a13fc2b5835ea7334e641c853aba50248cc21053a5a29a10e40b28420a7330e4c8a684b2a71b15b41af53378ae611b28d7c391071e13fc8d7478ba66e1e2a30ac61506e52e4e1ee8b930bcd4e0621d838ea6eb125c1374d33803a34ca055c06101554a8e9519162a6df0d9c3744ca58b72329295fc369257d359e3138d668de31b24378464b8b7e192a3dec01d0f794db60748f48a2f7189c8bd4d5b86ae356a127c24f0f8913862dd84e087df00741f7478d80361e323cfc0110f3d4ac62db92b09677003406a801b00a12c8e2fa8b3a838b07a498c828305c608a4113824304562c8c0e2528987be12fa8cdc1bf233606ea409c6a504320954650832d102543a61218354994316f4010824d194243a4944536983d631528e8d1d105054d962dd85aaa68b004c2ff534187c617b2128c05f1e4108062dc82190042328412882050401357e0108d5ea6470d341b947478b5e1d1a2edc0250bb54c162dc82072609349601085b91a494c660f487730ee245448c781c5256e2ae2986cab125c32b6c5e152cb8b5e16aa94ac211001e06f2944c219049a09446a1528580b62d92069c46101a549de0119322a4bb474c11a4d259942093412a8219044a0bc41028d249a6746c465f81fd1a6608dc92e526989fe1962128c2b304a2079292ecce50531492e2f6924384ea187a918c36527991d1e2dc87468d0f17cc34352298d4a08649058812968b33cc5a252258b72081c10c52138bee40828fbc5f7229147a613980e4a3ab0aa49c251cf845628fe51f8226a36f130c5a251b386ca2af28cdc28503ce466a8d2c1eb177546168d29192977746148c982e3044e08a411582430346473c5dd51858ee61dc48a8918f278e2eea8b6c33f0d51196e0b6865aa267042c082472b8e5609fa502c0290216281209bc16d026d424688f85f72281411e02c8e48a01340140308edc8e7b16ec39e44078f2a2492200cfb70bee3e6a1adc5bb23f90116804804506ca0a241ad85bf0b7616dc70291850f2e1d8c82384012122101c7db93dd2271101e2d4852b0dae10842118406a1233dd485a8efd0556017c40d50478bea4fd46a4cf9b27ba445a1adc04505120d6c0348d3d008a0a248048365001246146a491290f7717d43cb87b50f7540260229047201216dc0748f53201a4f747ed5009808a0a24804835b9c0a0d6a823c045051240242df8bcf06b5402692583650bea35243b14fa38012001c9b74e67851208643528dad83ce360614e87489a934b8c0224b9180be05b45c886e48f0f1e1c0e54c9780be05b49b686e4979f1dec3ab800925cd2f06899865297231cbc0834b7f85ce1daa5afcc6923aa384259fd28b245216142364aad80ba38f253ac2f5019d1ef665f87bc94c3016c02f8e1c904f17cc89447fd847a06fa3f9c6ef23491f5e1ee861e8fab0bbc110435b8f2e0d6a3ded1b1186607f469981e3037a099419a926505311eee21480630f751d1e5c881ff037a48c40dd403ba4ca00ea39ec6590ca63e8c1de431ba3660c6a39dc3330d51180e2a9844c8bff475411e932e8bb732841268c0286370a9c5788bab039105c615493c2808b0d94074831b0b5216fc2dd804502e23f6c80f82a90bb617cc81086d70a564f0c21184210f2a101e20383768bb731d480e4407875e2f3a0b8c5bf0b5201a41b581710be6101c7b28c9b0bb63eda203c5bf0b5201a41b58407216e40cc67a85db8dae14ac8ea842125020ebc226843da58612b2203c06906ca4f14374879500b6017c2008e1d18f24754777417186ca2dc43b19173080205c43b186ef251e46dc77e4045863616ec2df80e906ca0114925813f1b223f6a022c06906ca01142fa93f520b635047cd91d5278a2af474a404580d2001c1b287630dde101c7da8f65008a3dd2203c3650ec61bbc95f91b721310c6e07480691a7a0c6c20384138be64082203c06906ca16ac0748625027e407c986901c863701a418d8d3d0012101c2f985ab095212ac1dd83bd083e0efc230842327523cf2203c06900120d942d584a909560eec3f9841e863703a40348413063617cc2fa85ab0c4e402218dc407082601a40048365063610a421e8541895216aa21ec3650fae0eea18dc0e90e760c6c1558c752009104e0348407082616ac00483650c4e12a421e84338bea10ca21ecfa11f3a0a348c2441380d216ac31384a9082617cc2fa8d49225a4184261828d23aa37f474d441380120eec1df83650866104c1558b1d18ea44b2219c42900c61f52209d12f2256) (ReplayFast.packedGroup 6 0x269e4c184d5054e33f24c1cca30552322a15ed1d3033a065c66e835906960af44c1819d0336269c50a802d073d260e8e9819d032e33741ac834b057a0d9c2c58199145e273c4c18ae3089e02fca188d66939f321426a8cc293070d9c0cb81990336260c4e789db1923047c374498386ce06740cb8199005a1ba44c1811f13152816613819d032e33742c58359069633ac64882b5054e281406782e305e632bc64a87770486359c05e4c95992233ac15386231a4e341464a4d27992233ac153819d0332018c02d8d21188e056498c898d28753416675835906ba498c6828c7b0436349c0f788c30dd12816613930d0ec202642958a04a61b0264648819d032e337467582a70b32162c59c8d27263213ac69a8ab1261a090c3bc80bd0dd200248b18096a6333244153921f288a4c6466754459922487c66792ab1a6150662c5819d032e1674a0c54438bea42424c0c19d0332066c4c0802d1391510637e86d88737113c1cd52b7814e4adc038515fa2be071aa1fc19d03320034045542b995e294e0aa8c46933b294c4ce8cee94ab50ac6754a5383d207bc669499b833a065c4cd45898b3216741ca85889397294c4e580ef14a950f609a873f22ed16261fa8588a87716641ac859d06ba0fec10d89a296132c2467652cb8b724b2aa1cc5990b26132a3d5c7ab0ee550de1448748a86b065c0cc814a9a130d9c6845433832e06641a9834b0132033c0a584b30c4e0bd2373c6e710151fae1ae835904260d4c1488199033633b46688c1d16da07a43f5543181321ba2673c35906a60d741a58ce705ce32a2a17d41d05121e24668542d8b722702a15cc27078e33baa14c19d033216742c98a690d821122a13c1e925894e86373918a8de318ec378529f86ba0d2c94f531f984e0f1c6a7529f84a61ab463c4d418512332a69fc3d924053426001931e988b35142168d5c96f30d941b48d0896d734fc6ae8c4f1a1e2896215916a941f16642ce804107e927760cb819b155e283c4ee80ff14492abe5578b6b01f62a5a557c0fd01f22aba5b6c28d1a892ace0858c1c9513162c2ce8469032e28745188b7901f22aca4c6ca89131a3412596c4d510312c2622a8c689533198451d4a89931a342c1e38c14902b1f3440a87e4943b34b422a8d40940b025c374499b965a266c04e8a8893c305b44c2c19713c22a624bbc19d033231123f6d2630ea91f4e22a8ae28f270d641ae8b6c812f0d9c1b48d20810b108c2ce859306d62afc584808504561e4c1b5859906b216741ae834b012e084c15a87d31822321c3f68cc9054e29441fa8ccf078a268a3e9c35d06b2084c0ce8353052225dc6068c8b143a26143e98289005a264a4bbc35906a60a441ac834b056a0d940cb819912ee304c0748289054e303c8b48a8d023e29624bbc35906ba084c085935519f21f4e0cc819b03d22ae44e489e90eaa1e5494f4097833a065c66e836504561fb404b8c5f01d21f4c6424097833a065c66e822b01d20d941ac819703320d4c0cd80971812318c148810b051245a44ec811f1399025e1b28359033a065c1a9819b052226d4607810b051225dc8b4809713b126d61b287d380be1f4a3f6c36506b2065c0cc8353033630446438c6501d20a44654810b251e05b44ec8797253e271a3c9c009000e06740cb819b009e01343c983bf01d232a464387ed19ba4ea463247ed83ce0efc1ac835d042a33241f185d5054e333c5028256810b2c241b5859d0b262afc1158423032e066404289b5019e10840a5821f05c60d940ce81972742001400680bd174e1fb4a10cba706b20d4c1ae834b18ca32a46438c3f02da055402353a18b1616740059165003e11ba8b5c365274131fe63e8c7f246926d6042822b084602644da87ed86ca06740cd8b070db20efc8c787ed00a9281626a862519c526d61b5859d0b262afc66d408596120dac2ce8593157e08ac4da809908320214a108365084645ac502542398d201d4620516b86ca1f4a502c359033a065c1a9835d069630fc03a8c6519ba030c66490e9190d021658489b5083202641b5859d0b262afc1158423010a002c50280250046508c8b58ac9181d45ae005802506ca509c8b58ab9159232aaa13cac91951508e1ae83590426026428a8365284650946328c87192e05b41718b0722ee08a48f58243014600b401791f0a84b0d940ce819703362c1c36c918f1572068c6348c8b005e00c40b68972a8470264a10c3650fa63042a0fc6e922d21d8413d81ca940b309c04c8b07078a2812584c36b151716742c98442936b0dac2ce8593157e08ac54580850846065c0cc814b136a1084067835306962c2417a800b0762458aa0ec28918c9499e1e48d4e9613162c2ce846e940b16642c9836b09960d641a98293199e34c414784c3140a32424dac421089e06740cb8a5119ba309c4da8b0919d526d69338c87136a3242933d2671612333a933c1e9054e3152545c36b0b3a164c55f835306ba09024cec1f103de3322356c19d032e1ab24c6d267183e0f1469346ad95161ab44ce80a113191ab60ce81970d59506e2c5819d032e1674010941988ce02fa3fcc51505c6033a3c9c19d03361fe233ec7970f261e543bd87390b460a0433e8636a52b16bc94a5291a41e1e041ec9291245d505e16d803ea82b142c08a5413a41e19c25b1cb63073d1fbe39c87eea823)))) (q (q (ReplayFast.packedGroup 6 0xeec236800922c50fce0d7899d06b20d2c15a81b313da0d641a582b5133a16641a9859d06ba0fcc6778cc90ce633e4149922305162b5c2e28ad8836706740cd81b287e706740cb82a712f229fc4ca809d15b90a464ce812706b206741a5819b18d2317c15a82a70367268c4ca802d13d505e60d7812706b206740cc859d0b260d2c3608291000a05e40d98423089a11242d8898103762e9c11582b507e6111462f8c7303de0a9c4618ac2888b065c4cb8c39189630ec0f7816d054e29fa1f9cc41132e31a20d9ca6907e606cc6748c4118d233c41e48059085e2c1a1f9c19d0336312c6858c731a96032421789b10f3626620d9c1b3033607bc1f983c913550fce0f78c6b07e6310a0bcc35d0b3a488c0ce819b00aa307c222817914d230520bcc19d03321b046028127181200141ac8353184605e41158295036d05e6217836500b216640cd93bb22ee2c1c37f807701da05e42e489ee888b049c0ce819b00aa30246098c0d03321b041ac81970b3a164c1a584491302303c15a816d054e2a7453f85c9152d0a460ce81990d82066c0d78055024e065c2ce859306ba0a4400584450b6229a40dd84230456488c2248981130e26946068c09183e3014607816d02aa292c52085c9148926960ce81990d82066c4d28c5f18e630d463181ef021605544e449a5833a066436089971872312c61d81ef021605b48f84997833a066c03a80c910962114018883e930f06740cc8c13188231a466380c91082508a222c19d03321b040cd81af00aa06cc2228997134a28144c38a1199d201146784a05982a0114611498783de261a4d2cc6b008a31da4cbcd0b008a352a4c3c1af07e511160ce81990d82310c0228c4e87e706740cb819b019221144c3897501f24ef20d9c19d033601541ac835306ba0d2c6068c8b17d230e462f81b303de03244cb4291802e06740cd81af00aa049c2c5859d0b260d741a58253044a2afc36b846d253e344c9338c2683670d641a9835d069630345f483c9191d06be1ac819d06ba066c10d8215003e003c027412786b206740cb835d03363374093801b035e06cc14883f3074a2a3a1f9c19d032e049c00d80bd06ba06cc12181af089e33741ac819b07e6079c10a800f009e0efc67a81c70ec2474c5718d2c852306cc093801b033a065c66e8359033216742c9835d1a7a0a441f99419042a1b5c36085b108990a46528819b024e06743cf8d3d0366065c66e835906a616742c9835d069626946458c9317d2323c0348233194e08541488c87088a30e40f5828908562b3a4d2c359033a065c66e8a510336049c3cf8b791a7a06cc00d80bd048606bc1ae89a50466085402a83a3162602641aa8cf4934b01a468941b3824e006c0d994190b32162c31389a5140a16d400384eb22c528160ce819b009e175402649a5824e006c0d99419033a066c31386d71a7a295c5d48ca693030bcc29880ce836716642c9819b024e06743cf801b07c6013c265800714a21e345bc8197017a2e0c1218cdd033228bca1981b30f1733b467c8ce9199231043628caa83670d5464d4127833a065c66e8c27024e008c52880bf017a090c0d98c9b13ba0d641a582b519ea06742ce859306ba066c153898106d2281490f8213088625e40f48ccb19ae10a43c58a11005a2692502c2a703961d843af91811ad22f0c17180cf0132498c68949dd8b6e26362d68d3c93030a9c6a281cb0ebe1d668c0880a836706740cb8cdd19ea06740cb8cdd184e049c0118a51017a02fc0d9899d06b20d7410d82430eb225e61ac819d032e0d2c0cd82a7056a27ac53f899501f600b456f83a313451d661ac835306ba0d2c5f48c870eb22c12381c2a7147d0e661b4805d0dd106ce2ce8243033a06642c986c10366112467a8399077e29a43818d4b0792343a381c3bf14d22de40ce819b0e0634ec625805d085a457c017879b806225f2381c3c91a250e661218d4f03de071c3b0870322e10af602e85f50f3506ce1ac835306ba0d2c6458c9317d230e41b481ef00ba457a093cc9b057a188c5028c27033a065c66e835906ba06cc1e2812718f633a490f8213199607a41e2819d032e33743118c7b19d20e643b9862318f60f1490f8d172556332a093cc27140a06cc1e382bd06ce06740cb8cdd06b206641ae821b14aa25e44c08a2f196a0e6436e8099023e049c5424399833a065c8a88c59038e113c1cc4979931a188c4d38593005e00c44ce85670b6247f44bc84990c9a2d524bcc19d032e066c4b98359069625fc07f82b512f106ce15e8623134e2814613819d032e33741ac834b0366321415a89dc990b188c4d38359032e06641a584cd145e0ad41ac835d043606740cc943b13da267436082a71956310402d8d0883670af431189a713b627741ac82bd243e0d740ce819719ba084c2da8d3d0c4613344d38a0506ce16742c9861f073e17bc3d081b30e6a026400149db833a065c66e835906960ad24d3c5990b3a0fec63d83f4857b28140ce819719ba16642c584eb057a1d843bc89a713b6285615382ab19f9276e0ce819719ba0a0c17182290486072c67a49a7833a065c66e8ca3191646140ce819719ba260a15ec19d032e337461391d3057a269c1d0839f089e02fc004898306ce0d640ce819703320d740cd898f149200b401789e313e2084c37486c10132019c08f94351875) (q (ReplayFast.packedGroup 6 0xa043c98c3507fe326c0cb8199132625f23c9c19d0332023c37d87dd0116087c002879292fb066c0ce897d032e277c66e858b0b3a02742368a2883bf344c0ef829d132b0d9493941df832e132c689836508561b8c4c18c9b033249cc37487790502077c4c9c0f901d6291a0efc19d032e337464d81990336274c4ef897d00d603fc4fa8a2b043e27e45fe89fb03be079404d8a0f003a31bc9788a208dc7326c5b28d030bee1b8c4c4c197033214544c3c0e90295260e0cb819919311dae22791788997326c2c5819d032e0d4c2c9834b05ea033c28a8533083a08a42278243099632b468e82e70ed631ac66e923919d1132e1b2834b06a60bd42c58593019e14cc1148243044e08ac20e80990a2a16641ac89871326262462e86fb05261ba42658755130526261b282290486089c115841d089e033c04c85150b320d641a985931312265437d82930996265c654828d22d1265e1b28c9b05ce015ca0e92bd1691265664d8c3b16fe30d24c4c365048626224c9c365083a113c64d8cc11ae60b9c3b5898918f9261e64d836506960d4c17a80cf0452090c2278099033a065c4c38cc11ae6015c1738c7d16ca337467c498786ca0d2c1a982f50b16033c1148243089e02642ce89871312318c37491770eaa1de48f580a70192303c4c98cab003a32fc2378ca90b7e4bba4c9d0e91935262664d8355033a065c66e8cf4930f16641ac819906a6164c0aa828d09860a542658a5e93070a34261923519ce2d223c8c4b70f21230e0ce819911851f7600687dd287d26060aa884092f3016c8b548c381161f76042932e8f17065c0cc81488e6b03a429694348df706640ce86c0888b03b443243f384561eba1d6c59906b219cc0bc83bf033a06641a9859d0b260d741a5819b056a0fcc3608445075a1bec5f48c9f1872328c4c1866114ca26a451d806b00da30345888b750f3e2afa1d6c35906960ad40d98179024e16640ce859d06ba066c8fe83ad0b62094c1d583fd044a003c0d6804c8df711141f981b302f216640ce859d03361bec2668d3d075616c41fe800f009a002c0f380691a16345c5d28d1a8df7111415383f306b20d2c15a85990ce6162c0cb86fb15362a7c39a863b0d522a8a39ac199032e067445386c118b6016422946fb87e606cc0bc859906b20d4c2ce835d0df60ef400f821b07fa0a5491746fb833616641ac867306960ad422282a70e6a05b40ce819907e61b04227878b0fba19846608c57130201646ae8c450df635123eecbcd19691e2e5e68cc28e6b286407d8b84888b0d641a582b50b3219cc0bc819d032e066c6458cef19f2111467e82ab0cc21f7450c8a9f16f603ec1d18b84888b0d641a582b50366139c1d643f386b20d2c15a8179024e06740cb835306ba066c14983f3191633e4664828b13fa0e8c39a8cab02da2a444c4809f04a62a1a1f9c35906ba08541a9829306960ad42cc8673036605e40ce819707e62fa464f8c8703d60a2c53e8993159602744c18ad107460eb21f9c35906ba08541a9829306960ad40bc819d032e11141d187350f160a9c1f98a8d168602744cf478b89ce111239ac12706ba0d2c1298656888b0d641ae821506a60a4c1a582b50b3219cc0d98197033627f41d68bcd07e70a9c2cc83590ce60fcc145819719c632a4669866102da2a7a1f9c1971aa6337c66081eb02da29fa1d6c6230cb106ce0bc812706b20d4c1ae834b0b4a16a42df85b70b760e941d483ad04a6089432b822b07e6002c14a8445043606f433f835906960ad40cb819b0366322c67c8cc9051627f20d9c35906960ad40d98c9f13061f7c64341b3836632f233fcc6918be31cc63e919d18c9111632b835906960ad42cc819d0332164c1ae819b0f3e01342658215095a1b0404c852b14222dac0228cad18d606cc64743f38b32001c258838125f906ce0ce8197054e27840b6899b013e262a0bcc1b313ba05e20d9c1790b6e06cc1dd80090c4e50e425841b3824e111409381790b6e06cc69e85a70b5e16b42c581970332167451783f30e6a026424c84a708da16742c9844316f216dc0cc835306ba2d2c1dc87eb000a000c33f87b50f2e09043c58b6b044e17d459182e32356346a39ac58b02f216dc69e859306961aa439a43f38b16164c1a5852b06471aa45aa41b38b6e34f42c5859d0b260d2c5e5846d088a1aa4295873482f305e4574834b06b20c8c0bc85bf1a7a2f2c01281270b160d640ce859d06ba066c0f1846d03ce26041f98ba711860874014879f0366335464782918fda1b4a0d9c35902f200942df81e306ba34f42c5859d1796049c23683f3118608744c08ba7052206ca461c5b10b3a164c22686d6852300942df81e303ce07941218bcb089e2ba40ce819b0f3e32fc15588c30522111464048c386ca139c68d43f386b206740cc835d0d8205644e8821c8367162c2ce81791796049c012846d130216fc0f28243089e2ba4266819d0332066c0d986c1197e2e9c1f9810b0f37219c40e43f39812453c60741b3804a16fc0f181e703ca090c5e5844f06b206740cc835d033608743cf89d1174e4ddc0d98c63186a50740aa8a58836706cc148c0570dd24f7c65441b386ca350447f4179833a066c0d7805502f206cc6068c13183e4f7460841b386b20d2c15a8179035e049c4ce829107e606cc4c184458b76162c2ce84e7076a) (ReplayFast.packedGroup 6 0x19fe04285b1036634f21d6c34b06a6033c17a81b3033602140ce879f06b20d7410e83530696033c17a8127004e0ae459283ad0cfd173650a8c9a83b326142e6411f8b16164c0ec85330c4e02144ce8499023e16941d48390823f066c042819d0f3e047c2d5499d8696009c1ac82b90366021464d8359032e0d4c0cd85ab0b620a544fe828d0512337a0ecc52b06960d4c17a8a51004e0d6415c835d0452094c2df802503c6002c0ec84ab0b55265e2d583b3001526164c28c9a932b267460f8c1103d6304a2e6cc9b032e066c2e64985930a03fc07e91f0930b326c0cb819b13e203e454149738b6e27023f5c02308d91bd60938c628d5b049c5d3412b810a005499786f503bd013604285ad06b216c41ae821506a60a6c64d819b1896310461e8c57180a0a3c0f5810b13d1009e0958027010a01344dc811f86ba02142d683530b261aac1ac85b1052608746b28cdb06ba16749118c9b032e06640cd828b0d5a1fac6a58cb5183e042c4ec8a0d141227344328607023e45a23f5c1f1184d1ab664d8197033627a43a480f914f9013604285ad0b6216940ce819b000e00240ec81e3009a0a746b28cdb05161f7c3a4822b265e1ab40f88c4b045e352a356cc05045e308a0ecc043010a16b42d88359033a0d740cd821d0f3e34b2095c085004e16b42cc83590ce616c42d385a50b160d2c15a86550d4e04ac09380430cfe0eb4696412b810a009c2d885ad0696162c2cc83590ce6169c2d282b50caa1a9c093867f0cb21334273812b1a5a287440c8ba7286600541c281de804f009c4b981d902561ab4360c367010a06640ce815919360d4c1a5812705ea033c11382290a2a026411582430fd61b041aa8caa8fd7326c1aa8c408d830d641a582b502aa0d9c8bb873f0dfe326c0cb8199033604cc03b8423083a113c40c80ff14851ab60428199033a05641ac834b056a326c6758caf188e0a9c529805b1112114a095c12b1a590766312936482570d741a582530b160d4c2ce839508de08a45708420804f021431289730b16164c0138515013214cc0938d3d18f616ec04b80030f6a076409580170022269c1c584230cfe1fac50e841083b3026404b86e90ef20d641a582b5193612640ec8c6925b231f2095c9730c4a0214013858b0b2614cc63d8d3d0b7604ac2ce8449072504ae04c809722ee1cfc00187b506ba0d2c2c585930a66049c1298515193606740cc81df0d82108c11482e30cfe287409b84111961009e042862512e60d640ce819906a60d741a5819b019e0bd40938d3d18f616ec35680150d824cbc10a8027072212cc4d380090099009e042801503be0d641a582b506f204ac33f802703b2127437a46ad8b3a164c224834b06a6033c17a8127186225cc69e85bb012e0214312859d06ba31ec129858b08da0b8c5978985002e00441c094210cfe1ab498f93a11a61261606789730c4a0d2c1a982f5010a049c69e85bb165e025c00187a1071e0efc4d38985001212d4266839f1a59261604b835906960ad464d819d0336002c026849d03ce07645618c6892e716f44bd46fb89ce2e522c4c53314e9076650e858b0b3a11b464d819b130a2a2407f80fb142504ae0ce819b00aa04ac0274085932a1cd404241af82aa1fe2042c99903b2344c211808522d63302042cd130b2616740ec844d010a16244cc8423160e0d9436e920723824cbc00281af0df51f7601680a4835f26545288d131936042c0d7816d257906be1df8c9b033a065c0cd810312e6133401783bb15d247c42db81ae8df7076421189991a2616742c9844d0fba45ac615458993320764689808506ca108c2ce8593089a01943ee932f0df6265c2c491c1098630aa4cbcc19132e333a4cdc10b0dca1c6407946f7801e1bda4ccccbd00be31e404c80cf06a60d2c09382f4932f344c0ec84231936042c2c493551a61265654581d892ef17cc2d141d983b2344a3fccc9b0dca1c8c3fc48c3821605b44ec41df833a066404541d983be1b5c0ef81d9197a065c3c9c199145d07661b281df03b2016c8bb873f024e230c21587929187016c64d8c7102aa1fe60b681310ff2132a3c9d2310f2e1e4c95e83768f27326c0cb819902da055452341d9833a06644ca81df024e076408e836506b20d4c1ae834b0f2630fc5d386e90ef2462c62b479383be049c0ec819d0332023c11588c30f2631c46328c77085231fa3c9c97719360d940ef83590696325c28a80cf0f260ae414e8623135e2e42461c19d0332023ca1f822b024e326c1b281970336230c02f816d0db2463c4cc89b519a23044214810b13bd230e6388c6518ee30240318429284907660ef82e311860d9406780990db2463c00187970f6a189c0ce8199132e314c4bb808f045650fc4cc8b2303b126666118cd7157233c24cbc19d03322652461c19d0332230c4cac6c118a5230e1b282e3019e026436e86d9231e314c09380cf01320d940ce8199011e230c1158229000a090c66d81a70346079ca0e8c9b00ae28742df8bdf0cb5264e28b8c96899705b494c917683bf132c0ef82e31305077e68984cb03be25f404c873506ca1ba43bc898796da0a024bec1970332261a0efc4cb032e06640ef8099130d077e26581df1a260d944be842924e6132c4c18d1319360a746278793054e33c24bec98306ca06740cb86e319ba265414e86e90ef2))) (q (ReplayFast.packedGroup 6 0x6ce01384be82cb009c0b241af804e0f4a0cec0272465066e013835e8333009c14c4197a57e1eea0c0c0270a8a16941af94070ada19740a383b505a617643394159804e16941de856d251612c498792b2829316942f9869d0fca1ce441686310cbe1a0a095c4350839026636483250461021603f826e809b06045f8402b804e16ec2a284e725164e341de40278b3a06640cb819d0b1616640428027009a026400a808b084603a4517859b0a2a00ac1b380030f6a0524095841482930264013819d0332021400a81590112065c026859d0b161664074859b0a2a00ac1b386e90ef20524171823d081e3342093c455247502660138735033600ac1b38027024e013464d819d032e06646248099029206bc1718c3519ba2d94620419b9312009a093c027009a065c0cc873501d250d40a4851505c600ac1b386e903361de40938987035f009c07494350a2a00ac1b3804d00061ed408e8455144e105a0cdc19d032e337464d802701d250d428a802b06ce06640a482e30e6a01340cd8b6519d9066e026802701d250d428a802b06ce065c0cc8a2f033a33740a482e30dc610b46ac412b8bee35b2093c02701d250d428a802b06ce065c0cc8a2f0e6a01346388c830bee000c3da8415085a31da04cc0e9004d013604c897d004d00ae0268d2d033602140ce879f099a326c2c58359032e16741a5812701f603f40d7812b056a262c0158aa50fd60632015c35906960ad41ae821b005607620d7c12b172a06742c581970b3a3374236418d8b6e478a0a3c5bb0ca504a62d283a5071d049e093812902571cd40134129804e066c042819d0f3e13341ac819703320d4c1a58129000a0024012814b056a0a5409585ad0b6e34fc24f85aa825702141ac835d043607649178994825302142668aa5004e066c0ce879f0b1616744c1812908da2e52094c027099a021464d8359032e0d741a5819b056a086c0ec8995002e002c0a389e501fe285a093c19b010a06743cf84cd004e0d640cb835d004602f45528cdd13b6260c10d821f03b2265408fc5b1158d01360138735004e065c3c9804c819b1ba43bc8bc2812f139c5e6404d809a033404b8d211a7231bc2fb806100061ed450e8416819b009c074808519360d640ce834b03361e7ca1a8099019a0da4559887309ce351c15c82ab0f35033601380e9286a02644c182e30dd21de44c3802701d250d404c91770f6235b40cd8085033a1e7c04c8c9b0dd21de42fb8417082a113c21180cd17862d9461786fb1825033604c8c9b0216207c14e80cd19360a9c2e68c6909ce28c2066c19b010a06743cf835906ba00945ca89ff158212643e2821c809b009c0748085023a326c0ce8197033650d404c804d019a1e7c0118ab3017e289c067c3690ed503360428c9b02161cdc60c404d804e03a4a1a80991936013404b941b19d60a9c40e404d804e03a43c59435012a021408e859906b206740cb818d03320d4c2c9819b004602fc05e8677009a27544f1897f154a28e42fc8673246e30b4364832b019a28dc51a801714662d5c181829b04c6281c16281d4809b009c0ce8197004602fc1d1808501d250d424c8567075e129405e819b0f3e1e2c1ac819906ba337410f812b042625cc2d58995009a27244ba806b13cd009e2c583530b260d2c08f80270b1101de5248a62804f009c0428199033a056403b8c5b1986016c0678d3506ce06bc0cb8cdd0d8101de0428199033a056403b8127004e16642c580cf09d6326c0cb8199033650ac42d887f01f62252093ccbd019e02140cc819d02b201dc623805b0dd2033c08f80771a7225dc6954077993632f426a89991032113c1b386e9010a06640ce8159023e108420e85150846049c08f859306a617e48bb86ff0dd2009c2cc858b019e13ac0cc81291ac6055403b8a710c02168a094c11f0b260d4c2fc858b0696009c08f86190b32033c275819902aa50f4539867b14e1049e62e8977189d047e01380cf010a06740cc812902b21ab408f8caf139e06ca08fc127010a06640ce812902b21ab40678c9b032e0e0c0b683ad03be047c529887e823f04a40428199033a056435683ad023e077e0ef8c9a875b02140cc819d025205643568027019e34d41b381ae8707326c0428199033a04a40ac86ad004e033c6378c8103bf13540d9c819089e4dc2094c0cf010a025c0d9801503be108c0938383025231c496d8c7682530e0c0678097004e4a3c3da81291a8e34d46b084550bea48ea094cc9b019e025c1c1805f0dba481c37487790ff24a3c3da87a10b16167423480270b3213ac1d68d211a5617d420a812917850eb664d819d032e066c9d884d50d762e7c157898f0ff628c41df8b09005a307400e804e8707033c0138c9b198632bc6588cbb18c613542fa88208367033c0138c9b0d5a06cc6618caf1962135440c84550de906ce04286ad019e025c0138c9b03661b748ac8127070606be62d81af19010e0e35d83bf285206cc64d84d5024e1ab406780970dba456401385990b1613ac1ac819706a60d2c0cd829b057250bc4fe41b38d5a033c04b8127023d05e631384ac823f033c657942b0ff231ba067c085019e005c00a834b06a6047c17a8229253a089a08fc085036605e41c18d3c819f02141a9834b023e033c17a83ad07b205e21d6c3530696047c06782f50cfe0eb24c2c5bf1a79) (q (ReplayFast.packedGroup 6 0xd940e942b185660ac40cc4bdf804616ec9f94bb78a56106a5d4c28b1006462a5a1c28d16852e9e004800714aa0eea32dc05f0cb510f62dd862509ce16ac2cb8bc1172e146c21e4b9789ce117c22c85bb0336267c28483bb001229025c7c49117592e1631284b493b315ec05d89d897070d941e18c1724ba168a104c209036d198e284866296ff006c06a93ce96a70a9c5a94b7b85b6044a5bcc0250b7e07825bac0170b620c6a333c5b707b216b42f386670a122712559c367275d02d61ec8ab28103020417986570016054405a8b738676355a5b6c28d1ecd2dae57482ba96af36fc81f81ef20510b7e28882df0ce126565a689951ba12d360f481eb1bf52d265e481b88c670a2c5b886c70c652d0e1448e5e968306cc294817693232d049358990965701746884823851e208c0f592d310192c5602e898283bf00540ef4b1188ba008c1ea83b6961310d40cd4b0587863382575d3c10cd6131c1c84ae184ea2e2a56fc3670b4504ae22c812a82b3169c0ac4add852e242a565c305004a16fc988941115952b6625a84b315af138c568c4c903352aee0458abb01192b2e932819889d316ec2744ac78912125c05f4ab5878628844c84ab38b5a0eec1dc879b153716b452a4a9989221daa54bd441006902ae2fa80aa9523079c9174a8f8086002a390c28501e519960c981950cca00d43768720951b4e0c32c4a8b8a9a066a059c48d01651ca636e920702051bf637e872895131ccc40b4a87a40e4d0a542c2ab278d1e7633084d505561e722ffc23d0bfe08940348a8500151fe615787f8950b1d9c11f933f015a09a440480e50b1e48aa541c2b9068a0a5253fc595241929f6030936e94eb016c1b3943c94e7001c0028a718b76139c25a84b114cb0ef4945856d0a8a495c0cd4a638c4a139c97e46ad860a1ab252fc55b0f8e136252bc56d090e066a3ebc5b70bda1f5c2f44a558ae61daa529c3d90b6e16b4273862507760ed400280091a7e25d425a4a518b621ef2525c50924d1292614492e6827b0a3409e8bb6948f09fc8ab93fa948b0f0c3e941db973e076c5e14a418c4a12cc258851b09be066a51dc52d087610d421c84c7033628dc51cc57b159128de0a8814b0612473251ac52d0dc6281c51a800b146e0de41d584ae946f10d421c8391098e066c271845f076928d621c800506fa0eec26e86f4946710bc8bf40b381664c02502c661189a477228bc5f70a2e34420e3ca05038d1fbe2df8b2484e709cc06f45d18cc22ed43f785d094631d9c6948656905320a41e18b96905320a47f94a2f829627640a74a2ba4f61742514c2a91531289e1159368944313345eb83748f2312c428a879081032fcc297876705e602040a74a15844e089417782eb142928762fa8429182d18561e481f10c2928668e98795142f4c8c5714a078b4e14b450384b4942b091c0cc4a13a65218d20acc159096928467cf8a0f89ce3e2a503c5a70a5a1d1c2594a05813e00da4ffc3bd251606724fdc52b096511a62b68009000a13dc1c683930912169c23484b10a3605924ebc269247d0cfe19f89d6935314041d189a893f316542818ae908dd27de00f89c307b62dca4fac56d08d927ce17a832f044911c64ef847093e30a244bf49ef80c6145c2fb8aee93db07a45dd49eb899227944f383a3083e4d5a4f4cf4b1f823fcc9ee8fd293cf0e341c580070b4e12ca4f2c4ad095e169c58a49c58b5a34fc8da8c61000a0b744e28aa493c701748e049e1860e188617881988bc709d42f186208cc70fa490143d18b8a0f4433149df862a468a075c0eb13e603b458540eb81e203ac4fb49db85be14448f749d98662062a4ebc57d030d27562a6848f0335274e249808493a3144416f866e81f3274407c89f101fe27aa07cc0f901f62b7a4e8ca8313ae03f453f46498c92271218fc6cf063e19ec2b28b8e939f189427284b4939b407c7a982af1fb527262bd844a936b0c1419781988077005c01285bf03c22c94917940f066a00ea4d7c4c70335177e979853105e6177a4d5d1bb0d8249ba4d4c48907f5269e20e81af083d269621d823093470abc26a8104933f14344cec4890335266614590b289d313a41de4995a14607c4819498f9ba60a2c6de498b9f3a0a2c7af49898516368a4c3cf6905163ee24c1c3690dd525fe1468fca92fb16fc5ca928b0ada066a3aecab102da1d724bac56d0a8a131c2ce819b035e2ad241ec5a90961208602185aa903b0a9c3fcc1cb0fd7476408347c98552467a2abc557062e48aa3ddc289051a371a3cdc48707ca0e3a3c9c4b125ee12d20efc5ad071e10fc0ef478b87860dc2013c4b1004e4e6201dc02700751dae01391ae8e8f009c9da4735804e4eaa37ac02716551b8e01393b88dc3009ca0346c1804e4eb2356c027231119fe01393a48cef009c950465f804e4a2230cc0270e8d17360138f728b3f009c96f459d804e4f922cdc02715d5166601393388b2f009c9514593804e4cd22c8c027256910de01384368b17009c9994589804e20f225fc02725490f4e01392268493009c12443ad804e1f221c1c0272299093e013824e86bf009c8d3435d804e1b821acc02716990d4e0138d428697009c900432b804e4782192c02723fd0c0e01391d6858b009c68a429b804e47ea14cc027180508c6013920483bf009c2cf41d9804e165a0eac0270b21) (ReplayFast.packedGroup 6 0x248408baf20810916122828d01d201a48ce833721011f1e3e384d68fd701a4820459382da1faa19dc2a90b250cde0cf829713421f842d2800900be05b40c186d90dd2463c97441838012229419b818306760792625c0590dc906863b9874f05020ca40d04baf83c606b41134b7b85122eba4d0c9a100d2357c84049a196f6268403493dd1f0526860348c4b13420da49eb8d9121b9312e4d0836900d217f41538c75185b17d486d4b7b80d2312c2d78b7b048a3d6a5bdc9a100d209147c085f500d209147c2828f13420da49a9414382861b4a4d0c0690fe64edc86648c380d243323f9c0690086430a3f0c0691e151f6e2fa87a580c6260a32dc0c7014517f60348f828bb34a4c2c780e4866f0a5c45283370305175e15491ab0fe61d8a2eac2a903d6164e8cc89ac86730aa458d42b586d217d43b14245989616bc03480430b4a002407482970f4a0914862828f1fc20ad414e82a720f24c140f192191026375c5bd824b1e06060c46142b580d2010c8628fe121820a3c2d28007135a1f6c3a487730ef208ac11781e7240e089c1128e77065e0ad46eb833916763e8c06a83f1022e0d3c99f43399fc23c0c0c1816d00be229437442b583d2042c83c8101102605b4781424598961e9407480690b4e169412285d90baa0f8c2c982b5099a139c27183a3185a312414589ad0fbe1dcc1159207226636ac6ec836900c6089c5c8815b06c6362c03c8dc8856b01a462587a5048a0f8c2d285a70bb217542c983df022a175c2d78297056a2ee46f0828902161f6c13f886514121dec2fe8762856b0ad400485a5077a01a462587a5048a0f8c2d385d90baa164c1ef81150b5e0a5c074828b0fbe08ac19c82bb13fa15ec1b18226867316942d38069189609142ec85d50b261e944d683e30fbe08ac3b982b500120ef407480070fde2de4121833501660ae41a7933f067238fc32d88131c250ce603485a5001208bc835865b10263c2215ac0090b4a0ef40348c4b0f4a09141f185a70bb217542c983df022a0f742d7829701d2196432983390af20ad48ae85971abe11b215ac069056a0d3c3f08c5b1bc2042c0f489a098b701a4145874903d237741458069000e1f7c3a4822b045e07a46bd933f016608923f0c069000e41fc84187df045608bc1128e6501664cfa2c9c29d054e0aac3f791db2109091662587a50b5e0a5c07480690b4a00241dd83b9099a1374273844f0fc20454616828b048a0a741558a8724323fb46f182430216219440980571e1d091662587a500d2169400483bb099a139c3f08c2d094e13741dc89ad0ee2463c3b9920700d2001c3f3822b226637749e582251af602cc04685930112121c1224c2d9bc2439c08582ab05121ea23f0c5a500120eec2738c4b0f4a01a43258a870fc2316a543c2a718591f862d28009077613344d68a87286d1e962d7829701d201a402185a50012001c81d90431f7e0a3462e9029054e202c3b98779240e454462f83bb099a139c3d28105208a36fc08487e117b5317e39283df07c636fc08a810b10ca040464880f298bb01a42d79043051a03a47df804320760a5c2d385a50012192c97d8dbf022a042c43287a5077a0eec22785d50fde2de414e82431036015c0318ee5276e40f23d2c10b099a139c82282ab0f4a202a62dc069008643149588289286e133413f8a8783ce1dcc543933098b3091c4044c57851a291a629c5530d31313e372871927f5312e03490d485630ac42c44c498b4a00241dc85a500120ef421083830839311e2108079028a09522f3d24b0bcd31161ab834f0482310e4f982269883146c0cd4c3f85160c7a592c5070dc12a0e243855b14a914ce2a381770a65156e2b98cd88323064429f855a8a8b151492b897c93f307fc592478b87861e2c5ec839e863f07c40d242fb85f60c7a0c0c5a70301074e1b381d28997017c26540818a5e02024cac19f1329145e0318516939714344fc49c5859a2a0a2ffc0130bfd03ae07589ca932716dc4e2475d80be1d721e8c48107a101362c3804c89070da44c940d1890603425bec365237d2a6e2838b7c8f371e6c54d4a3581d228d251dc0e9147525f6012897c94a3004452849fb8c4e27ea61ec00f23911e6e2d6879a98770ffca214bed865a2fb261cc015270130d600794088f7b003c3de4a738c4a29ca52bc54714ad281e0748a0693ab141c4ea430b8a920c2a618c5b922a530be2be916c89c3007c2704497892e01248f44c19a4a22de254bc36502162a5a3adc01f0eb502d600480070b6e02d2563c009000e031405f8ac718322fba616c2ab210930ae1538fd697e30cc417a4ac780122b1c5f84b3185123bba134c26923cd0f2e1b6853b16620f2a167c21d042e0b3c5fe42e1852e0b82613c455223d30761468c1c9847122c23644f985520aac7ba43d189f20f42609cc131b250b8610b82e082230a9c1548110983f0a9c71c4c1d851241c260cc493071d305e3b484d885930a241644c1583aa2c4a4edc2df2562276a609c1e91df9304619e832f0d29303e2ba873a948714a42104193a4221aa208dc1930abe03ec08d49c78a8e15ac0cd407780ee290c07f80fd138d18566d28f691f5218547c34c0d96ae376c0f58dc8981315b42908459033530162dd84e70769200e401828098072b645f4c52703350d2e118843508720d2c19284208567)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5494e44bf8abe0e5c2788a5e89431e9c22d84a0895700dc25f44a1806e46ec61c87a72586141c0edc4630335010e25584a1008640fc2dc9028808700dc2bf8043094217f41b392590c2640bc2de81db20c9184e1b385b50b7240dc7ac8e5105562af43bc880b206917f682585b92055128692c811d0956010c0e084a1209640ec2da905305760aa435d93c31caa058455e81551111128625590410bfa1b9c5ee81e70c2649642d48043006e001c35c84a107260e448dd84390cfe12b428a852b0a46066c1f490671cb20b9c53a44a1800e1ae40e082a9023a16a425084c70992108420f819d16aa10ec1bc85c1147e31145d68afc8dcf184c2fe836724b212ac8228f69054e072c121822905c61aec9428e608d7700dc2bf46138b6a418a2fec36724b212ac01b87610ebe46042fe86130b6a40fc55e8e590aff46ec21d857e8c273da4153880b20ed17f692c84ab00861d7c8c0919305ce0aa431c876123a607042e085fd173e113c9b890748bfb1d7c8c0876123a60d9c7ad8abd101617f41df83e915c6113c210841d0f4e2d0473145fd8e3a397a274c2a9230912ae92c804320c616d42dc90731eca0aac1b2904f27f240cc5c88eef278a474c3988abd0d761fd44d18e5d077e3714084878c8643137c25641db9ec2412c31c84d5055617045c88eeb036b311c12a844f05c6076a021c04320c616dc01b80090b5649dc25584a9083e0eec21183bf2082011419093a91dd906c600481b5006e001c1dc84e9058a066c910841a808702d48314037808600dc0d885b11ec9166e1eb84dd077512ee0b6805f02161ca2021c037008612ec0d885b1209d136e15382ab206d12ee01b81b10b62136c83982ab006e06c42d685b120c641c433084bb0b4e1694004828d10161dcc3b888110d8e1f3431a8bb5099a12dc34e83bb251612b483a83d703a9136e0d885b1006e41c400485a50b5a0cdc25d85a7036a0a5c27383bb251649d4146837b06fe371408a84ad0216075497a8a011412181450644bb836216c401b90688073510401c4425884a12ec58f862f165112ee316862b164110965878b0d0c522c2a128c58d0a0a1e3417e424581f227f40f881eb131d07962fb86ea836b0f5c5fa4175977a06142bd83bc806f00dc0e08174834307949b98b8b06920ae20c1c06304a100de0ba8183006e4fc401b817503d634bc0c1406988820e3201bc175270e060c0da828b036216b42d88069008616940048297048a10941dd9275077e0dec1bf82171b3e07a4a1b86d315a62b3c0d088c115aa0aa43aa84bb09821bb49f684db157a00dc03187cb08fe1db42184425830606c42d6824509ce3ea412dc2a90fce0a2c11582250486089c17187c8848b06c42d680431f1906d60d885ad0efa06c42d68043036a03a47f941b583064aac3b99207054e06c42d6943703ce07a40da878501d236c20dac1b10b4a00240848105099a0eec93a83d70229060e0c181b10b5a44d20c1c17527ba3eca0bac043036a05d48808d5f0362060c122812b08be096c574837b07ae310420f425b836204ac22f83a30b3610e426e819a848b060c0d885b1052e05d4144824504b61094798425b8bfa090c0d885b1052e05d41448183048a113c78f80e92002015c7cc4245889e0da478f85fd01d2090c8008d51048a3e620c1c1b102ea0a242d882970b4a002462483b907b6096c0c189d70bf9096e0d885a500120ee41ed825b1bfd060e0d885b10b4a0da448288491e3e0274074818284b731240d885ad04b644542128f2884b7169400483b9077e07c418f874f0eaa1bb48b8825b0dd1166e0d88007071a12745744317862e502a2abc909120e240c432860501da24342ab8886866f2f1491e83b884d709ac30e4175808605d419b8d5f1e2e017c0748ff6866f357c0ba859b00be018402c81b1000e03a480183371c91166e0d8800701d23b6c0318a611e420cde21d87a70256117c2cd841f071a146c25383d712f9096e12d805f027d05d60ba8289036216c414b85a527a60da46af80e91e42060c801816d1f35096e6af8ec482eb0a240d885b1052e010c2d283371abe4f4c0ba8f1701d23fdc0c1816d1f2105d66af85fd0b4a0a245e7880d036216c414b85ad0256312422f859b24a2241c48484bb098205d43098c49089e117c1218289036216b40748189048a403421e825b203d184e1448f2b087a3cec12dc2ab176a181c3f3417588be04fc08e8189114a3b1409f9251121205d40c786cf1f4a184c21e87d91f6a482441d8bb5121e1a7412d45fd8512169400481e51b5a078219bc289008644246af82991892117c79c8243089e03a480e81891f66091619b8056836b06c42d88297215606d414482450bfa312437345fd851206d412285fd036a0a2412286e7a7ea4d422fec44f05124edc77e80e91fb64e4c7ba424586d2091484c80e9276e117c7ed8f75030a3bf419bc16d114909161b48c49213106d6021908e836306c403490e0836317f407480691fd20a3407489a10fc201a42d2800902da091419b83690fd606d43f988c31892117c0c29081114a10f40d889c503c506d612283370fd626843f0816d051a03a4153880b0ee645440e58243045228fc8f681b511490cde4d087e100be0a340ad89a10fc2017c14692ff048a0b8c373829d066d1b9e4d087e100be1b9a19bc0690b4a) (q (ReplayFast.packedGroup 6 0x10fc1c783e515fa43b25abc36706d23fc47428163168f055443f499d961213245db899d071d2bf63358afc9683193451e8b1f23f92ca62378bb693bf277c3554b21924224ac3148928963f00dc2c841938c9a15d40c9472b86d20d9400680131bb240f489982890e552c3e94e8228961b4d1c0738bef06922efa584c43916112c2e20e8c09083d2bf633088b895bb107420f845910752b561b290e095a70da41b290cc94130e2c9e0935b072600541df87c506d201bc0d18ad306d207c488c8f97051e042c504886483470da46e18df71bea37bc147866115b901be1b4806f1b8637dc6fa81a31bdd01be1b4806f15a7417482b8f5f20be297e330810b10f101be1b48ad300de3e747cb81a394be34ba037c369021645c4436885f0dda28b43a7883f034634bc0378e9695a70da41b38a1122564c9c8b8425f82aa3ffa068c3671102223444d887f110a097c04d80d080db042c41f406b95a601ac03688dc95a7223c0378882959f139c6074ab99076107a54bc9eb03352a26340838a82d3255407780ed121e05a444f4a7586ce43c252fc661145528f61b3836921e128865a3880a942f21ec33c887c8c8b0414544864494131f1414b4a0586ce0d948614a0189c643d24d1d2530a8e1c5a4d0c4c32655260e2fa89828dcf1ed4373479189ce1e441a1498f8b7e12c42a284b48fd716dc94587eb077524162de834309ce151425848c38a5a1b8a3f9cc0d16ae1fcc0f8907c918316142b583fd07692226210883b8a463102413c9c7084120560f78ba490232ec41388351267d1fce0f48b568fd70f7c0cd41f983f207ec0cc47e7940a4cec40a46cf8d9e1b2c3668bf68c5718ac5ac8b5b0c522d72315c7e70c562f423f3c62d0c5e2f8a315c62b17a51d7684090e31f061d747f447e1a1b639fc11790408fb317d474a47cd9876209c84847cb8c5e18b451e47c9806e169c8b74771a586141c0cd475f80be3842397c06300c23832394ce691c8638bc70b8e990e370abc38840d98332092406c4209801e08dc104470f806e169c5c88a1f192d036600d80d9279d15160128544897717dc3b144b9863e1c6c41c440b806e169c8e9879514420e7a202c36908090f06030845503a50e862d292ea86c300dc0078360856700dc159436d804648da165c0e90b210ace2738158826712e41e0837480e700dc5dc836500e644840528f3300c20db475381331c0200341b08fad08a642b2099cbb9014a3ccc099910300e644840308455078a0aca099c36d1d4e0b2c5dc8073224202947998061074238040998289011e3eb21d0c36d1d4e0dc601b8d0682670db4753807322420294799806105962ee41b280371a0e380437487550ec20dc45dc836500e644840528f3300c20db475380371a0e380436e870d160e0efc01282991796090c2278133005e029a1b6c07322422ee4215840b06da01cc89080a51e6601845dc8365003e009470090ad1f5a2f1c3aa83a086db01cc8908bb908560294799806106ca00dc2d385a506da440c583939d00060efc25b87b50772113c5f0841086db01cc8908bb908560db2205c36d220504ce1658bb902661d540d1822b034a01cc89080a51e6601842d2870f0fde12ec13d840b202e28543b3820516ce1c762fb9138881701cc89080a51e662ee47d6806106ca169402b8c9708162d9a387c29d09770b2c0998755034608ac099877923a10db60399121014a3ccc5dc829180c200dc2d387fb17b24e72099c073224202947998061052102960528d5f2159023e211836522d2313c4cd822b06da054c54b80c7011d0296039912105962ee41b28037014a38046538ea700ba04cc3bc8289249245a2099c073224200dc6538ea700ba0a42052c0a52206008c09943a185962ee41b28ab90456089c1718b648523498c5dc4133859607a401b8159099a3eb436982a70e9e481c89940a58e3a2ee41e2807322420d9498e4073940e1d7c5dc8365006e169480b84bb00e6440c93b801f1a0e3ccc14d8ea7089e055436c86dd0e0e1c3495b877100ae3eb2039d01709761d7c39487a117720d9401b85a7014a3ccc653801b1d4e055437286d90e461c1c039844f074213340998a750a2a12d2099cd5f215a1d7c1658bb906ca0b8c1148227048608aca0f40738842107428a8423026601cc0b5870e814b405c3e48bb90e521e5c3d08a17077e12ec3af836505221f2c7d686dd0e1a1b9439781e702da015c05281c3018e040408480548f972ee41b2875f0dca1cbc3948797089e0e5c210841d0a2a108c1bb8fad02da132c07681028f932ee41b2875f059612ec85686d9231e1b948c0801d0b4a29223b8c243013608a41718046897738043b890ad1abe3ccc3af87290f2e1e845dc84bb006e169c1e2931b06ea0e6e21184b7083a0e6c25847719c020b2c3af8bb906ca1b6436e918f22a24ae23b6c7550ec24ae2148c75f05960a445dc475f8e521e5c3d08bb9006e1694503901700be016c7998ea724ee329c8818e01078a0dcc1a693588977440c0128bb906ca00dc5038159202e3eb426684ba8e530b2c3ab872904560a240d347298596089c1718b7a8e3b1bbc3ab82cb1abe0dc695c90ac846b474c3ca823506e11b9e3cb8b228d73005421f838c8437073c1da80230b6e007c09c821a8c2714144e345fd8926271a2f8c04926e915fe03f85f089e3) (ReplayFast.packedGroup 6 0x73410881fd001a0da41b384cd0b62190c0ef850107b60f9c024804102ca3c4c87a9089033648dc2bb8ff11f1605b40b382430ff1077e2b38a6909fe126424e849b087e2b6438941cd86d20d941b38de71bb2137427183ab00d207340cd843f14d1073627181df042e009403481cc820f00a42e586fd09ba138c2ab810700d2066c21f8a69042e00940e64069802a132403441cd802a1374271819b15561ae2083c5570b961bf4014836906ca13348688f7d2192041c0028013042e505c2df810b055621ac32288670b8a07345708876820f0da42e5836521921bf47be90d103ce1334083802520f62e94867410786d2172c1b28f050dfa3df4868855709ba48dc5de8fe302da041c83d82af0576229a083c8ab005200042668bcb0556113c453810705a21cb442e91eb0fb9155e2e586fd03ce0da41b284cd077e0eac868862f1ef90eae1d584e309ba00541ea819b0aae190a37ec029007e0da41b390f721de43d487687130a020fec2c7924d21e611ac37e471386ce0da487690f521de0d9485e803f21ee4934879869d0cc225b497a846b0a9e154c4f346fd8d3a1a56330896c8b9700fc1b4836506ce172c87b90bd21de16b432194171f161a2e23590f30ca31a74324c10b10f5190e26488008c5f0aac89986fd22e1172e2718ad303bf0f640ef406da82e01b213ad223185209d45bc4557806e002a290c52112ce24d42e488ce8a43148446285c5119914862e585c7126504be0b688a6807f04bc2738627007e163c28e852f0aa6153c0ec8037165e1482297c699181e1a4a290c52115a50a4e127809d04bf21543148856849f22e431488ba82cf05b44578843013e228a068c3d507220e2c00288d6807f04bc27184e70c4e14841b48365159e126401f86510d521a2c1a283470c920344149824f219e43447be82ab11fd0346097803f0ca2138c27386a9067a2ff43138acf0d161264290836906ca03442e18973152a2c9c67f40d1825e00fc32884e309ce1aa419e8bfd068e19241a483450c4e2b3c34584990a5e13740cd852106d2187456983d5049e2bf435c821523de059c1208425161e448482e8e97045e239a01fc627025e138c2738acf093214bc28a84dd0a42133401f86950fd225cc176812f09ba133429084e70932093c92684e303360f5435c881515fa14bc389814505c614541b4816704be00140128023071a085c394871b0926034212fc52f093204bc26e84e30336093c266852109ce49341ea86b9102a1c4c57e91ef02ce0514171851506d2155c2d283af0b7e0e2c10b8493268e1ca438d80d1884a18bc3218b59043e097c068471ba00a3e748958f230e36426a2abc3d50d720da45628337091a121c2ab912516b3059c1b484250c5e190c10f824104da19840688e9502aa401a2abc369222a446482b828f0aad2bf61ea801f15ea49fc2d288d7890e2b1240ac36906ae0d3c30e82411682109416b82cd05aa2b2c3c288151f2e446c57e9095055e235a40ac36911ce2d6482f902d1ebe20546e14b5996b208bc891909725823e625acce2f1d324b0473448e791ca239c2e388be96830da4892442586d210943178afd0cc2448c82f822f1d312bf688a9057045e3a42317c951121618bc4b647e98c4e1a54171836906ca433c7f190d11efa0bc43f48afd164e16fc0129373055609343888f04964f0d941b48f7d21a241ec15782bb06212bf61b4836505b20b3457e47e986ca0da47be90d1219e189c34a866f0fd22fb457ecacb20f60abc47fc91b123a18a448b47e986ca0da47be90d105720c5e1558311923a245c31788fe807f189c09784e309ce2b3c26e819b0a420da41b283110fd21aac1a28351069e0ae401f8973152a433c8688f7d0b5e0aac81e828b11fd00fe09784e709ba19bc18b84990a420da430e8ad307aa093c35c803f15fa2c3c59385c5129e24240788898964f21ac49780ed11192c3e88a90571d2203ae11780ea95fb254448580f11135148609785210c4e138c273852b159f2d546078b26954f16dc1ec85ad0bcd203e09585030ad7066c2b586f48c87213c316862910920c4442b45218c4e04bc290880f02df1a4c5678698825f04bc31386430a3a05bc349880f8aa61b5a0b7c6430c4e14742c68583025e0da41b28367217a13245f984b31fe2001c01b880107263e2c2758e850aa6155431c81550d2e227c44b889d06c614640b7887e8c87189c0978b550a5628f224ac39307060e42135c3e70335064e0038037072104be0978037032634f2097cb410d620da41b28367099a164485e90f321ea04bc2d285ad0b6243b492690490c86203c8c786c706ce0da4876866121de0a3c6979235063e2ed40f381eb0c0e379c8448967003a09ac0f0412f86ce2d041b4859121de0d9485e85750d6213340978bf30a5e12dc27f84c90336125460786a9185e0d146b8412f86ce16441b48365217a2d0487785750d62133455384b709fe1264264819b092a04bc6178afc892b0d9c1b490f521e60d9485e8015087e0e3c24a83e521da19ac3308643127e259c40786050d8e18c2097c36706d23fc45a08e8502c6055444b812f181e222a553c59106ce0da47f8862706ca42f487990ef168212cc013851d154e093c00a90491d0a058c117828f02aa221c441830d161d2bf61b3836921ea43cc1b290bd09fe13240cd8b57002a))) (q (ReplayFast.packedGroup 6 0x104034803f09ba2b7490b84e3086e09cc1a28349065a27cc12081ad035606a41358275894a129c4cb427389ba2b74271806906c609d401f82f506a20d3c992827322c109d638b85fd144509ce15c803f09ba2b7490b82530b9a09ae3a380dc84a300dc254880681bb0c5c56a406989ba2b7427180e90a5a1c5c37a8555145d01261b390c280832b4ca0b803f06d20d9c02480410b1a13746f382731f150106024804104a2163c264806909ce09ac2b3924313260372135c04904a2163c1358643008201a40118583074609d41be836d1619093e12788b084eb0944264806909ce0f64135858f00922822135c04100d201242d685b101bb176c10b406984a213242c785830092505c0f3803f06d20d9c87b90ef1bce3e2c27580690c4a28b474280dd20922ffc3a786ed04d600dc2d684b321e60a4c1fd92f50d3a1832135c625099245c41df81930da20e2a06ec36906ce43bc01f90f7002e0372128c36906ce0104024825104d63e2c6f39417007e09ce1b4836721de1a2c87b426b89c6008c2ce819b15822b141ea85bf0ace085a128c049282e01040f3803f06d21334235806d09ce2b5c2ce83d51796008c560821725ba29a45d9849305fa0f440778b41021f043c34e912f174a427a087d123174a425a077c2d51f3901b61b48367039a3e2a024d417008209ac02480110a0213fc12840498082505c135804909922b5c0cd84e500d9012602480ef021e01b2135c01100360f9c06d804e821f0da41b3804921de00fc87b8011008243cc34e83cd006e459206ec5b100df0f941e6406d86d20d9c0248e8501ba13ac135904902ee1f12024c0410036505c3c6810f0092035428084eb0ae64f42020c04115a5012e1b483670edd010602584dd00de2b5ca0b80410f3e124c24689f68083012c26e806f15ae0f54a0b803f099211ac24d806d00820da413982750b26174430682d5021625cc92683d110f21984897869d2245183643d802d126d17464b985cb86d200fc6fc8df10d3a37dc92686951bdd164e1b48857107e0b540858df90d3a37c216acf990d3a3e8213ac3691e4637d474b8559019220fa037c04b09c61374036804103ce0da426680ef04e609d41df83d907aa066c9e0806f0aa6505c2c98df51d2e156416a883e8b27097c1b485cb0b2637ba2e5c36905aa38bc3178e988b2737dc6ce85578556288216ac36901923c943178ebe84bf097c427406f80da012c13a83d907aa4f0402080ef077e079c3e2941700dd09d6036804b008203bc13982d504ea0e2c00284e30aae112c560455780da012c02080ef04e60b5413a838b0ace138c10b844b179509d6a0b80050326159c01f85a50b4e16b41c483b90966493410b92f50aae122c13a455786d20bf41e8855710f221ac2e288768aaf0da42ac8557126a215449f8967005a18146f845578c52155a2accf9d021637d22abc94f0b8a24ba1e8d11d222a1a7488c42fd86d221ec4b68857126e25a401685c51bdd0b560c9856701de480c1c8838d042e169c3688bcb090e0bf2077c01107b62bf457a8193071a0bf42d386d0809701b40f3836906ce43d41e882d5156e43b421890f30e26493433083bf0096254443c80ef0ba110c61b4836721de00fc1f290f685ab0f441b4836700823a1478990ef007e43dc6f3827301920b5442b83e58d3a43ca16ac84f007e156442080f101da212441f82d517cd0f461b4836700823a1478990ef007e43dc03684c921e611ac34e826b1bce09cc186c0c910ad09ae1b4836721de00fc87b90f30d3a132423581df0e2616b413541df86d20d9c87990f507da4f040ef426b80220da41b390ef007e43dc879869d0b421c4c1c7821108464124117810d851e1842036c041007e0da41b3863909ce139426f8a0f21ee43bc7898e8500da13240e690f3033611aca0b802900221a741f3887b126e0434186838f1506124c4a48857013a027c13588ba861b079c1b483670b4216b42d892dd209225b41178bff07a218343a8406d86d20d9c02084e71d0a43bc01f90f709be18940368011156e43cc96e869d079a00dc2d884b320924bd4117896d12a623a4316826d04820c3448643cd86d20d9c742862507260e44013848f089203a42a985551fe20eae0aa889c85a305b45a3406d86d20d9c02084e71d0a3c4c5078de704e60324036429386d20d9c87790f721e61a7442b92f508d6154c2598037165d010601f836906ca0d9c02084e709ca137c50790f7217a43bc78990f30d3a043c0e680690b1e11ac14940698336190c03485ad07f50a4e4a986b907ca26a424b87811292215c149809f04d72dcc47d41cd86ce0da46f390ef21ee43cc34e8365217a1324a0a846b0c91043e1b4836709ce43bc01f90f709ca137c1b290bd21e61a7450780650052073424c84c9033611aca0b8473087e0f9c4b1887b128224dc0878535079a1ee421841cd86d20d9c87790f706ca42f4879869d0c4a079c2d08ab725ba041c2d280370b6212cc824851525ea254c4b6862d034a1d4441586830d62360432a4107802a190c135839080830da41b38107039a0104569804901ba41220efc69521d903761b3836921ea079c7c582ab286d012626e84e307b601a40cd80dd282e1e7a020c107039a00340f3836906ca13340fe804115524344782907b003e3df491b82af17b6164c7f14041820e) (q (ReplayFast.packedGroup 6 0x9a2239c487089e0d940cd854d095e12b407486250eb9115e20c81df08be0d942df8ae913aa0f8425784ad0b1600dc31287bd21c2438c82087e11f060aac3ef444590a6212c2e2885488632a9455380050cc509ce22f841903be09cc1fdc2c5064a2c221f2c00515490f3e4b7895b0c82246a1c4c7b70fee39f212ec34506660972192c4c705e3064c257427386ca106424381df04e60bc4872858d02f2141c28485971a7a16ec313880705762a5430d832324122d52191c36511e223d447c88ef11ee171431f90d885e3163422f84190486439431385971a7a16ec11482f106450c5e44a889f0c76226a139c58b03be106422f8487033615542a6827284eb00dc2d5427388c2117c1b284af02f203a47c48f111d063fbc0c282d083bf077c1c4832504e609d41d7845f0832118401f8365062e439478584dd0336154c2aa826b145e43847f481850d3a0d060b688ba84eb09cc19284dd104d09ce1b2834104e6077c01f8473090e123c24883cf149e09d487243cf80d20da41b388bf11ca237c46d856507c909d61e78325090e123c23983650682077c03484e721c61acc13a836906ce23444a4893707cb115c3df86ae84eb077c1b28325062e121c2478bcb2102139c87182af0682133433d86790842124c24385870a5a3fa438882751e150f3e2498491091e121c2c38365064a0d0413981df00d225a447288cd1266251c429867b0cf200bc4938961043e23dc04f8ddf1e1614b400f934686830d0401f857524350d0613988eb06822e3c4b54341807e09cc4758a4f12e20e240ef836506ce0d04863869d21890d0613988eb00d2234c0ef8365068210641c1894b127217241e7802316de43521e7c5c908ee0d941b3857f10b200bc1e7877f100a1aba1a0c03f04e623ac52789710d9601a4469838903be0d941b3871712ca15fc29b8859032a121421083a312721d1c01785c912aa0f3c27a87a30e8a1f0c2c084c50aba1a7445e8de5068201521c4c36503be436a139c32503be139c1b290e30456089c2738225065e09cc18b4325940a077e21a843900da05941c1842082cf10ec0748a3680df01b41c1806f08720594210410d86ce3e4c7fc81671e3101be0368501021a0fec1bc837b06fa00fc1b4836721ee43bc0ef84e5020e01ba0efc03f0862485c0ef410d80da0de41bd837d0a0201a401f836915ea0f3427184e70336154c575935b01d604346f783d10c923e5a086d35b00d200fc1b4810d0b9607c40f782150076427415d8f6f0cc20aac48d410d86d237d40f881ef042a00ec84d40eb86d2232446888cf10be18a42ac406d81d613fc56b80eb0a9a13fc0cd8577070a0e1c52a86c100d200fc1b48367021a10ec87b90ef093a01b423590f31f162cec34e8f13129222ec04e816d10ae3fc4a06814a821b03ac2a68385070e29543608421089103ae211803f06d20d9c2b380eb021a0e249018005002a20dc5608e850aaa154c82490f721de08bc1f283248713043407581930712111493e8177096616a42d383b9000a1daa222c389032600541c885a7096613744e34389821a064c1c480150722169c259871309be271a1c4c4490da21894389410d81d6108441d85030c2614b421d843907120f342b3842300d200fc0b1810d06ce11141128c290a42412c743822f21f11116470886101da220a1c4c56b00d2140c2f78c01175a0892192c5a1113a254c078861081d715cc0c98567007e03ac21c85550aa61b442d3876b00220a5c9ad8213842608561b490611ebe370c82e810b10f61a7482c421386d207442ac828910c907461478887088a241a075c5730336137426f80eb106e1e6c38940eb8ae6066c26e85050a06064c2b3842300d200fc21d84190dc61b7c14b810d08320d9c113822513b230a451b852102c643e474380eb209504361b385a1045609c429090ff21f243f4825869d021901a601f804100d207442b9821306a6085421d843908322c240b283250a06064c37184b30b4e1dac008849504da09041a78388892b1064113822513b2099c51b8c450713179c10e421580d207442b9821306a6010410a850102ca20ec4f5435389fe2b4210ac06914d20e2c93f85ad042e01a410981d10ae601041e68d5f08dd084e0e8804100d200fc244848714d208544f3838b0d7249fc29685ad188a4c2c109421583a2121c0208499083d074601f804100d212a428084ff084207443d385ad0a5a064c2b3841d0712002c622821304ce073c10a421386a608948b083490481074602080690952165428084ff084212942968567007e12544d580110b56084c10b81d1188a2da41a9421380d212a427f80410b2a14042108495094a14b44d580110ace00fca168c4504260d241338352895301a402084a9086a209a255d10d22021a7488444a9883a010224dc60511c90f3626e84e316120ecc27184dd161211641d18ad71076279a1d9c12b1076106a1b1c4ab235101a6034831786ca3e0a149c0e9118501a61b283672186139c034836521c509d60119346835b0aec0d4c69d123903765808b03083901a650284e309ba010456e8069035208a4113826701ba12942e685fd083206b42d283b30b6e09d49a381ab027208520d6c267053649dc2d5801f04a606b41a3821281bb01040d48227045200fc26e8add242e1d1c3c186b501b909ae01b85408353) (ReplayFast.packedGroup 6 0x2b04037848f09262f2c04c40af8a4202ba04cc4cd06d202fc060816b0486207484c404d8186048c01f804906d20d9c87790f7035a04e404c806d009a0514010858309ca422415d90f308d6280415481a88137042c42f404d8186048c036806f028a0fb48d4804c813301241b483670b1e123c249809b0132379a0d6c069007e01241c38379039a01b400d8ba2827301241b3803f06d243dc87781230272160c2728177140246a415590f308d600840d64139807e01240a2806d0d7216542998138828b0e0c2808139896618942754123807e01241b48367094e12740c980e9091e140403783d907da3fc46f390f71f160454173810b10ea21a4192885b024649c442e40c380920da41b28367217a2f7c01190d10186133427184471efa0aac395800b06da04e49a385530e1104e61b4836506ce42f47be803f21a6432c26e84e301d245f48678dd9022a1942061c36906ca01241b390bd17be43440118b95077a41ec2db82a921923df49ee903d147e08f4223409b86ce0da401f90f700d243bc879846b0d3a026a057c3d105f9026e42b8937005f00bc468409980220fe2042c023076d0126024827303be4dc4564809906ca021409c822922c2089417a857f065a026c47988f5114623bc42380ff013a3af204dc1df04e60264024808502720d9456493710452458417a832d044a15fc0578945109a22bc48a809b01fe3af2057c0990092021409c8365044a15fc78580a1013e210a042c04904e6021405780c2810b01241399371159202641b28367092604e406280050046006c0108fe1218e375c7bd808520f20b9c15382830ee645440e48b3903ce07a485f903b0b5e06ea09cc04904e602be11481450841012604c8365015e012208dc85d013a21ba069c493260102be13981df01320d940578595091e12441da83b7180a16dc0118169027219c413340af83be09cc2108523172a086c564883b02362f7c06980230b4a16dc1db91f50a1a143c5869347057602bc13981df26e202641b29345242e1fcc10b88d11192233c07c86291f09046e0ef827306ca026408d83b5076e30142d485b7027200240b4861b14d6099e29090d4823709cc0ef8b9506ca10842918ac9031220ec27693710a8e086c121809913aa197c286850f13ae186c12f82e3044e2afc1328a4f073a1fcc10b82530d9e211446688811192232c46388a110be0c64242853f013a046a12fc36521024c543bb421b84e6097c247821b06ca0d9c04c90c2815f02bc0c4425f86ca0d9c04c81df04e6430c116c01f076d086e1f0888882d3099c10d409984e610d404c8421021b131c41d40998132077c139810d0841012e23b804a821b148c16280f1876a064c41e4099887210d421d827303be108c56493710132058c21092170a4620ec27684c7021a0b8c113822d2436227c0b489550a1e03c42b3825f121d08b61b380010b421b24116889d112619ec29e8d37220e3ff474782d10c1e459a116c367062e08b433d9325052a254c16b80ed10f508b61b383170cf6254c078890c821b131c9b88ac9021a238444188d913e64c9407888d4821b131c9b88ac9045a087c18382f5068e0d2419882950482159c907922f0be2030c086422d845a222a12fcc4523f108b649080f112024c9414a82d701da21a209ac76909ad0436086849904be093c04e862a813308ac1399371159210d421d836708420c0c11392170a2a20ec17184ed098e27cc17b8309264a02647448e8f1caa0a24486869d1d1902661b380991fea41340aa8289110d02661b283670b4208b411790551f8233340aa8135113a224c443873f0e861a7435084c5050e1dd4417876505060264344404b8aca012a168c891112a11dc2af804a84e70fec21d831108c615ec2c1827308320d9c7458f1702ce058c7fb82d11f211296085849482e705541b4887f113e225c44e81730a3112661b38f1b1e2a38547698f1902aa1a7444e4457a61212ba13bcbb104ee2042188c31107f709cc50243258aaa4a4a188c1df083209cc21d843906222c22191c95901f622da188c325098e0fac4cf850f095e05e425680e90c4a11ac18843179d1e05547fe431182c60d9c30b831122263a3c1918ffc8623058c1b3849506220fec18b8e8b02aa3fda1fdc10b1bd90c461b38f9084e710640ef845f07f610640ef845f06ca0c4413984571f0511ce2dd8625172e2f0222bc4570b1a0d9424c87eb001212bc2398dde89330d9486a445786ca4ac486a427386221064139867508c2117c1b2848703be066c2a9854d095e12b40748625030a185c24c92b11e0e3dfc7f2866b08ae435a24cc365022a12546ef810b1f05125650b88748623117c20c848703be170c188849503360ff42a684af095a00242d483ba892b0c4420c836503be3e0c2e183651bbe11cc25784ad001216a431283bb21c64f04870810b0a1e198443c447386ca12dc2838ae921c2420414682a7148d115e0b6824e82d305a443e432382aa0c5a188c46106ca3c2c191824305320c8c12181df083209cc33a846108be0d94243843d242e08941149161057615fc22b819b0a9a12bc07482f5068e0a548708f83150e0c4222bc01f0b1a0f8422683bb001a16a4941804e8647077c20c846108be115c00f85c3090e48f4239858d07c2138422683bb057600342d484ad0a12142c191804f0afe)))) (q (q (ReplayFast.packedGroup 6 0x12442498c610e2a3c8c74b924d016902760178123005a03a40618049013202745748387098e02c404f40b5a23237d40648444813f002c00f8115013d02c60748625180a121c601409f86d2426c89582a905761564433402f824600b4061802f0142027a017c069005d027e091802d01d2030c0248369179a026404e84b7070e0e14263809f028a300c29389cf0b5249d41da8b6b282a15ec0a8814b146e0b8c34680870712085414b828b175227f416a409f818601240168123013a0e141c380e901322f341b484870922124c0c683b7180a08b42358aeb282a164c17e81d105aa0f442908169016221bc04f886281630da40858df2814303a404c848f06f20f5c5f484ae805f048c061804906d200fc273806d005e123c2488c61249a14841e8409d81d2026425784b10a4e16a42d380d1033620dc8e3402f8246030c02484e7013a01b42c7848f0922124c57e846b126e318442b802f0b9501b6061806f07b201b204ec12309ba139c06180490a9a0de456b846b0922124c6308715249a505417e4001800205b41559348805b01241b48367005a43cc024836906ce00b405880c3013a0de47f880a121ee0b9c0258f1300020a3405f82810ee61de43ba92070e8620ac05a8515095a18947c590f502da0aac72d8130816b01241b483670d0e43ba050c0c3013a0de405a80b100920da40258367005a3c4c02681790a4a29fc1f5850f1bce3e2c0c2810b0141027605a80b106d201241b3802d1fe2012c78980c321e6027417884b7070a02fc2a6814521ee189c7c5816d01c215f48f6869a81c30d9c1b490f3051a2d5c4529345052d02fe146804906d20d9c17388030d3a43ba04ec0c3016202d40168049017e15c4292804906ce0da487b804b09ee43cc7f88f131a46347c87792f50d3a24dc4ae8949117611d404e816d097e215c0ab940d113902fe2a381450326487205ac02d06d201241b380c3087e3a1424984870b0e163c7f8804b1e26058c0aa88911082027404f8b5703122212058c04906d2012c1b3802d1e26030c01f80b121de43dc05a806d0b1e124c23590f30d3a215c4a4809d177a22ea05ac04906ce00b41b4803f21ee43bc7f8804b1e26030c247850100de0fb46f390f30d3a02d422085531d0a038418640b586ce0da401f90f721de43cc34e819b08d615dc45d816d1f1500b6061802d016a123c1ec806e816b012c02480c3005a2ef42738069007e0da4036858f09223184926846b0a423c747ff8f9707a20d02058c0c300960124243855b00d900b6061804b009203c4243802d13ea021631285bb090e0d0c256803706f22e9a016c049018603c4243804b06d200b42d683d9154a4ac405a85b715f2001404c89f51392480c5ce819d06b250545b580b10cde0d5c1a782dd01ca30dc9e685eb171e4cfc74a80851daa3afc0aa807681632a9c061408586d204bc80381731d3100b602480c301e2121c0258369005a276c2368585022a045c1ed835705b649e403ec521222d00b602480f100960da40168ebf08960da4024804b1e4a3c742c2857b0cd63c8c33080be805b012406180f1090e012c016801124ea0f6c3cf87850b4a16a42df85d3072202c42bf80e312ea12d42368aeb00ca01f42bc81cd057605d45578085064603f403b84fb0d9a12044ab88b311c60bfc29c417586d23e7c06983ce805b03c4024804b01860da401683bf06f60de41be83a5074e06bc0bc84af02ea4f040e6855902363e7c7cb8f4d1b3a3e840698a29051a0b9c7b7890b12522714565411b86d2077c042866102350216042895a83bf042c6f741cd86d221e442e80d302da401c52e86612009034e7cf8f970cc23e72016c0f1090e0124025836915d211b44e485850af219ac15d802d10fa219c42e88730c8203fc7cf402d80920da42ac80d3009601241b48f9f1f2e3dbc6ce81ef0cc224d4467802d23d22152078c0490096030c1b48b95031a07341db8c05076a03c41168005001216942d484c715d612d408a930303a202842ac8f9b01a70da4069811b821637da069c0d311660aec07e40d386d205b407d8daf1faa3ffc498803117490286025886f10ba046c050883f01a6218a0e8c04b00920da46c68f1d1e4a3afc52f8f22839b030c0c68b950092012c1b483bf06f20f5c1ed81d100120ef408a85a90b7612b498181cd1e4204be15d81df025e0abc453891901f6219a097c3691faa0aac09741df86d23e6a07ec0fd01f6229a0e8c049096218940d641cd80920da489341ad86d2449c1b481a9a22e37cc8928a292131030e1b4836500924332025c04915a60da4024836721e2030c025848700460f640368aa4828b15344d740c38096121c037804901860de4091846507ae0f6c0d9859d009a12b42a98625022a185c09cc3691f3637cc25291288247012451e40c38096121c037804906d20d9c061854d098e167487840c3890e064c25784b10ada295c2d484670046166a05fc95b10f2021607d88b8809701240258a3c809b07540bc404b809a030c0248b1117be008c5608085077a0f5c1bd837906fa0f6c2d4836d096212b408a81b303aa15c42b78ac7017e01fc03e827716820da49e092f5049e400c0c786cf0096048459089f307120c140e882148097224444a88931132227c27784c1009502662a3854d095d013602483691f36030c024804d0046) (q (ReplayFast.packedGroup 6 0x3b417b929b112904d62b486c9005a0d9c07d886d10e221e441f812f8c7604d42134119805a0d9c4af8955128625bc43e88590ac61b3407d8c17084d03fe1b2802d0dae01ac533807d08b220ec26e809d007a0b8c11382650a46301c28d84730c2e494c5748253068a0d1c905811912be22f448f80ff1f05046626e8ae909da00b41b2812f0962002494d87eb0296055c0ac811912260544447415986ca245c0a8889282af246444a8121139904662b4818f25360d9408c8911111a054632081211fd9046629d86c906ca0d9c23d86a30d861f0c3a08769098a046426b84d90052042c31d9195052a19b408987cb1415052e364802d06ce22b445988ab1162229c43f856108f619043e38190825f13742d483bb0bf2007c05993170d9213b401683670a2219b42e1812f031e15a40a5893b126225340a883ca829715a4364802d06ca05640a5894102ae21b20a5c151029505661b2895310e2055e33d80fb1f11054623d847f1095052e29d818f06ce1b0c1e5876910d603ec26c412f8d9200b41b388ad1166210c45588b10ac2065423f83ca81e300b436b807d0a4601ac28d8459107613742398a6724a60274078812e828f000449688fd065e0bd4098c35104a504be26e8ae90247000412f40f18c2e13740008365074a0e9c1ef899f0a1e012c30d85ab030a04bc09188f511f2218c07888fc825f0d9445e88b3115222e4346863b049e439a091c3650246257c496887d0d1a087c07d80b51f01048e1b281170d1a087c05a90da822f0d94491892910d203c631d80fb1f0d02463128a410a4612ca035c02d083e1074035848b1076500c1128271024616b41f4810d071501ae0788471005a107c28d8a67083a0d9c08b8225044e04c49498091242a02d47fa8e8900d6260205ac02d016a04bc303860b127904be016812e826300b41b28367218e4304862869d016a04be4a0860912d1024600a8090822f03c40168a6706ce08ac0918231022e413488191071fea0a3c91a8753230204a61738280822f00b420f851b06ce0a5c1648116824703c4238802d14ce00041b28367218e3f8486090c50d3a23ec10f82e71255045e0168903121218144ef890c81fb12240ce40e388b6076a05ac02d11d2126c46e409b86d2425482b8def1f2e07a404d4051814200444e189f707b6007c02881290b4e00dc24680b507190276050809c81c3137456e404b806e0562000c36906ca012c00090cc817f161c46040018096090c016836506ce430c03e85150a3614ac29692531e1601bc22c883b09ba11cc871822905c60d947f480011f05012e07180e10096090c01683671bd602fc07e807d0d02043207ec367005a03943e2904f01e24424255846b05162434114822522c247e4533834705e902fe1b380f1005a02fc4f3838d0a3614b400a8ff702c611ac25583ab1d1502fe1b3802d14d2413c07884b701fa0054745836722120a3c88084ab017d03f61b39109005a29a4827828f096e0e3c25585ad0c6e43ec4068757063d03c601686d681c70384025802d06ce0044078910901c629a493f838f209e12dc01b8d2f051e1d4c39c86370b2212aa071c02d01c60f9c0168ab881e300b400880e101e216941c783930a0e0f9c55c40f183ce00b40bf80e10096090c1b38c2521f6423c0f58231209d039628d89eb0835038e263936081c3012c51e40bfa4be4f2a04fc9c30b4a49d203ec02d083d01be016841c8097012c01683690142027403783d507b601f42d380370b620dfc25884b303b201a427392f50cd6027c88b407d80de0f6c1ea83bf005a028404e824300960da403e80c3017e1f1425b84c901c225f4370849f028e02c2070c36901a202c45fe829d224a37cc62b8f9a81a316ec3128b850ca600244ff40bf805a090c025806f07aa0f6c03e80c3014202fc167821706920d441ab826d172a2ff406889eb033a0ae4312814681a316fc012802d01420274025836912fa07542a291950c8601b414b8425224902fe0168243009601bc1ea83db00fa030c050809d06d202fc88b40c387aa02849e086730b7629cc31282d30726197426489ff0dc2034205fcb79005a012c1df83d507b601f4050809d06d202fc264819b018616ec31286530ade27fc068c0091709030e25b905b224a449c4119098817f2de4016804b014202741b4839314e602c60d49126813f045410a80eb03e2068a03ec02d0142027427184e706a62822037c02d01420274037804b06d229a404f89c3071e29cc335807d008301045748216813f00b453480a1013a01bc02580b1004a0da404f9124816b132456b8c1518061e4c1da40b18b4a00b4050809d00960da41dd82b300d2493403e40a1898e0f5c0c9838b071a0014987409d82560ecc41d845f152d01be025806f0256186a037c243009600b41b4809d00de4494012809f171229a204fc369222e42647cd919d20b502761b4804b222e00b4266806909ce2f145bc91271f3629a484c91252582416a037c369222e00b489283370b4a16a42df85bb13862c6484c91271be612dc26381ef0cc219ac41188cf20b6178c534406d94e60acc1c9404b805a16b41ec85b707160e3c0028ac1154a495c0348c6109162b5a024c5b1268900be2d88d6a805b030c0168123005e123c1ec806f014100be01781230186012c0248369013a01a4273806d087e) (ReplayFast.packedGroup 6 0x27b46db82a918e905ce6dd82a913e22c6a05ccc610172199c59941598002400c7e481a702b240440f59023203217d496a4159834e3f2480181590baa000480585f502e505668078159202d076e0009426834f26340b4414383d6050a099c001051617dc5b8918f034e069412c87e5105a0a84152813303ea0c0417286330c7a1a12099c001054a0a8414585f716e2463c0d381a504b22b7c3ca813323a61fd4964935909a218fc25e84510d3e18ca0ebcca71dad06567e08fc7032a10a409341afa00606bc2fb91a5202507461e28d18839b4e8c6db41af855206b600092a683533adc7128ca71b3506567e381951c76017459141a380021ba20d0c001231906567e08fc71d9a10a4653917f1b4d064680b92ab1ea1063e115915103172cf4111418988562cac5f28c9c80d7008c03583ba82d305a47f690191f9a4e8c811416982d23f6a0c2c5b31a7905a68018169030217d412d9016830300042eb4175800205ce14582a915e105a60008fc70bea175a0acc2a90bea07ac09c4157880a3b720a8c1e90271052e012800a82930004156869d084629ec31b414785164e5209cc0010fc504d6000842f16ed04be31285af1499048e000924726b9046e0008b6082332f3c1df91b6822f00040f4814280630a2c15584d515f62a143a4877300624aba087c00115e1041e20583a081ff189463d40fb8002284a078c4b7027903be261813c81db473c9b4406b80d60ee2075c625120903860228c6681a700040f240ab8566008c76680371f8a16b47df8fc701563f0c2fa8061018710a402040ab80023f1c41980370b4e139c25884b7068614542cb81491f9d009e7df8011099a034c31380c30012006c2c884b3004e3b347e185150156075a069c0011f7e2adc2668fcf01c2189426f84e501a600dc0eb84b312ee474c1cf83bf24fe271c21f8b090a65034e00880d281c303847e240c39f7e2adc7e280c301c33f3415484cd14423f2a061cfbf0022133426f84e50186034e1c88393020e0efc5848e3b1f86017468440c39f7e004454740b583de13342738f451f820a9c1e382568167107c9408602809f142c283804e8163189c2268449098e1cd45aa40af890e2a2a04fc2a9054e3e7a04dc00123bd01b61538f8680d713742ce40698552409a028c62509661d1c5c240418c4a1e4201fc6eb000300040358ad2805b194c2a1865c800300041b4806b14e900060358001005a0da4050804100a200fc52984e714e6045404d858707aa2c446028a6915d20e34034867317320b4c1a383570316094c036898b11d9026e01f862509ce00b4050809b006e0d0c0c084b0813700fc53984e714a600b40508393071e030c068403f805a01ac0208051014202bc04d8ad7007e0e2c1ec8a08807f00b405080af01362b5c3e284e3033600fc035804100a204541b485a7006e16b456c8b410cd615242e580eb042a07c488b409b815e00fc266809f005a0284035804100a204541b4858f07aa29a45e580b10b5a026a058c09f07aa2f2c0168a690b1e02bc01f84cd014201ac0208051022a0da41c780051582026e5a0846b0cd6026c2e5821501c207c408788d0815f027c01680af07aa0edc1da80050b4a0e3a057c02d00fa027c5ca806b008201441b480af14d20efc05840af805a010403580510142045403e866b013e2e5430d806b013614841df81ac813f0104016806b0142014408a809f13d6152426487c5052e163c1b781d50425027e01680a100d60104028811506d2027c01f84e3074611ac0cd848d0916318433580ae813f00b4050859d00d60104028811500fa19ac034819b033a27d43e4857b013e00942df803b18322de498982970166034c05a8d3d0bf203b4436887710f2217441f887d092a21cc29a848509e61bc2076c06b06d2046c2ac409f805a028403e866b00d60104028811500020aec0ba806d002e48bc8d68bc9052a0d1c12988f510c603ec451406d80d60da414b809b048a27f4146905c80d300b403e80a100d60104028811507aa122c5348ae90a42026a020c0ed005a01a403e809f042e0094025806b00820284036897d13ca0e0440384a3001501b6076802d00d201f404f82170b7e009403681a100d62e54126925480db00b4034807d013e03b410b802500d601041ea80a125ba01b4068c4c901a1034e03583691316034c48540ed805a0284034807d25ba29a43e283d5099203b4068c5bb0c4a194c59280d081db00b453483bf00d201f404f80ed00d606b2076c02d014201a404f8a690b621f142648bfb00d600942df854513fe34f4235813881c301ac1b480d301de25b205ac8b512ae03ec43a407d87ca2cda037c315232a107a035c02d00d6494c36b802d083e01bc05a802d0a46107403e830b044d02d6016841f061608a2037c02d00d60274037803d0532048a037c06b00de500c07680b508be01f6016806b14ce06241b292f908b201f404e8add01c210f410f87710a12142c57490e501e222a408b814681e30d941738fe881db01ac016809d06ca436a03ec02d083a00b403e851b00d6299c29192530dae02741b38459107613b426e84730c2e03c4171803d180e03fc1f083df133e143c4eb861b01da22b445e88b3116222e442186c90ac204ba076c02d06ca0c7408c86c90ad23e0c09a893b129a25644ad887310a214ec23e8263058e))) (q (ReplayFast.packedGroup 6 0x29b4733900300c23b6a0c2c0eb0c4a06520abc28902ad05a640c8b3515dd024e05a8fe90126400c013924f006e03ac6af8fc91fee06140b48337878629b40e98403160d05a66af81691dae007441483c08127400c01382910c4a493c69281d501250a4607f80ea82b3011407540b5816a407a0abc21b044646043ab92e682674bb412b40b59fd2400c01380b502b23f241489213200604cc40981f523a6086c8c081571fee291475b4133a0263fcc65b8cb30382403c099828682d3357c0b4432d84461d5c10d918125dd0a4680181592426400c0138fc903ea086c8c085db1ea6055e57d815682370a2408d4159816a009c80181591f9a3fb48088627204616ac14582911ff60f0c1e08d5f1dbd0a4601283a10522068a192c5f50647018401f4159804e05648014219987e366a0ebd00f1e9e00c46d84169a01e3fcc76b828b14fa0e820acc6270b56357c0ac8fc8824f0a2c02a40b59fd205a405a8fc9004e400c90981d706462b7c3ca87b3202a10a48bf81271b6a081c10c8eda864700040fa87570ef6292401084051da5075e909901b1ffa10a40fa87950f6645fc0938dbb244a3b820e6ce49039a36d20b4c0271f9205a40eb8fec852301847338ede83af400c811828b0bb63b7c03081d7053a0bda0ebd00320460a2c2ed8edf00c200940f181e70fda06920c8c207268105ee022831e82d33f2401390030bb6056680e8edb0516018402a8f52822f1f3c0f240b5816a009c80181171fce3f842fa8adf1a4a10147684117804e400c6928d3d03aa045c2148ff705223b6a08bcff51db203f653e8ade812700dc0c481f50f2a1ecc07e8093164503f67fa8a7d1db102d67e4802720063fa46928d3d004a075480e90151db60a2c214806127b20e82049c06102d1015615582f68083066c1ee806a804f3f6c00dc0fd0126010400d900302b2484c05a802700aa075c0c840279f823f2c7e782150d8e0c8c7e5862506d64fbc01384b712fe18da013c027096102d68019213016a045c02ad003242601520b9c32d187d045e08b8db0816b18947e28fc11b4e07bc05a83c703ca04e4379829d1519056600d80fd01260104801815902f603fc0b941d7a01e1df4615828682e7075c0b9405583d601520b9d00b0bea05ca0bdcfc11f8e17d40f29159064a3f1c00891651d9a05ec59a878882b3024c0ac432d8eae088a192cfcb064704b4153828682b3400c7e4815903af07ac0ea8055842a04e48c782a700a907562fa901481fb024c020801b0c4a139c53981d50352002401b859b07760ef401680fd0992488425641a989ce18941a184b1098e06a460541d58036010404980850012075a042c4e70c4a166c1dd928b077a00b40ea808513d603f20ebc0410036189404984e7068612c42638a65005a008c35e869127c608a20e6cca71db506a62b7802c832305cc80140ff806e47f2055c1a32711024e02080ff003501067f48041200602ac909801b1f92064404981a913d2400c21481f5143a1adc3ca840500ba45fc1b98ed71c8a20946d841a98c4a3fdc21481f5031228743ca87b31c8a45fc09381d71b6106468019213201607948a8934b1ea1024e02280be808302ac00d8fc90082400c909819108520c940fa821b0f2a1ecc8c0917f06e6049c1df81a914da01740e693a31dba024c72541cd9b364aac6db41a9a006086c8c081f50f661e543128189164606a4955832303990c9610d91811ff24aac7a54191a006484c10d918103210c8e7258ca72011010627392b10646139c31280450f2612c45ef84b700810c8e7a893971b65065610a821322e61ec40ca431f80061b9a05fc4e70c4a0d0c3c984b114ca302c00f80be8003000425d431d80021f9a18dc001134100e6000803886330004387431780024dfa18ac00118950c4600092c4861b00049f3430b80024d7a182c0010fa10c06000899a85ff00045ba40cd8002033217ec00113c50bde000881a85e300044bb42e58002132a16ec00127410b6e000867c85af000455e42d580022f1a168c001192d0b3e0008452858f00041aa415b8002056a157c00123c90ab60008b64854b000418d42a180022e42147c00127210a1e0008c7484e7000458e4271800245a2133c0010bc90996000928e84c70004156425f80022b0a12dc001103d096600086dc84af000436c424f800245da122c0010dc9088e0008762843700043f2421580022dc2109c00122a907d600085a283cb00048ee40038002000a03ac00100e9015e000805683bf00043a640478002011a0d7c001230d069e0009182831700048d5418580c201740b4cd0d0e5d02ae055818482b3403c7a781471b6102ae00d90030156405480185f5203a050e000939e8083400c2fa84290f8201043cb806120121dec9558eb6815700042e186231f7e3f1c2fa8d3d006e02ac5b885a322e61ecc0ca401b9fb600040b4900302b2006c8138fcd0bee062c0a19010831700042e19027200617dc811828b031636e455b84b701f61d8c63a82c10e4e03d4088c4fd0221062e00081e9162d006e7e4815902d2006c0d74173800200442d19165080a3b5a02acf4f25523d5200dd00300360fb40b9401b8002069c25d86ef0b5a05cc008817f173a0aa40e481e70bda2744337805300aa0d1c1a7801b0afe0bd40c541a780024094154921318e905ce00081730bee) (q (ReplayFast.packedGroup 6 0x53629893c925e6053419e40d78812035a0c9c591006e189c1ad833281af0cf4179806d0a56189c06b81931da1035e03682f3061a0b8406b430d8c4e14ac71f81938b220596210841f07ae10e40c9816509590b8602c830d07720e347f640d780da0bcc17080d71c7d0b8631380590b2200dc170838d062e0d6c54a901085e70cf41b5806d05e60f3c1dc834d00b2475476f434da3aa3932179c06d0a56189c2c88421083e4a0401b834d071634f20a6c2f30cae1d9c05d808702990dce1b98377077e12dc289438fa48a1e6219ec53105e6195c3b384f10bbe0cf434b40d7869a0e3c71282a701ae28fc5138e44871f0d341c78eb701ae0a9c0768ed6871f0d3402c831701ae0b3c7a740d78766035a1a6ce411da60164170c1611ff1074e1a681d281af0e3c06b427980da410213bc05b00be383a12ec3c5143108e62db9276833b010c41040d796122c2a036c1c1023a06741ca806d081610342ca852b0c4e164436b8821000e002412e82770b82137c256917b0a12142c027864f0d7a085c170823f0332092406b823904f1097629586270b1a106412e917a809f035402744198b0a16d4354917a881b103420e84210a5210da206c46301c610dc963440b80da10260ce852b08424a041ca846f0af245ea201c2a702e21cc49d843fb9a1a07da1d0d1d30ed90e26646926c80db0674036839503820fec1c4852b0c4e164436b882108720f5c1d085c087f70e249c38e3127d638aa1c4d1d507122c7c0fb4389983e4e12036c19d00b60c340ce805b062e01b40b083cf21ad01b6036819d072a14ac2c886d708424a0401b844d08c607dc2c6838887db1db4703430d8b2200dc18643e985120e1e15482f680db067403683e9070e0fb470c8a61062d0fb602f83171d3d08662c8803704310fa602d83e6870f0e1c2d681f707d2388415493c323a608621f4c5ad043209943d043e7834649b21c3c05b0b5a0c3667987a1043314ac31386d707ae0afa0b0c1a30ef20a2c10c918a80db0e1c0368e131e1a0c34784406d870e017c0368161062e39ea0b0c2d526f64352036c3871cfe07041c3819d023a0e741f2828902aa0aec0b0829700da29621f2c6230b6a0f86410859087af10d42a6852b01610f462ba8b54838f07a49ac83c5038d0f3e29586270dae1084211844f273a2f5440c43cb80b6017c70c438786d606741ca8386877314ac3118395250210841a2846e84d309a411243b780b60b3a1d9c5950b1a2a9c4078430875739fc870830d21b50e9e230858522fa341a0edc28b03b50e9600a843b134e30e21d1c2a7055d0e7602f838c81b303641248a92871f117c521438d834605c20cec329033a1b5c2d485bb066614ac210928107170ebc25692c3016103e63f980f8866714ac2cc917b083e161419942c98166113434c86930b061cea0cec52b0b5207040ce838f0b2245ec20f80070012108421d82c90af20e2c2e0838d07390e3e29585a90b221b5c940838f087202c40c9867f09590e3e2c882c90012001c0ce81c1071e17021d0cb55073b1934256438f8a56108436b85a9068a0e2c1c684ad0c9a02cc349438d884612dc9618a9b015e142c36d81e703d607a40298de8871742fc862919d1ef50d1627293090959067629585a90b6a06748bd841f084215e4199c6a9068a0ccc35f419d8a5616a41c58591000e1b5c2109281173a10e40ce8b54871716d42958387083e10849408463071216342264389815e13ac02643878a561084940846f0b0a4c242b9804c87071b44594430d85160c320b7c9fb22c6189c295834309c605ba1bfc28b05ed05be567854f02dd0d5602f831686532c7c69e41df80ba39320e6c21b0652077a049c09306fe0d54801809306163f241be837f039a0e141c185c10b4a407c7f48289203a0a5c33083871b6a00445758389049a4594112813f04562d3a1c4d00300f63b6c22a8b5a870f30fc0f883c714550e161c18ff6839b07341aac5bd1fb507361c181cd1fee0f0c80f8355027d07361c18ff7039a0cdc206840918410e0e2df8fda86ff0df41bf8fc887034f749b6437fa03a46747a9437d861640320e6c3c30b5207d40c4932123a612dc3e984b1099a20e40e6437b85520a1a185c0930b720c2c7ed4353842a0a248c8821a86534604924430b812616d480f91d51f91075e02e8e3e8127009c04988132006484c0eb42f1a6e633dc15c41d783ea400c2028eda8233068c17840938126009c0eb9003023232843118c7b1f920dec00e830b0bea36cc8058ed91fea0f1c1e0430ba0060df41918ed702e6361a10cc32904e1075e801802701263f243138d3d1382357c0eb85f5202e402c76c828b00c20c2c6d9801d06a5075e801802701263f2408c8d3d1abe189c4e08157003a075c1be828b04323b7c6dc8061061508661458223021e1d5c155821886fb402401f41d7a022075c7f9437b83aa055a1b7c2ab021d046680181d5004e04647e4436981722be4560848b266d02160128a5301090d9e01091a886cb0aac1acc28b021d0d561448a8486a7068c1d04341851606120cac28b004a06160d192ea823300940ab40b5845601d2049cfe9012602d40139003030a3f2408c819500c2399c76d419580124dbc0acc28925d5046600481191fea0a2497284c31ff10466273815915d20a2408c9016830b009c8019213030a) (ReplayFast.packedGroup 6 0x942df836883ef19bc57382050fdd063e1a08fba82ff066c074851f095e154451740f981d2160c0af851f145d036695f8092813f1174562406ba0b600ae01e802b02fe01ac021818f0126036404f82a71f2d027e1448c5101f207a402d809e81b3001c7cb82a7051231440f48def01f2016c748823f01aa036499f834704561a3c5bf418f807a05fc03580430126018c0d1818e81f3068c07c418f85123e9415380f8807b03a401e417f80d6010c0bf81eb0da61d3c8a883188067042c019417f80860c5c51880630125027e7488ca71bdd01ae035809f008605fc0fb818e82ff027c02182a7038605fc04941f780c60cca0e3c0930387018c167418f81d2024a04fc06b006e010c0fb809f270903e63aa87610ef20c3413e40a58bea37fa035c03d00d501062db84e3008101ae021809300d616b40fb802b0e6e029403181a30ec21de427483ec814b16b40fb8043014a07a404f8c50814b00ac39b8043038501ae0218093005601ac0528063034603e43b68dde81f3329c1d540a5814a37640f48c51054e3df2052c5c3194e39e402d828902c20e1c67f81f721a101ae0358043012600ac07c806303461de43b08627063e170c0b084e9014a07dc8a340f98c4e071c07c818e838f1db41638795038d070e8ea8df681f3329c07c805b1d264e8c74b40f982c20a248ea827101f208bc74b40f98b8602940fb912280d7010c049802b067e018c03580f90b6e189c69e834d038605846f0434d80c6170c18f8161014903e6035804301260cfc03180f880d700ac035834d21850e2e1158a5a869b00ac035802b0086024c19f8ca706990e062fa9100869b3a2c3629108867f0d34021802b21e2008c0058a73013e0cfa1a6c02b00860d3403590bc869b00ac021834d00d716dc5a583e325621174313806b09ce076428e854f0a5d0d3687793a321e50cfe51f822b0fbe31540f48df4861b0b8c11382290456090c3c342c787421fd2015c0430056024c074808082ff0a2413f877322a24de2054c40524d90206021802b012600f60408bcc8057010c015803d061a002400380a900c6068c3bc817f062e0a2476082a7058e2b6c13e417f86aa0f041df806304b2481c0e08fa5054e05b412f810103ce04240298994815305fc054430d805600f413c835500be0fa4186433d9b262bd4785430da1f644dc179c03706b505fe1aa9116807b0bcc1868063005600dc01e81f702fd00f603181a30ef20ccc92082a704860a2401e827c866700dc144838706790bce186802b00c600dc31382f3152a3e42186c043005600dc18681f706650c3601b81f706190cf60fb8fb4838f13345eb92c8805700ac0e382799d8a4f7479541c78056189c13c8063038d09e6015862700863afc144815b009e09e47828c7b066747547924279808647541fd8f24838f071c0bf8c7b1e15071e313831f1e6105fe1f48f3a81533afc9ee8f1c805702a4015805f02fe070e0f481a327bd05fe02f83171bf502a60158627008605fc054805f04b2454437682650f42189c13c8df3038e31ec866418f9be24e8c6fa417f8056010c0bf818f13ba189c2db812104ca017c12c9151038644fc18f90e283872f7415a81e91bfd063e02f80f983461d5407c417f80be43c44ee85b70c4e09e4090c4e70686298c258859513ea2fe207ccdeb25a2442207bc6ef0ef613a2015c0f90c4e05fc01580a988aa1fec26684b1096e017c0d1875504b21c3412291810e320a2436980f705ee0a0409081c3015100ae02f862707d2063c015831721f50c8628a8342831f017c18b913682ff017c122918104ca1ed431385c3031e11543fd8169099a17d425884b50a2a1044211817f073a0c842da81f725fa01cc67d8a4a8643017c7da82f38512056a0c7c5c300be09148c08627031e00ac0fb8c7b05e64aac862831f00e50bce7bd831f1f1d063e02f824523020fa47da82f325561334958910e81f3010c02f818f01f10c667cd934b222d063e02f8627061a07dc63d8321054e0c6414482e3031d0c867ce8f9927463df2186c05f04f30fa4893427785120bda0c7c259031e09c2015c01f0686139c270802b0961086617181a0829b058479c40f9862e445a036c3c90b9e470a027c06300be4efa021c06d0a5608640c98591083e03a421d804304ee09e2021c2190b2201b401b8d3d0086170c295841f087603a400480070326189c0e0840d0b82137c256917b009e142c19f864f042e0c340a680f91eb50c367ae903b16a6370213bc52b0432107c21d859100da09dc0a6904084ef08640c9806d1dce3d7402f82ce843314ac03682190b221c5c074816504ee09e67e0814d1f7d09de29582190b22107c0b2871700da108c13b814d1ca6410c7ad805b051a056a13bce55207625e48284219843201b492c8590843309e4036827719e61e8410c827900da16441dc814d1eb641142018ee484f309e42c881658c4e14ac0b2427980da14ac313827704ae45cc2c880370dae108469e842304f20ddc25b84ad099a0ebc7738f5d05e70a9c15042e18ae60ebc237414d8c4e4d8c0ce40d7a48a095a036c0d7029a035c2c880371a7a14ac21084630e2e4a0436b862700da070417982e10b820c340a2832116110c361c08fe485c30b842c842f381ae14ac38b806d0b22070417089e926c64e1c3be42e1806e07040fb89cd2709))))) (q (q (q (ReplayFast.packedGroup 6 0x405f806124b63d041ac8ef480030004377877b25c2072a08bc443091e121c1da40d19e7e365c0a38ef2817f03444c180be81a3260c83740bfa28a076c70140a18f9a00fa01dc1a9017d009e05080250266009c159924e804f0284099802701a20b4c01d85f50b7e0ffc08b815f062209f42668f0f1d7a0c14786415f8bea08548b98b8d03c1045e169803b0bea3cbc760815f1e5900ee7948ec31e6a0aac08b803b1e66079c96b831c822f3ca47618f3505560ffc799866125ae09f4266811685a716fc16983118b6234f2169c32507fe09f42668fab007a0c8c0ea8291227d034605080d102650b1e14c82b98486015a06cc3570125034606892d704460ffc01e80d881a316fc1ff803d1a7a024c012804b099a034403080250b7e0b1c7b240d1804a16fc20282a105560342148c2ab054109f601285bf172a4a2c23689f5040b4c240bc4133814200942df8133032318940c841ad8b7e18940128191856616aa099c0a101a606440d683ff02663d047a18ecb24b6057a099cf3b0bee00942df8f31042a1b1c762813303c2081433083050d3a1334318804b096e0cf2102cf0d14a236520f0c0250b7e01149f4805d0016004c0078d74826717dc0fa8795171a17dc0fa8001004a0ffc15581a3257e043c02e828502660c740f3922f1e1504ce78690090266387a0d6cf3d004a16fc2fb81ad1de60cb479f41ad804a16fc2fb81ad1d720cb476341ad85562cc4087419181a6009c79540d380c2000c19280d28267005491b40ff802648da069c001228103468398277228d028677e80ff00c2034c01380d1215617d405040d180061e5c312802702f604cc85040a1a102189427385bb014214545c284ad0012495c26489ff0059028600187b509ce2bbc20a844f084630143e280a125220f540684133a166139c2dd84c3124a0dd46448dce81ff101485a8779216613e440540d39dfa40cc069819107fe025c0498063004e06b407f84050ef21d5427385bb0c4e42cc14589ad187e0c4414e81e70cb2286c84087851ba103fe2dd90b3051603fc09941ad80c6058485241919dfa40cc85a84050ef242cc27c89ac8267189427384b1096e04ca069c1f706463bf2039cdd127fe42ca013c02700e6033e012861914e600940d685b703fe078419a85af194a0ae416987d680e7009c2d785b71a7a3dd401385af019e260c03940cf80ba01845af4073a1623bec03981911fb101ce77d840500c217dc06790af055642b43bc880a804f170c0698073004d065e383825680e72774313819700e63ae47b18f5b00c205ea039c197004a0ffc4ee85b70b8600f41be806300e60d047c2407380c6170c2db802527d23b0c69e806100e5065e01283ff13ba16dc2e18205007a0df414881971a7a0acc0259045099a0aac13e4291804a3bb4148906d1a7a0aac0258357899a0a82102c2050b860ffc01e87db06f9081601283ff0b6e170c01e837d05220812039c34100e5081603185c3040a01541a09142840b0a2c0398d3c804f170c06983ff13ba189c2db803d004e018c1ab903120520814771435787fe170c06985b7007a009c03189dd0c4e16dc69e80370006058484086e721590d36263899c81730f3405c434580ba2892037ca4f00dd06c62dd81b0810b16fc042433f886a2a220b3c52d02cd0cce2c289ca861b0d8469942fd806e1772160c62514e1039621c80e48433017439741ad8b7227e20d0ca3514cd00ae0cf802a82b310ac17e41118582044200cc5b702b2008c1ff80191ef2421c81c81f703420df40d690bb09ce10cc85841a186da29cc0d690ba803305641ff801906fa40cc17385f7034242ca020c4dd008100661b68a730bee00647ac9037206a057e1558286803317dc00c81431eed00661b68a73057603a42fb830d06661374020851f0032329c5a5844f06ca4214739842b00ba130c3d640198032057c10c814e86670a2c07485b700464ac41de83bb251611941ef819b0a3e12bc14b81150aa227f40a780bb05c60e2c112430d86da29cc0d690b8845f0a3417b4185851206120acc0d3045e00942df906302b23caa13bc28b25d508be06990a2831b01840b040d387fe034c0c680b994a616dc05c84e3045d06360c680d2845f08bc0028c23158108be1ec85ad15322cda0c6ca5300fb2a940c6807d000a121c5ce80eb8b6e02e45538b0106ae19ba067c4e701d22e1428a852701d6033c60240eb87ba0f7c0bf40d381d60ffc069837d1dfa018c0fb822f14da421a117c2e709063dd2069c5b707fe03a40698625024107de2fb90b681a7034c75d8f011dc63bfc2fb81ad855606b2069c06103ee034c81c41f780c205848594127855609da075c3ff01d6294c11740eb87fe03ac1be81271dde049c83a82e709063d92093c063061a07dc31283331e863b2c0938f408667018c17382dd1e7107de01285b707fe07dc199806302f63cc2199cf0f1d7a3c447848317855609ca186c0250b6e05662028158858f0d047d941f789ce1bec94581f6840b099402286e683ef27d41a2846c83230b9c24140eba5f6009407480eb001632940c8898f09c6192c16381f70409064607480eb25f600942db85a703ee2e4c0c880e900160b1c271852708ad0b1e0cd80f9003108161ee8bcb09160a642f7824b16e608148ad819884fb3d6c1508ee484b73e9412d8dfa845f) (q (ReplayFast.packedGroup 6 0x16fc2c8859f089e116422f82c7010e4082006c06b14e6001c000912701b24264040808d001a02ba06cc06b000216fc06c87cd024f00140ab40d994e6449c15580070c4e00f406c898e810f14b45338077945e155433b819b09ba12ba039c5bb0c4a09d40b7406b824e01dc035807320ea40cc7b28eef010e03a40d98fc8810f3bbc153816f20e6052c0b88a3f05aa3f2472e852d14ce2b24043845f145d052e02f82e7019901ce093807700d601cc0a58efd16623b149ca82791b2616dc13592b0829703a40a5817f270e058c09f417f82c63f6a0a5d0b7034a4082039c0731d8a3bf4153800b003e304c62840738352052c03981c50a5a002c1a1801f02fe3ed46d0833905163eca0bfca67084614b4153842125020ec422f817f095e28bc284850b17360dcc113879705c61dec14141c5838a3d4c02f82e7048a46048c9816f1f69071615381b30016007c0e28db48367017c17382ac80e706cc7ed852d00160d0c00f90b51eea42cc4cc8afb22ae01ca0d9c2e71eea017c06682d1064242d20a5d08102963fa4296800b0686007c8718ddf03d20cec870414b82963e0a0d4d0b7034a4084296800b0686007c8a589ed1c1106967db805f048a46049559148831f460410d416f8b76139c3128343087a12c4291841d076a2fe40d9414b80be0b9c15680cd05a20c8484241278296049c762414b824e3d9409380250b7e01ac0a5816f012e04fa0b7c0e9004a16fc7ab805f031d049e2df806b024e05bc77a8ee5029609ac57483bf1de20a3467084c305b505be09385bf1e16052c5988bcf0f2e09ac57483bf19c23ce2093c07700d6049c0b7814b006e03a47e4805f05ce0334403862520e505be0358077024e05bc0a5804501d200942df9015012f017c17381a3012d05be0a580e91fd2058e144805f05ce02aa093c14b01d2049c7e7859f0532113c15c412781d200dc093804501d2406c01285bf00be0612093c5bf1fde017c144805512f643aa03bc06b000201dc07480931e42416c02f8245230244a408dc2e7081d023674a8059023501de000905b00ee01f60008f9a80ef0004790800100d601dc03e808d012648dc00f9127015f0aac84c80af1be5046e1679098815f1f340a8408d80be44a417380cd055a427203bc06b000201dc0468e571dd2418402c814b10623d7c0aa82e702da011a046c07700d6052c0748093009e023401b85bf12f5023601285bf000202340d18127225e0b9c04bc28910690236200815680ef16fc0358001029601dc200811b1ebd01de0a58037004a48dc04985bf00d6000403b8ee920c2017c17381a30ef216ac5e1862520bd01de01285bf000209445748b952516113c92a8f2100be015c0d182430eaa2de422181e7092e32e4046406b8c4e01ac04b80430a56034c0b7803701d2108494686d71a7a0d6c576845f05c20aec0bc8297096e4b0c05781630a1601dc7148f591e8e099c7bb407793fa01dc5a1815513e105be2c8809681a7189c403803702dd025e313809701a600dc40340978002052c82d800101024262035c19300d6025c069c00101d2024c0d2805f03461d8401b8627152a034a0d2cef900563ba204ccf5f00563dba04bc06b006e2612045cf7d008a3e62035c1930002052c0d4806b0b76139c1a180970a2a069404982d105ca017c0b682e302a6093c8f582290132090c32d808a80d700040c9814b035200f403541a99df20204774406b8326024c000814b034a189c03584cd1626145428e82d105c608fc114933d04a61aac60841a59ebe02047b740d3a1320c6482d406b854201ac155909c80770a3481a402d8c4a16ec529802d04ea00ea016c5bb09ce294c31280e9068612c429384c702fe00b41ea8c050d4e2f041a38672804f034c013417b85ce06ba069c3711879009e00f81fd1ab616fc6198beb03c500060698ec50002009a03ec6250b760482013c02701a601f41d14001804e0a9c06992d7000200fc01e8a3f047a08620bac013047a466a069c0d302ea16ec000862707fe47f417985b1024102e612f80b902b505d601383230bea05d489f404d875201320a3c5f50bee437a05cc28515210006013800100563bbc0138001005605ec7b284e70b7600ac2028761054e051c8208a5324ea02e20a3c02b0c4e051a0bdc027000200ac839802702eb10140b8414780c205ec8344039821600e2099c4290a2d02e66e28b3920c5000600085bb0b6e009c099814701723bbc3778757004e07ac0d2828b17ba3cfa0a3cf2f1dd63cb438e8174826716ec09981470646057e2fb9074828f018401f85f7229617548a441338b6e1c7419140c3880e07d205cc22300fb17dc79e4001800201f401383ff0f9a08548c783231d823b1c9548eb880fb000403e83ff004e294c3e6832302663b0c75e8045018501f61ff80270f9a000419183ff0f9a3b241bd8ec6803702e403e400187fe1f340a38001004e0a9c0af802703820ffc01f82230272018c377801b01d20b0400f8d8f1b122ce4775415f854e018460e82f6828f00041ff87cd004e00fc099c1c107fe018c00d813301d20b02099ca530c4a00240904001804e0a9c000802703820ffc3e68223257e006c074801f14de043c01f805d1685000601382a7004e00040688061022f451c1bf90728003000401340bf8b1a161426e87ea8133026408b400187fe) (ReplayFast.packedGroup 6 0x7c866801f007a400c51f802b20b608f474a805b017100960c085f5005600f480a90db004a41a203ec03b021d01ce14390ac80df00042ed8f750002176c00f9099055600042ed803d1fb6018c11790b280d729e468c844f077e2dba00dc001004602fc2db801a80770a2401d401b803603ac560405584720002026c0170ace471c1ea804c805b000401184610256045c38b83630a462c32012c0630171007e000846126e1006e011809e801b130c09a4001800201cc0128001001a006c0d08eda80370034012806b1db5003600d80250002003400f809d08763bf47628a610171007e0128f3b1d8a00b4037401b804a006c76d80250002034c02a801f1e763b14037cf3d055609cc7984055879a020c04e40258002003401281a1079a027421d8083010201547ed90211ea640542f982fe80ab000401283cd013a020c21d80810846025c006805f060608ac0d1824f0ef21bfc02a82e7050613e48b38eae80ab452c1ce90b6804b00940008073005a015403590151fb640844e685f3055d01ae000800d0a5a299c0748a0715924a049a2845f145e15542264055804a0004039802d0036408480f90151ea6407415585f3050d00960008073001a00b408e802500ae08f4115806b00aa01bc7da839d1ee901be02f82e702960ab473990af008a10bc3ad80751ba9015601282bb005a3edc02a914a80af0894113832f026227ca02ac39d055605b402f811d005a00040068d0100fa090c02b80cd00aa093c12c844f05c647ac9038421083a089c91680a30202148c9818b8f00de39d4161921b15422a7406582fb154501f611482e3019901ae0129081073a438a016c001032614ac2c886d708424a3401b8d3d089a0ebc2a68178804b000406982990b3e090c22780571f6e3eac2f9828e803f29cc31284e70b76003401286190df62ba4159873d251630f419983fc8037009400080e900d500060008f2100fa006c00f802d0002449c00d801f001a02142d880170f9a0a92042c2ab000242640068017000200943e681a7004e0b9c91b9002803f000400d800d0b62189c01e8d3d268a400c40385bb00be007c05c909c803f017c05c8e6921360c541558758803701f4000800d003616bc067801f054e05d4046401f8036003406780012131006e0008395010a048400d8a11010e189404581051efa3e5c16084b1003e12dc0618d9c810f0214057401b810a00048938001001a04843e68a7300360a9c1528037010d04860008085224e189c2dd82f3024104167d085f31f3103fe1438f9c81df0b540b840ed9d3617cc74940d98be6432a068cf9d01de3e5a043c22303ea1bbc88b8b391be60b5400f8a6f1d290216000801b010a003403e87cd03ea088c0c586ef05c62ac4121822105aa3a52042c01b000200f41ce900280ef1f64749401b8036000484c8001035a449a029c2872135009e143912c8037006c00090990c720034000802700ee13340298f9a80ef00942df8b3f1729014e012800d00020a4480180ff0f9a0aac0fa803f0e620164082810b1af9006e000801b00a63dba00dc00100363e6a029c639000241ec15d82ab007a000484a909b0cc2189c31c800d2006017c0b680531b96130c5be4053803e003c5768a9f05be4f04336820d00a5006e000827d099a0a4401e9002801b003403b8085079a027404b8117087610e404182bb0102006c10b846b1dfa3bbc04382a901a23b22043cd8f0272315457286011e61021603b80011e4101de0068077010a021c0d08f6500863f240d99074810f021c042c077001a02140d08097003603647da82a7059e03b402f900c81b3036408bc09d079a04ac00f801107b608b4025839108be051206ccb4d177502be0009126810b00340428077005600b400d408580ee00046a44077801a01dc0578085079a027404b8083206d02160068001205a417c042802c815f01dc00680af03420f3404e843b0106020481c8fbd02963d62057c077010f000482d4077801a021c03b83cd013a020c85a8097879a027421d8081087204ac23981b1180a0de40484087801a01dc0d083cd013a10ec04080831fb642dc0a58f7481072ba45ca845f058902060b2916280ef01dc000909901d2003400085bf004a46a48928e9500b20d0203bc09300be000484c91250b7e0652035c29300ed00360068ec5001a01ac00380011e42164479e8a731e760aac0408efd259a0aba040c06b001a001c0008f210b223cf477780050b7e3ce4966832c801b01ac5398007000a00348398f650002416c2c89075029603647e4400d80d6003403e8081010616dc1498fa506aa3d4a041c00714e600147da839d05363d4c22c845f010d020600680810b7e3dd2040c06b001a0014003807d01023dd404180778a5a299c2cf928108be01da041c005012e3d4a040c0070b223eda006c06b14e6001c006859101020a9c8ea914b0366407c564852d14ce117c5178083015e045a06cc52d14ce2b24940845f145e15540cd84dd095e0a4c33b4081801a01ac04080070b2229cc002914b216a16fc04b901f0a5a299c2cf914708be09dc51781a3010602be02c8eae810301ac00683950102052c0578293070902be0038005015e3f6c2968a670536117c51790b30106058402c8e6e815f001c00281270be6167c22c845f010e4052040c06b000e00342c88005216e))) (q (ReplayFast.packedGroup 6 0x4422011c5910045038602f83e6804703ac0118f1300be05848794023851203840b08f19080a008a075c03d0b22024a070c00100c2018c06dc03d1da5034634e8a0c817702ec1268225045608a4171800101a2413a05dc0bb00e503561e291f281a713542ab40d194b64422067d1270bea44fa066c38121e1032e61690cc814b02946f940c1878a074c98d40bb849a0a2412a82e307e6089203cc18700f10226044830f267d025e5b191328117108c64e40838b2212840b2407f817628da03ec001013101ce0398083206501ce03e8f6500e600f47e4809720b6018c12c920726de1de401b924f00fe41cc0468eee81073d94039803d1f92025c82d806326de4f1203fc07d1eca00dc039924f04aa4984839407d80fa3bbc039803d1f92025c82d845500c6020c2fa906880fb01cc01e8fc9012e416c031862700fa410418f906880fb01cc01e8fc9012e416c03186270e6e371412c824522a2460403e903309d241cc63d906316720a9c7b2407d81160952039d075012e01cc82d807d01d23f24a028f6500c60b9c2a589ef055a3bbc122844f20661c8c8e5807880fb01fc03e9041012e416c060805d1cba329c6e283c51a3241a203fceef012e01cc07e905a80fb01f477780cb2066025c82d845500c201cc03f838d20e5032e04b905b00fa3bbc22a8061072a01ec03989b91b8a3d9412c8aef22b214545cf90730c4a0a5c943810b183a280a045c2e3183a0a0203ec09700e6416c03e8fc900c61ada03ec09700e601f48198f65054e0a1c838407d8e6e371404b905b049a0d9c0108e5d00ba3d940858259049e1bb490387b100fa105c5598b2d0a2a418c0459072812f0e5404b86270b22010c05186d7104206748199041084616f49fc899080a3145402840c5872a0262061c2e705ae4e2204bc09720e241d49b581af01860b9c7e440c3813a41c47b284db050d025e83a8395012e3bbc04c8fc9191a1de460e812881834dac01f40bf80d61c6413040af891e49f2051c591013f1aec0b2409d81d214b4028409981d214b45648a67250211bc51c857302ce115a04bc02104aa0934409822522c20a4c2dc82f5068e0d246728331043a090406a8cdc811b0aac9d8408b849a08041758313029d01b602c806c810f0b9c09b4085878a07948ac839f17b231b2041c0030f6a05a457f907480ff18945778a1f103101f622780c5018205ac0638103072e00d2036c0c902760962035c05b048901560fa91d30f2a1e2a029c05d1c39012e0d180238ef249241384019849208a2000c001004600642dd819080830554180403b80c6075a016c15301e5009e02e8982803f1be400dc0372689006600c801f00363ed4013912700960a9c01e8ef7059e018c0ef401b803e00640168055003600ec7b48faf1f0e4e8c7dc402d803e006400080230082118492987171346148c56493470846124c016883b089a0e9c03f8703130e1852020c01f003201047b48faf1f523e7c0f593a70569010600c801f0077449c153803b0f9a0aba01dc03d038d009e00080230105007e00c8001004e42d200cc01f00360064020803b00aa16dc2d78d3d08020aa40fa810f0f2a0a1402280ff162a38cc7158b871c6d00ee0208019003e006c154805500761004087898b00aa000401d840103ea1ecc154810f0046014c0358b4b089e2d0c15e8faa80d701b47ad8f631c4e0174035406d82a22622029c2a900aa0004011803b080207d4087818b00a603a45378b6d02a21eea029c5b7061601f4173806327fa3ec201dc2a90075010600c80010bb63dd200cc01f00820062025c7cd0745010602a82ab00761f340c0403b8b6e000401186270b5603dc01b804b102e133402086470b1e14743588b5103b10066000801f00aa00642ed85af00760aac0878285008a4264155803f00ba0a1c738404580261ff200cc01f00aa006401dc0010bb600969fa90aa80330aac00f810f0036007c012803b00aa170c00c403b8b6e0004011824d05e21a9200cc019008900960008d250075007e00f802500da014c0c0800100461004041d27708c2494c38b89a30a4616941499347268a00b4249844c80fb3e241738f4880e7057c82d406d804a0aa400f80530746000401187cd147e49dc23092530e2e268c1498523005a4d1c03e80db157d014e01282a9003e014c9c2936a80a70604012c001004e00947ba404d83ee4262022c289205900961558001003e00941b5804d00da176c0378073008a08cc0d382e3044e014c03ec0010046118456492531376274c9a3406d8002007c013806d00df42ac2f990b680db0aac03e404d804a0aac000801f187601b42ed8c3b0556069c17181f5245a01346e8800f01c201ca036c001004e01f2026c79524c601747358b8d1cd9009e2df9228804b0aac000801f00da01bc0268025002e0db40169003034e0b9c013406f80021f342ed8461159242ac016937c80db0ffc00f80010f9a013401285b107fe1f342ed9345162a39ba026c2ab0002176c03e40258bb6420200fc01f00de009402680d100de0094036404d8002176c00f806d1f2e02647be85b11a7a3e74078804c80db3eac2fa8180804b00ac154803d003e03dc51f80250106400c3f887970446021c04291171be607bc036408780020214022823320b5021682c823d076e3a4a041c22303860752012c2a9004a) (q (ReplayFast.packedGroup 6 0x194031824f02da47ac053800308aa4314373910280cb405c7f59009063d0186024800100c243148888ff90266440a030d1f707461adc0318f5480770a34013812300ca0004024814f268a48b401b85af02860b8c2fa80ab0502436c89880610ef617fc0118114804f00ec7568027227900ee04d80b9007617d407a815700020d1486140f581ea0d1486d40f5851a39fc72484c300c62d14679824505ee0cdc1e2880d0e3203d431a403b851a043c153803b162a040a01dc0fb00761ada05cc09b0002044c05c83810c4e005c2d8828d0002086c152871923020a041718f4b0206468425b83910726123c224927d18a5040e0008e2c8173026c08185f51d4a017405c8faa8227026c00b85b10002056408c82a50225056661d8103802e16c415286b700c60174712409b807a040c0ac91f7047a004c77b814304f62bdc04d4159820600f40a7c28d1876050e10d91811501040e01e80010286053c74681032221053e0b78001028600f408c822303ea1e540a78e89170e39da0a1c16f028600f407491f70d6e018402e8e1f1d023a9c11981d11b05050e0b7803d028603ec14386b7054e017471541438bee050c2fa84c302b23aaa0b7c16f01e316c402291bd01e20a520b7c03d187600fc02e80170b620a9471a41238b4e4d12088c00107220e4c0bb848f24fa11249f081788117022c36b40818b62020207dc28d0986085414380fb18da048c38f83c301eb044407a416d9e660c7c78641699d5201ac80c41659d1e05347444163a0260534805415fa04240540a6c69d0be6178410a406b829a01aa0abc0011d15054e1c9839107d62c22040c62702ca02044fd4101854e202c0858773240e45448998101039607242b1832703da1d2c0be4151800e16420a7c05d0005053638c91a082970d441838acc82273e547168f8b1e96044c7c74147a69e44320a2c0a9278a097408bc1171bfd02a60548faa80a701840294143828e036209dd37d21b504e6115832a81b30364869404f809e08648014107820e089204dc2230ffe026a09bc42900a900664f08018823304642fa85f7220d04d611b820b169104c6064838f0fa5046687785f321ed045678a8ca71d11044e2168516821b08ac0a44107845208dc177819881ff356c00840bb8176004207ec19f002102c62a680b081f317cc09a40b5884602d2078c2eb1a9903ae2f98b8280db115403640e1851a04a206ac00101a301cc82740c5a59e016400a40a98be63eda04cc4d50f562f0a011c7970f422ad2008c023002201ca00ac1211d49004600a8011259e0d4a008c3530022005404940118046004400a8f0b025616e49b18f2a81274b5c79040158046005404c93b300be01840498a77024d02660118011002a0e5404c80a907ce017c02c80c51c8e0a24702938b0232402a062c05900be03142dc812b0232393c9cd8e4a818b4f6c80640a981fa0f9a040c4c90a5602041e8834c8023005405480c507fe008c008809300c64b5c35b40c580220d4c79080a3259d004600a80a90046005400e80110262002c07883e7011f017c823402d878e445a00ac015011e00b479c8f21028617dc79e80e9023a03aa00ac015031a008c00a802d01d204740758405229217dc56f4015811e03146f9816100b2023c74a8015219a4e8c88f4015805a00f4894828b002a447c3e682970d3a05cc7cd80f90216445c2358b9d022a2832062d125011f00b4062802280970f145648a67089e108c60d403180121642016c0230062034401680930512364c7628f0b1e42060c95f931b0f2e023c06a402d81a23b6c06880ff001200142c882891b263b1479e810b05ce012c0168a6081a3008c098803101c203fc0048591203a3fa480a939b204100c6011810701a200c404940d1820e3b6c0838023072a028c0868471188a0a2414b81130096016c70f8d751c16386c0688e22820f008c08381318712024a083c023072a0384051810d08e2311414b81130512012c02c8e4f1c96391c6bb80d11c4900c60a680631b1a3afc791934d00623c7479285b90c4a2702068c10b01a1035678580d51c3903fe07f83e7020e3b6c07f811b0ef64b3411141078512017c0e685f3202903fe07f81071e7a017c8104107a766008a07fc0ff00460a2408385bd0b7204c404983e700c636347928f1d078e4fdc0f884b90e9e50dc31f8c4c820f0a240958093030a018c0278d8d0c4e34f441091a91e0a0f14083412b8c4e0f8207fc02301fe04ac0498131872a028c2958421250211bc1708204825703fc0118627104203aa07fc3890047008c07f41038bee2c52011c00100463c5a054c0e91371008e0118001015243c2016c2890f5e0a04115877902621c94016402380460004095910d0206043404c8ff91fea4e6c7f041198b72081c9828c3128020fbc123803705fa187c2d583f10bd21894573410385ce017c08c810282633164112410d802a10ec3d380f12352107c5338469021a123455d412b80023a2c02c83e681af016406b412780b23a52090c5f31d61045e2f98e08820b0c2440440d78192035a081c2dd2205008e01180fe81e300dc1d240238046000408180f1000200dc2958d3d0dae1084940842305c205e425b92e30f2e0ddc861410381460004078cf17007a024c02f80f08047008c07fc001209d008e000802281fb017c7f440f182c2) (ReplayFast.packedGroup 6 0x47c06583370002033202ec061014217d400c823d1d4a017412a822925ae090c000806d0199017603080a10bea08f4752805d00320d7c10f881322620a6496b80cd184e2aca050c02b0049018601580bb004900ae3e6800d0056028482d4019815a006405d934506c2018200cc019015601ba058c1fd06c20c3400781bd01fe0b3412681dc815b02ac00c80a300de01840fe801d06c246c4007830d246e03fc12a8ce505e902ae006800101a2006402680a9a70e02a2038c4132029018600c8116808f055402d8257008e1c1c0b58071018e02f200cc0610176007c00c409197420292030c019003e0242018c0611cdd007e018801f00c9024604880188147000402680d08033028c00c80aa814b02bc1e940198146006405680a4815f0bb431040ad86c20c349a280fe8033028c0568ba11abe093412a82250032029410186ad238902b605180ab801a0092051c0a301a9029e81980a380560132050cc3b013b003401580d481373f747ec82631fbd018618182310456108c03040918086013481940658b22028c01b806480ff14ac3138001096a27ec27f84eb0b060f42026c04d00fe328407e407f800201fc84c804d0136028c84783e5211e420485593a30121026e0378352812314ac36b84210846113c8528c21210501fe04881f706a5013603f819f0176426403f819f01760d4c0268091807a42cc7ed806302c101fe1a98001033e02ec037908f0a563dd42108289089e38143d08b9f2169016603f8ecf00b238f203fc05b0ebd01a62178060803308ec00c40658dae14ac3138d3d250202cc34c80b102f21a4c3268c0e807730d40078225044e1c2c4da81be801b00ec0069345006e08f4112922d0b5e1b5400981c100fe01a4032407f994e094c5e4820880d30d3c992814a80cb00dc503859113e500ee000803b00ca003409785af026a024403f80dd00d2407402d838d228d01fe7538eb51d6617cc0c040698b5e03a4296829314ce2b2403e8049250228dc11980b722c2041c005820f002e17a42f5866907e90126024807c80cb00ec006806506d6029c0068065221201fc04e913d0136016c034409d80fa02b45c183a31f4d026e217938f226901fe7508ea702422e0a034d00f01d64092032c00d03823ab403281510a56020436b92810162026c8624065801a01a486e8065027607d487382d7013a3faa034c34b04620c0c01384230456018480e40498a5a299c03f8ac88077012401d84c3001a04bc0488069051a05940509105220e0aa49a78286814303e48864069801a04bc04884c3051a03ec034806b014202ac0af80ad81d208cc0a240ab89860a3403580ab0846299c0b480ef1db102ae14684c306ee45ac16d80591e6d028621780f906ee1e5c07b914a80d3024400a403b8092003409780910076436c03290eb0be60e8c7c34065a6fa060201dc091025e005c1a58231060603945ce8423086a009c115883b0842038c01d8061202a098c0348064812304bc0a886270a56020436b928105910126024800d0142130c0488e8721f20a3407c8dfd21fe0b2c7f9409186d60704055852b012102ae261828d015601ac0b1809d14ce108c1bb879705b603dc89d40ab9d3a053475140a1801a028485f90f9002e08c41818081084608ac13190fe814300340e080a1001a02ac09d83a31efd02ae1a582310606108c013822b015601848058263202502ae74e82631d45029e313852b0dae4a0405980b102f20ca4349864d0a5d02860a8852b0102024636b92810162026a024c049098600340488e8b051a04f4885809d1fee37f4880409189864d8c58283c32576113c564828d05b62d14758805b2041018602d81972371012600680492186005c11883030102108c115910d04c64402024c049096e003403081c10122026e313852b025605e405986930c9a1702048c13b07463e0a030c01704620c0c04084230456018403282a71f6e098c7d54065851a0a1c06282f680c3005c2d88391077e0c0c115823108460204030806503021e740544065a296098c89f4061802e16c419f834b013a189404884ad00120eb4291815316190126006828d027a012473f90e300d602747f44049802e08c41818081084608ac01d806b02be01f45648167016e48da01dceb104c63a92013c0e90a5a28ec257400d801a009c01d8ef7054e3e7201dc00d047a004c0e08049001600ec01e823f044a4cfc05682688093006c006403b851a050c77b82a7080100360139125004e003401e900300760124146805b02b601ac2618f7c809300047428e7900ee03ea01dc027001a00f48018627051a00042d880170076016c01f80cd00b633cc03587a1096e0e441c980af057d00ee00b85b11d261f641528e2e801b009c006900300760a3402480d9017e03b2024c28d050e088c15387270ef638bc130812921a500ee013800d200600ec076805b014100ee00b85b1051a000411182a50ef638bc094805b19e643da006c0270076000400690cb21de1f3407d400d8f9a009c01d8287054e38bc0068f7c8077047400b80a100763a4c02c8f1f07f237c40808f988077005c050811d007603b42f980591e4e0fe46fc81011f4100ee146801701d2002c10d83a30e723e8400b85b102720522013c03b004e048c11e8013013600040248061047e4d1400f8225267e00dc0568243018e)))) (q (q (ReplayFast.packedGroup 6 0x1354542802d077e04240858d551b6100ee00480070176186401480e903fa00ec6d8901102161354016828d201d00ee05d81fd03ce00a40748033007301448ba40339b72034c6db40318036007e02180ba80370134000801b01a201fc00f806d27a9007e03f93d5006e007c9a280711af1007e9ea801f006e00ec11e806b007608f4018401fa7aa00dc00f8033008e00ec115823d00d239aa019c0472141007e9ea9295050a084401b801f1ad6019473680c32161007e94a82850dee08ac108801f025e01cc0348e72803f00dc6b5401b809a000400f803300360342019d0b3051a01fc074802900663ef40208e50806742cc146802900660104737403381d2008c050909900ca08c418184230456026a00fc04d00fe03a400f803301aa00e471e8fd9078a00a40858037000e28cc217878f0f2e4c6c376872722e200d40f380670e4206f201cc3c51cde00a401b800700b601045d58038806701fc06a83c5005200dc6b581e700ad007e014804d01d200dc00390291fa20214732823d037e0a1404381bb018e079c01987010dda460412c812900c6421c00f9098810f03a40038088810b00a4020828d2165020601b801480ff01fc000908e80ff00040688043000200f403f828d221101fe0748001005201d402e808b0e4e1dec15582811bda3fec08581a3024a03ca039c0990051010e0048007006e2e8402181bf232e2e842de82b0808716f4021406da132018c011406b80e2399202fc037000e06fc0de826d03f6029201ec03700da02c2014c03d1f3603a40148f52807b3ecc01e8fb700fe04fa01ec09f0079010e11d82b0807b3e0c021800105d20024003803d025a003402f86190efa0f0c04b84c31f65017e0748f468087010c0008f908087010c02f8f6d006e017416b80151c55017e0218395006e01748d9806b00be38a2036c1fd1ad501ae00480070176186402e91b3006e011c9a28e3080bf01349a2806c8087003402180750ef6017c9718f6a80bf003408d807280af45c4028c6ed00d500460079345011e0062007c5b1001e357c028801100ea09947f4401180223b42028c00f06c2357c2d780370b4e0144056805700223b5a02bc08500be36c2028c00f0002357c7fb805f1e2d003e02b80a9001a16bc01b85a70156024c84590a11fae0204042873f1b9a003c8b28f711dfa0c5c0438051214d024e05580570152003485980ad211a1a741468092815b00dc2d383c300ba01548e9839b046902ae00f80570152003485985af212642a402e8795160902a62d8800d1fa242cc00f908700ff0b9c03f4057801a16c484080a9006e1d6c2d292770bfe015a054c00d0b4a49dc02c4057847a015a053c0a70371017e02f80188007000c84c404180b60102053c28500ef01dc1404027804e299a050c0631559000e0018b14813b000c0c4409980060dba02ac00300a902160018084812f000c636409380060c6a045c003021d020e001821a8103000c109407f800606ba03dc003034d01de001818e80eb000c111407180b60062037c04d00db01cc815406b8006079202cc05900310186001821480bb000c0fa404b80223b6a023c003170500460088f38807f035401ec00306a50046001801102f63cf2017c4d50556025a016c2ab0f5100ae00183a28047000c35b4011802200040118f1301b600a600187a4802300ac00880230c4e3c847988029000600dc2d885af1e1604dc795402980324d1402940238a562c7c69e8023096e05e494082e10841008e0018001005200ac011808b1e0500a60158029000214ac0118627005a34f4940842108de0b842c29297095900b601b807e8053008c31385bd104200a2015c09d1df900a631380010a5627ec8b189cf260e0e0c9964019800600fa00ad3450175000e00c80bb002a007c0014025802608f491688090bb24cfa00cc015004a000c00f80a6802b009403780bb005601c40018019005200b409d85b1002e08c418193450846274c115801500ea00f4967402d805a00ba01eccdd04aa0504579402d805601c4001804b003100ae0018019005600b405d813b005e030402f805b259e00546af9344805f00040a3402d804a01ba015c11d004a000c00c802900de02ec2d8823106064d14211822b0476274c00a8075259e09545f88cdc804b000c012800d008602a2012c00d0006010c9b540238046020c008402382a22694040400380ba018401587cd004a000c0498d5f0042093412a93450cae08941718077200608ac023400380da00b4000809500f60334030802b004a2e8402e87cd003200a431392cb0c3a008c00183f70b4a4d1403b80df088e03244db89b3136217ec613402380ba1f3401e90030056009403085b1002e00bc917924f00ee0a1408884b700d5000e00080cd0056009402e80610f9a189c01e8d3d2596208480185b100be032c0018023222d01b60168001019a01740308019077e0f14065802f14d2047c05a8076805b00040668061005600945d0805d0f9a00640f381fb03fe02bc9168077005a035a02ec06101422e842fa801900ba16942dc85bf0b7a4d1430e9131019a033c75283c700da024c12a82e301323eaa036c019078e00a404a8455019204c403d80df137a26cc0f385c707ee26fc91782d9282501763e68061014217d402e8767044a089c6b781d5065e0d7403181f92262) (q (ReplayFast.packedGroup 4 0x42dc859805d004e299c21182630456001c1124027a3a600048468dcf1fb20974564907f089e2e040134031802242cc04191810022005407090b6805f3f4c12e8da8800f001c024402d800e2bca015c00700a9007e00382328017001c0054015800e1642008c02b002a004401688130526007a016c07d0095004605d809500fa004200fc007017602c45d0801e805702ec014ca07001d008e0109367035608ec6728198803f00845799367049a06ac6728c47279e116c073401b800e0272004c3d30175001e003802b0051001e026807f003600bc00f80230012001c05d8619008644da011c0470012001c05d8619005200dc15584d500460a1413f802d0ef2042c16b93451afd008e004802909aa0aac00380bb0c3200dc022825b00c6016c1e581b51d21007e05d8023007a007c05d802900620aac03a807300f61ccc14282e305ce023402f82551b3100c6040805d05ae3612011c0bb00620a140114031805200dc00381bd03ce00e2011c0290216008c03a87270ef64ab4079402f809a01fc00d80bb005203a401b8007006200ec0de82850082011c019810b078e00bc3328cc500ea017404587050e4e1dec8e9829f054645c401a93fb01e60a0441c8ae303e611e429f82f909a6133c15b4047807a02ea020c009000e02ec30c80292022) (ReplayFast.packedGroup 3 0x169450a822703f60b8c05340118002003c00a834f0b120a740088226802b000450a800f8002003c126802d0356077414e822900230b8c03d400f847a000e0038053024e3c82000c001211e0004037800f2102001c84c80031cde03c403a92bf1fb5000e0038002801f001c84c800f024601741cc8e6e801f001c84c801b000e4264737823d215610a40e8802b1ba21bdc8514007802200040378007003e01f4008800700524d1400f8058800f001c00780292689003e02680112065001e0088015216e000401890b300ba020c0308739231e009c0038e3d005e4f2c7e8828d1f7a003c18180170219001e0088031002a))) (q (ReplayFast.packedGroup 2 0x46f417a8255009d003e0018001000e02441a381fb000a35ac058804f00424d9c12693cf04de161c2468078800b00041a780031742001c6af8361004a013a001c0011742003c9b38011000a0074001880902ba00540fc81b7050a089c00bc2e300ed005612587d480070004007936700050046000800f0022) (q (ReplayFast.packedGroup 1 0x13c11e8013020a310a005c0010022004c6b58045050a002c0e7801704410046000801100062e84003804f004600b2008c00f000600040038347069e) (ReplayFast.packedGroup 0 0x4006803e800300640518001000e2e84001800f0016357c1b080050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39677 : (runProg 6 (evenMask 217) (s39677,get4 s39677 0) p39677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h50 h51 h55 h57 h69 h74 h75 h85 h89 h105 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s39677 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R Z7463 u118 118),(R u1 Z14 1)⟩,⟨Z1022,Z4982,Z1022,Z1022⟩,⟨Z1873,Z5930,Z1873,Z1873⟩,⟨Z2743,(R (R Z6875 u118 118) u122 122),Z2743,Z2743⟩⟩,⟨⟨Z290,Z4127,(R (R Z7593 u55 55) u119 119),Z290⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5198,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2047 48),Z6162,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3121,(R Z6998 u122 122),Z3121,Z3121⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4427,(R (R (R Z7787 u55 55) u118 118) u119 119),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5413,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z6445,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3355,Z7106,Z3355,Z3355⟩⟩,⟨⟨Z765,Z4752,Z765,Z765⟩,⟨Z1753,Z5692,Z1753,Z1753⟩,⟨(R u48 Z2471 48),(R Z6726 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3614,(R (R Z7357 u75 75) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R (R Z7485 u55 55) u119 119),(R u65 Z126 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5012,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6008,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R Z2892 u118 118),Z6899,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z320,Z4191,(R Z7618 u118 118),Z320⟩,⟨(R u25 Z1364 25),Z5256,(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨(R u105 Z2116 105),(R (R Z6284 u75 75) u122 122),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3166,(R Z7024 u122 122),Z3166,Z3166⟩⟩,⟨⟨Z621,Z4527,(R (R Z7809 u118 118) u122 122),Z621⟩,⟨(R u32 Z1577 32),Z5492,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2329,Z6570,Z2329,Z2329⟩,⟨Z3413,(R (R Z7148 u55 55) u119 119),Z3413,Z3413⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4828,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5745,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u49 Z2500 49),(R (R (R Z6775 u55 55) u75 75) u119 119),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3651,(R Z7376 u75 75),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z177,Z3979,(R (R Z7527 u55 55) u119 119),Z177⟩,⟨(R Z1147 u118 118),Z5057,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1968,Z6050,Z1968,Z1968⟩,⟨Z3018,Z6937,Z3018,Z3018⟩⟩,⟨⟨(R Z349 u69 69),Z4263,(R Z7736 u118 118),(R Z349 u69 69)⟩,⟨(R u32 Z1420 32),Z5312,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u10 Z2155 10),(R Z6338 u122 122),(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨Z3260,(R Z7062 u75 75),Z3260,Z3260⟩⟩,⟨⟨Z656,Z4615,(R (R (R Z7845 u55 55) u118 118) u119 119),Z656⟩,⟨(R u32 Z1629 32),Z5586,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),(R (R Z6614 u55 55) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3446,(R Z7171 u122 122),Z3446,Z3446⟩⟩,⟨⟨Z936,Z4882,Z936,Z936⟩,⟨Z1820,Z5807,Z1820,Z1820⟩,⟨(R Z2626 u119 119),Z6797,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3684,Z7402,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4063,Z7545,(R u1 Z207 1)⟩,⟨(R u32 Z1219 32),Z5128,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,(R Z6108 u75 75),Z2016,Z2016⟩,⟨Z3054,Z6957,Z3054,Z3054⟩⟩,⟨⟨Z401,Z4343,(R (R (R Z7763 u55 55) u119 119) u122 122),Z401⟩,⟨Z1463,Z5359,Z1463,Z1463⟩,⟨Z2223,(R Z6392 u122 122),Z2223,Z2223⟩,⟨Z3321,Z7081,Z3321,Z3321⟩⟩,⟨⟨(R Z718 u74 74),Z4695,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1657 96),Z5636,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),(R Z6682 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3505,(R Z7314 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R Z985 u81 81),Z4929,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1853,Z5834,Z1853,Z1853⟩,⟨Z2672,(R Z6845 u122 122),Z2672,Z2672⟩,⟨Z3767,Z7444,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,Z7467,(R u65 Z25 65)⟩,⟨Z1027,Z4987,Z1027,Z1027⟩,⟨Z1881,Z5958,Z1881,Z1881⟩,⟨Z2750,(R (R Z6880 u55 55) u119 119),Z2750,Z2750⟩⟩,⟨⟨(R Z294 u69 69),Z4143,Z7597,(R Z294 u69 69)⟩,⟨(R u25 (R u10 Z1315 10) 25),Z5223,(R u25 (R u10 Z1315 10) 25),(R u25 (R u10 Z1315 10) 25)⟩,⟨(R u112 Z2061 112),(R Z6240 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3131 u57 57),(R Z7004 u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z565,Z4455,(R (R (R Z7791 u55 55) u119 119) u122 122),Z565⟩,⟨(R u96 Z1548 96),Z5417,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z6538,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3375,(R Z7132 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z774,Z4771,Z774,Z774⟩,⟨Z1757,Z5700,Z1757,Z1757⟩,⟨(R u112 Z2475 112),Z6734,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3619,(R Z7361 u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z7491,Z141⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5021,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1930,(R (R Z6016 u55 55) u119 119),Z1930,Z1930⟩,⟨Z2958,(R Z6919 u75 75),Z2958,Z2958⟩⟩,⟨⟨(R Z326 u3 3),Z4211,Z7622,(R Z326 u3 3)⟩,⟨(R u25 Z1375 25),Z5266,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u105 Z2125 105),Z6294,(R u105 Z2125 105),(R u105 Z2125 105)⟩,⟨(R (R Z3206 u118 118) u122 122),(R Z7029 u118 118),(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨Z628,Z4543,(R (R Z7814 u55 55) u119 119),Z628⟩,⟨(R u32 Z1581 32),Z5506,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,Z6580,Z2335,Z2335⟩,⟨Z3422,(R Z7158 u118 118),Z3422,Z3422⟩⟩,⟨⟨Z920,Z4846,Z920,Z920⟩,⟨Z1799,Z5759,Z1799,Z1799⟩,⟨(R u113 Z2512 113),Z6780,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3658,(R Z7386 u75 75),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z186,Z3999,Z7531,Z186⟩,⟨(R u85 Z1177 85),Z5067,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1974 u118 118),Z6070,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3031,(R (R Z6942 u55 55) u119 119),Z3031,Z3031⟩⟩,⟨⟨Z354,Z4287,Z7742,Z354⟩,⟨(R u32 Z1431 32),Z5337,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2167 105),Z6350,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7066 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z665 u69 69),Z4643,(R (R (R Z7850 u55 55) u119 119) u122 122),(R Z665 u69 69)⟩,⟨(R u96 Z1645 96),Z5601,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6626,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3460,(R Z7297 u75 75),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4905,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z5813,Z1834,Z1834⟩,⟨Z2647,Z6808,Z2647,Z2647⟩,⟨Z3719,(R (R Z7407 u55 55) u119 119),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z256,Z4079,(R (R (R Z7557 u55 55) u118 118) u119 119),Z256⟩,⟨(R u96 Z1235 96),Z5143,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2025,Z6118,Z2025,Z2025⟩,⟨Z3098,Z6963,Z3098,Z3098⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4363,(R Z7767 u122 122),(R u105 (R u65 Z450 65) 105)⟩,⟨(R Z1490 u21 21),Z5368,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2232,Z6410,Z2232,Z2232⟩,⟨Z3325,Z7087,Z3325,Z3325⟩⟩,⟨⟨(R Z723 u74 74),Z4715,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5661,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2411 48),(R (R Z6694 u55 55) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3515,(R Z7318 u75 75),Z3515,Z3515⟩⟩,⟨⟨Z992,Z4939,Z992,Z992⟩,⟨Z1858,Z5849,Z1858,Z1858⟩,⟨Z2676,Z6850,Z2676,Z2676⟩,⟨Z3774,(R (R Z7449 u55 55) u119 119),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3852,Z7477,(R u65 Z65 65)⟩,⟨Z1031,Z4993,Z1031,Z1031⟩,⟨Z1893,Z5974,Z1893,Z1893⟩,⟨(R Z2759 u50 50),Z6888,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z298 u69 69),Z4159,(R Z7602 u122 122),(R Z298 u69 69)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5239,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2070 112),(R Z6258 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3147,Z7010,Z3147,Z3147⟩⟩,⟨⟨Z590,Z4475,(R Z7795 u122 122),Z590⟩,⟨(R u96 Z1558 96),Z5451,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),(R Z6552 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3388,Z7136,Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4780,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1762 u97 97),Z5706,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2479 112),(R Z6743 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3635,(R (R (R Z7366 u55 55) u75 75) u119 119),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z161,Z3873,(R Z7496 u118 118),Z161⟩,⟨(R Z1116 u21 21),Z5030,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1946,Z6026,Z1946,Z1946⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6926 u75 75),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z335,Z4227,(R Z7626 u118 118),Z335⟩,⟨Z1395,Z5274,Z1395,Z1395⟩,⟨(R u105 (R Z2133 u97 97) 105),Z6318,(R u105 (R Z2133 u97 97) 105),(R u105 (R Z2133 u97 97) 105)⟩,⟨Z3211,(R (R Z7033 u55 55) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R Z639 u9 9),Z4567,(R (R (R Z7833 u55 55) u118 118) u119 119),(R Z639 u9 9)⟩,⟨(R u96 Z1601 96),Z5543,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2341,(R Z6590 u122 122),Z2341,Z2341⟩,⟨Z3428,(R (R (R Z7163 u55 55) u118 118) u119 119),Z3428,Z3428⟩⟩,⟨⟨Z924,Z4859,Z924,Z924⟩,⟨Z1809,Z5775,Z1809,Z1809⟩,⟨(R u113 Z2558 113),Z6787,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3665,(R (R Z7391 u75 75) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z190,Z4027,(R Z7536 u122 122),Z190⟩,⟨Z1191,Z5078,Z1191,Z1191⟩,⟨Z1978,(R Z6084 u118 118),Z1978,Z1978⟩,⟨Z3044,Z6946,Z3044,Z3044⟩⟩,⟨⟨Z378,Z4307,Z7746,Z378⟩,⟨(R u96 Z1445 96),Z5344,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2206,Z6370,Z2206,Z2206⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7072,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z670 u69 69),Z4663,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1649 96),Z5621,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),(R (R Z6660 u55 55) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3491,(R (R Z7302 u75 75) u118 118),Z3491,Z3491⟩⟩,⟨⟨Z969,Z4911,Z969,Z969⟩,⟨Z1843,Z5820,Z1843,Z1843⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6814 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3758,Z7413,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4095,(R (R (R Z7561 u55 55) u119 119) u122 122),(R Z268 u2 2)⟩,⟨(R u96 Z1242 96),Z5181,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2029 u119 119),Z6138,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3103,(R Z6968 u122 122),Z3103,Z3103⟩⟩,⟨⟨(R u10 Z478 10),Z4383,(R (R Z7772 u55 55) u119 119),(R u10 Z478 10)⟩,⟨(R u85 Z1507 85),Z5387,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2247 48),(R Z6430 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3331,(R Z7092 u122 122),Z3331,Z3331⟩⟩,⟨⟨Z737,Z4731,Z737,Z737⟩,⟨(R Z1734 u2 2),Z5671,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2431 112),(R Z6704 u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3553,(R Z7326 u75 75),Z3553,Z3553⟩⟩,⟨⟨Z1005,Z4946,Z1005,Z1005⟩,⟨Z1864,Z5861,Z1864,Z1864⟩,⟨Z2680,(R Z6858 u118 118),Z2680,Z2680⟩,⟨Z3800,Z7453,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3858,(R Z7481 u118 118),(R Z87 u74 74)⟩,⟨Z1039,Z4999,Z1039,Z1039⟩,⟨Z1899,Z5994,Z1899,Z1899⟩,⟨Z2866,Z6895,Z2866,Z2866⟩⟩,⟨⟨Z303,Z4175,(R (R Z7608 u55 55) u119 119),Z303⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5250,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R u105 Z2110 105),(R (R Z6276 u75 75) u118 118),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R Z3156 u117 117),Z7014,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z616 u75 75),Z4491,(R Z7805 u122 122),(R Z616 u75 75)⟩,⟨Z1572,Z5476,Z1572,Z1572⟩,⟨(R Z2316 u41 41),(R Z6560 u122 122),(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3395,(R Z7142 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4790,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1786 u51 51),Z5727,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2483 112),Z6747,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3642,(R (R Z7372 u75 75) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3881,Z7500,(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1124 85),Z5046,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1955,(R Z6038 u75 75),Z1955,Z1955⟩,⟨Z2999,(R Z6930 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z345,Z4243,(R Z7630 u122 122),Z345⟩,⟨(R (R Z1409 u75 75) u89 89),Z5291,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2150,Z6328,Z2150,Z2150⟩,⟨(R Z3235 u55 55),(R Z7054 u75 75),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z645,Z4587,(R (R Z7839 u55 55) u119 119),Z645⟩,⟨(R u96 Z1605 96),Z5563,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),Z6598,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3436,(R (R (R Z7167 u55 55) u119 119) u122 122),Z3436,Z3436⟩⟩,⟨⟨(R Z931 u81 81),Z4865,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1814 u97 97),Z5786,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2605 113),Z6791,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3674,(R (R Z7395 u75 75) u122 122),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4047,(R Z7541 u118 118),(R u1 Z195 1)⟩,⟨(R u32 Z1212 32),Z5115,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2004,(R Z6092 u122 122),Z2004,Z2004⟩,⟨Z3049,Z6953,Z3049,Z3049⟩⟩,⟨⟨Z385,Z4327,Z7757,Z385⟩,⟨(R u96 Z1452 96),Z5349,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2211 u41 41),(R Z6384 u118 118),(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3317,(R Z7077 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u10 Z690 10),Z4679,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u96 Z1653 96),Z5625,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z6674 u55 55) u118 118) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3498,(R Z7307 u75 75),Z3498,Z3498⟩⟩,⟨⟨Z980,Z4924,Z980,Z980⟩,⟨Z1847,Z5825,Z1847,Z1847⟩,⟨Z2668,Z6840,Z2668,Z2668⟩,⟨Z3762,(R Z7418 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z285,Z4111,Z7588,Z285⟩,⟨Z1250,Z5189,Z1250,Z1250⟩,⟨(R u48 Z2039 48),(R (R Z6154 u55 55) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3108,Z6993,Z3108,Z3108⟩⟩,⟨⟨Z518,Z4411,(R Z7782 u118 118),Z518⟩,⟨(R u32 Z1522 32),Z5394,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),(R Z6438 u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3339,Z7099,Z3339,Z3339⟩⟩,⟨⟨Z742,Z4739,Z742,Z742⟩,⟨Z1749,Z5681,Z1749,Z1749⟩,⟨(R u112 Z2435 112),Z6718,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3560,(R Z7331 u75 75),Z3560,Z3560⟩⟩,⟨⟨Z1016,Z4969,Z1016,Z1016⟩,⟨Z1868,Z5870,Z1868,Z1868⟩,⟨Z2736,Z6862,Z2736,Z2736⟩,⟨Z3823,(R Z7458 u122 122),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3830,(R (R Z7464 u55 55) u119 119),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1023,Z4983,Z1023,Z1023⟩,⟨Z1874,(R Z5942 u122 122),Z1874,Z1874⟩,⟨Z2744,(R Z6877 u118 118),Z2744,Z2744⟩⟩,⟨⟨Z291,Z4131,(R Z7594 u122 122),Z291⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5202,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2048 48),Z6166,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3126 u57 57),Z7000,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4435,(R (R Z7788 u118 118) u122 122),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z5414,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z6446,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3357,Z7128,Z3357,Z3357⟩⟩,⟨⟨(R Z771 u75 75),Z4756,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1754,Z5694,Z1754,Z1754⟩,⟨(R u112 Z2472 112),(R Z6728 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3616,(R (R (R Z7358 u55 55) u75 75) u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R Z7486 u122 122),(R u65 Z127 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5014,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1924,(R Z6010 u118 118),Z1924,Z1924⟩,⟨(R u113 Z2930 113),Z6900,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z321 u3 3),Z4199,(R (R Z7619 u55 55) u119 119),(R Z321 u3 3)⟩,⟨(R u25 Z1372 25),Z5257,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨(R u105 Z2119 105),(R Z6286 u75 75),(R u105 Z2119 105),(R u105 Z2119 105)⟩,⟨Z3182,Z7026,Z3182,Z3182⟩⟩,⟨⟨Z622,Z4531,(R Z7810 u118 118),Z622⟩,⟨(R u32 Z1578 32),Z5501,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u105 Z2332 105),Z6571,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3417,(R Z7149 u122 122),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4839,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z5746,Z1796,Z1796⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6776 u75 75) u122 122),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3653,(R (R Z7383 u75 75) u118 118),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z179,Z3983,(R Z7528 u122 122),Z179⟩,⟨Z1148,Z5061,Z1148,Z1148⟩,⟨(R Z1971 u118 118),Z6062,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6938,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z350 u69 69),Z4267,(R (R Z7737 u55 55) u119 119),(R Z350 u69 69)⟩,⟨(R u32 Z1425 32),Z5330,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u10 Z2156 10),Z6342,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R Z3261 u119 119),(R (R Z7063 u75 75) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z657,Z4619,(R (R Z7846 u118 118) u122 122),Z657⟩,⟨(R u32 Z1642 32),Z5590,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),(R (R Z6616 u55 55) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3447,Z7172,Z3447,Z3447⟩⟩,⟨⟨Z941,Z4900,Z941,Z941⟩,⟨Z1821,Z5809,Z1821,Z1821⟩,⟨Z2628,Z6798,Z2628,Z2628⟩,⟨Z3708,Z7403,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4067,(R (R Z7553 u55 55) u119 119),(R u1 Z212 1)⟩,⟨(R u32 Z1221 32),Z5132,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z6110,Z2018,Z2018⟩,⟨Z3077,Z6958,Z3077,Z3077⟩⟩,⟨⟨Z403,Z4347,(R (R Z7764 u55 55) u119 119),Z403⟩,⟨Z1466,Z5360,Z1466,Z1466⟩,⟨(R u105 Z2226 105),Z6394,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3322,Z7082,Z3322,Z3322⟩⟩,⟨⟨(R Z719 u74 74),Z4703,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1658 96),Z5649,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),(R Z6686 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3506,(R (R Z7315 u75 75) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R Z986 u81 81),Z4931,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1854,Z5835,Z1854,Z1854⟩,⟨Z2673,Z6846,Z2673,Z2673⟩,⟨Z3769,Z7445,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3847,(R Z7474 u118 118),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1028,Z4988,Z1028,Z1028⟩,⟨Z1885,Z5960,Z1885,Z1885⟩,⟨Z2754,(R Z6885 u75 75),Z2754,Z2754⟩⟩,⟨⟨(R Z295 u69 69),Z4147,Z7599,(R Z295 u69 69)⟩,⟨(R u25 Z1316 25),Z5225,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u112 Z2064 112),(R Z6242 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3134,(R (R Z7005 u55 55) u119 119),Z3134,Z3134⟩⟩,⟨⟨(R u10 Z567 10),Z4459,(R (R Z7792 u55 55) u119 119),(R u10 Z567 10)⟩,⟨(R u96 Z1549 96),Z5436,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z6546,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3380,(R (R Z7133 u55 55) u119 119),Z3380,Z3380⟩⟩,⟨⟨(R Z775 u75 75),Z4772,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1759 u97 97),Z5702,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2476 112),Z6738,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3620,(R Z7362 u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z158,Z3869,Z7492,Z158⟩,⟨Z1095,Z5023,Z1095,Z1095⟩,⟨Z1931,(R Z6018 u122 122),Z1931,Z1931⟩,⟨Z2959,(R Z6922 u75 75),Z2959,Z2959⟩⟩,⟨⟨Z331,Z4215,(R (R (R Z7623 u55 55) u118 118) u119 119),Z331⟩,⟨(R u25 Z1376 25),Z5267,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R u105 Z2128 105),Z6298,(R u105 Z2128 105),(R u105 Z2128 105)⟩,⟨(R Z3207 u122 122),(R Z7030 u118 118),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z632,Z4547,(R Z7815 u122 122),Z632⟩,⟨(R u32 Z1582 32),Z5508,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u105 Z2338 105),(R Z6582 u118 118),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3424,(R (R Z7159 u55 55) u119 119),Z3424,Z3424⟩⟩,⟨⟨Z921,Z4848,Z921,Z921⟩,⟨Z1800,Z5760,Z1800,Z1800⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6783,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3660,(R (R (R (R Z7388 u55 55) u75 75) u118 118) u119 119),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z187,Z4011,Z7533,Z187⟩,⟨(R u85 Z1185 85),Z5069,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z1975 u118 118),Z6078,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3035,(R Z6943 u122 122),Z3035,Z3035⟩⟩,⟨⟨Z356,Z4291,(R Z7743 u118 118),Z356⟩,⟨(R u32 Z1432 32),Z5340,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6362,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7067 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z666 u69 69),Z4647,(R (R Z7851 u55 55) u119 119),(R Z666 u69 69)⟩,⟨(R u96 Z1646 96),Z5603,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),(R Z6654 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3465,(R Z7298 u75 75),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4906,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1839,Z5814,Z1839,Z1839⟩,⟨Z2648,Z6810,Z2648,Z2648⟩,⟨Z3721,(R Z7408 u122 122),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z261,Z4083,(R (R Z7558 u118 118) u122 122),Z261⟩,⟨(R u96 Z1236 96),Z5146,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2026 u119 119),Z6130,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z3099 u122 122),Z6965,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u10 Z471 10),Z4367,Z7768,(R u10 Z471 10)⟩,⟨(R u85 Z1500 85),Z5374,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2240 u75 75),Z6414,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩,⟨⟨Z724,Z4719,Z724,Z724⟩,⟨Z1712,Z5666,Z1712,Z1712⟩,⟨(R u112 Z2428 112),(R (R Z6696 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3528,(R Z7319 u75 75),Z3528,Z3528⟩⟩,⟨⟨Z993,Z4940,Z993,Z993⟩,⟨Z1859,Z5852,Z1859,Z1859⟩,⟨Z2677,(R (R Z6852 u55 55) u119 119),Z2677,Z2677⟩,⟨Z3793,(R Z7450 u122 122),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3854,Z7478,(R u65 Z67 65)⟩,⟨Z1036,Z4994,Z1036,Z1036⟩,⟨Z1894,Z5978,Z1894,Z1894⟩,⟨Z2852,Z6891,Z2852,Z2852⟩⟩,⟨⟨Z299,Z4163,Z7604,Z299⟩,⟨(R (R Z1355 u89 89) u122 122),Z5240,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u112 Z2071 112),(R Z6262 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3152 u117 117),(R Z7011 u118 118),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4479,Z7796,(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1559 96),Z5453,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2292,(R (R Z6554 u55 55) u119 119),Z2292,Z2292⟩,⟨Z3392,Z7137,Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4786,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1763 u97 97),Z5707,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2480 112),(R (R Z6744 u55 55) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3637,(R (R Z7367 u75 75) u122 122),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3874,(R (R Z7497 u55 55) u119 119),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1119 u21 21),Z5043,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1948,Z6028,Z1948,Z1948⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6927 u75 75) u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z336,Z4231,(R (R (R Z7627 u55 55) u119 119) u122 122),Z336⟩,⟨Z1404,Z5286,Z1404,Z1404⟩,⟨(R u105 (R Z2134 u97 97) 105),Z6325,(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,⟨Z3223,(R Z7034 u122 122),Z3223,Z3223⟩⟩,⟨⟨(R Z640 u9 9),Z4575,(R (R Z7834 u118 118) u122 122),(R Z640 u9 9)⟩,⟨(R u96 Z1602 96),Z5547,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2345,(R Z6592 u122 122),Z2345,Z2345⟩,⟨Z3430,(R (R Z7164 u118 118) u122 122),Z3430,Z3430⟩⟩,⟨⟨Z925,Z4860,Z925,Z925⟩,⟨Z1811,Z5776,Z1811,Z1811⟩,⟨(R (R Z2574 u118 118) u122 122),(R Z6788 u118 118),(R (R Z2574 u118 118) u122 122),(R (R Z2574 u118 118) u122 122)⟩,⟨Z3668,(R (R (R (R Z7392 u55 55) u75 75) u119 119) u122 122),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z191,Z4035,Z7537,Z191⟩,⟨(R Z1199 u119 119),Z5089,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1988,(R (R Z6086 u55 55) u119 119),Z1988,Z1988⟩,⟨Z3046,Z6949,Z3046,Z3046⟩⟩,⟨⟨Z379,Z4311,Z7747,Z379⟩,⟨(R u96 Z1446 96),Z5345,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2207,Z6378,Z2207,Z2207⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7073,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z671,Z4667,Z671,Z671⟩,⟨(R u96 Z1650 96),Z5622,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),(R Z6662 u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3493,(R (R (R Z7303 u55 55) u75 75) u119 119),Z3493,Z3493⟩⟩,⟨⟨Z971,Z4912,Z971,Z971⟩,⟨Z1844,Z5821,Z1844,Z1844⟩,⟨Z2661,(R Z6815 u122 122),Z2661,Z2661⟩,⟨Z3759,Z7414,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4099,(R (R Z7562 u55 55) u119 119),(R Z269 u2 2)⟩,⟨(R u96 Z1244 96),Z5182,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2030,Z6146,Z2030,Z2030⟩,⟨(R Z3104 u122 122),Z6969,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4391,(R Z7773 u122 122),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u85 Z1512 85),Z5389,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2248 48),(R Z6432 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3333,Z7093,Z3333,Z3333⟩⟩,⟨⟨Z738,Z4734,Z738,Z738⟩,⟨(R (R Z1735 u2 2) u50 50),Z5674,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2432 112),(R Z6706 u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3555,(R (R Z7327 u75 75) u118 118),Z3555,Z3555⟩⟩,⟨⟨Z1008,Z4953,Z1008,Z1008⟩,⟨Z1865,Z5862,Z1865,Z1865⟩,⟨(R u49 Z2686 49),(R (R Z6859 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3810,Z7455,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3859,(R Z7482 u118 118),(R u65 Z115 65)⟩,⟨Z1040,Z5001,Z1040,Z1040⟩,⟨(R (R Z1919 u69 69) u97 97),Z5996,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z6896 u118 118),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z308,Z4179,(R Z7609 u122 122),Z308⟩,⟨(R (R Z1359 u74 74) u122 122),Z5252,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u105 Z2112 105),(R (R (R Z6278 u55 55) u75 75) u119 119),(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨(R Z3157 u117 117),Z7015,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z617 u74 74),Z4503,Z7806,(R Z617 u74 74)⟩,⟨(R u32 Z1573 32),Z5478,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u105 Z2326 105),Z6562,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3397,Z7144,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4814,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1787 u3 3),Z5738,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2484 112),(R Z6764 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3644,(R (R (R Z7373 u55 55) u75 75) u119 119),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z172,Z3885,Z7522,Z172⟩,⟨(R u85 Z1126 85),Z5053,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1957,Z6042,Z1957,Z1957⟩,⟨Z3005,Z6932,Z3005,Z3005⟩⟩,⟨⟨Z346,Z4247,Z7632,Z346⟩,⟨(R (R Z1410 u75 75) u89 89),Z5305,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u10 Z2152 10),(R Z6330 u118 118),(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨(R Z3236 u55 55),(R Z7055 u75 75),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z650,Z4599,Z7842,Z650⟩,⟨(R u96 Z1606 96),Z5565,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),Z6606,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3437,(R (R Z7168 u55 55) u119 119),Z3437,Z3437⟩⟩,⟨⟨(R Z932 u81 81),Z4875,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1815 u97 97),Z5787,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2615 113),Z6792,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3675,(R (R Z7396 u75 75) u122 122),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4051,(R (R Z7542 u55 55) u119 119),(R u1 Z199 1)⟩,⟨(R u32 Z1215 32),Z5117,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2007,Z6094,Z2007,Z2007⟩,⟨Z3050,(R Z6954 u118 118),Z3050,Z3050⟩⟩,⟨⟨Z386,Z4331,(R (R (R Z7759 u55 55) u118 118) u119 119),Z386⟩,⟨(R u96 Z1456 96),Z5353,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2213 u41 41),(R (R Z6386 u55 55) u119 119),(R Z2213 u41 41),(R Z2213 u41 41)⟩,⟨Z3318,(R (R Z7078 u55 55) u119 119),Z3318,Z3318⟩⟩,⟨⟨Z695,Z4683,Z695,Z695⟩,⟨(R u96 Z1654 96),Z5629,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z6676 u55 55) u118 118) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3500,(R Z7310 u75 75),Z3500,Z3500⟩⟩,⟨⟨Z981,Z4925,Z981,Z981⟩,⟨Z1848,Z5826,Z1848,Z1848⟩,⟨Z2669,Z6842,Z2669,Z2669⟩,⟨Z3763,(R (R Z7419 u55 55) u119 119),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z287,Z4115,Z7589,Z287⟩,⟨(R u25 Z1255 25),Z5192,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u48 Z2041 48),(R (R Z6156 u55 55) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3109,Z6995,Z3109,Z3109⟩⟩,⟨⟨Z519,Z4415,(R (R Z7783 u55 55) u119 119),Z519⟩,⟨(R u32 Z1523 32),Z5404,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),(R Z6440 u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3341,(R Z7102 u118 118),Z3341,Z3341⟩⟩,⟨⟨Z743,Z4741,Z743,Z743⟩,⟨Z1750,Z5684,Z1750,Z1750⟩,⟨(R u112 Z2436 112),Z6721,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3561,(R Z7353 u75 75),Z3561,Z3561⟩⟩,⟨⟨Z1017,Z4970,Z1017,Z1017⟩,⟨Z1869,Z5871,Z1869,Z1869⟩,⟨Z2737,(R (R Z6870 u55 55) u119 119),Z2737,Z2737⟩,⟨Z3826,Z7459,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R Z7465 u122 122),(R u65 Z19 65)⟩,⟨Z1024,Z4984,Z1024,Z1024⟩,⟨Z1875,Z5954,Z1875,Z1875⟩,⟨Z2748,(R (R (R Z6878 u55 55) u119 119) u122 122),Z2748,Z2748⟩⟩,⟨⟨Z292,Z4135,Z7595,Z292⟩,⟨Z1307,Z5203,Z1307,Z1307⟩,⟨(R u48 Z2050 48),(R Z6234 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3127 u57 57),Z7001,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4439,(R Z7789 u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z5415,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z6534,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3359,Z7129,Z3359,Z3359⟩⟩,⟨⟨(R Z772 u75 75),Z4758,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1755,Z5695,Z1755,Z1755⟩,⟨(R u112 Z2473 112),Z6729,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3617,(R (R Z7359 u75 75) u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R Z7487 u122 122),(R u65 Z130 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5015,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1925,(R Z6012 u118 118),Z1925,Z1925⟩,⟨(R u113 (R u105 Z2933 105) 113),(R Z6917 u75 75),(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩⟩,⟨⟨(R Z322 u3 3),Z4203,(R Z7620 u122 122),(R Z322 u3 3)⟩,⟨(R u25 Z1373 25),Z5262,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R u105 Z2121 105),(R Z6288 u75 75),(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨Z3184,(R (R (R Z7027 u55 55) u118 118) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z626,Z4535,(R (R (R Z7812 u55 55) u119 119) u122 122),Z626⟩,⟨(R u32 Z1579 32),Z5503,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u105 Z2333 105),Z6572,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3418,Z7150,Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4840,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1797,Z5752,Z1797,Z1797⟩,⟨(R u113 Z2506 113),(R Z6777 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3654,(R (R (R Z7384 u55 55) u75 75) u119 119),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z183,Z3987,Z7529,Z183⟩,⟨(R (R Z1172 u21 21) u55 55),Z5063,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1972,Z6064,Z1972,Z1972⟩,⟨(R (R Z3023 u51 51) u57 57),Z6940,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z352 u69 69),Z4275,(R Z7738 u122 122),(R Z352 u69 69)⟩,⟨(R u32 Z1426 32),Z5332,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2157 u41 41),Z6343,(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨(R Z3262 u119 119),(R (R (R Z7064 u55 55) u75 75) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z660,Z4627,(R (R Z7847 u118 118) u122 122),Z660⟩,⟨(R u96 Z1643 96),Z5592,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),(R Z6618 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3452,(R Z7293 u75 75),Z3452,Z3452⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4903,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1822,Z5811,Z1822,Z1822⟩,⟨Z2645,(R (R Z6802 u55 55) u119 119),Z2645,Z2645⟩,⟨Z3710,Z7405,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z247,Z4071,Z7555,Z247⟩,⟨(R u96 Z1229 96),Z5135,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,Z6114,Z2021,Z2021⟩,⟨Z3078,Z6961,Z3078,Z3078⟩⟩,⟨⟨Z404,Z4355,(R (R Z7765 u55 55) u119 119),Z404⟩,⟨(R u25 Z1473 25),Z5361,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u105 Z2227 105),Z6398,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3323,Z7085,Z3323,Z3323⟩⟩,⟨⟨(R Z720 u74 74),Z4707,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5652,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2409 48),(R (R (R Z6690 u55 55) u119 119) u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3510,(R (R (R Z7316 u55 55) u75 75) u119 119),Z3510,Z3510⟩⟩,⟨⟨(R Z988 u81 81),Z4932,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1856,Z5836,Z1856,Z1856⟩,⟨Z2674,Z6847,Z2674,Z2674⟩,⟨Z3771,Z7447,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3849,(R (R Z7475 u55 55) u119 119),(R u65 Z62 65)⟩,⟨Z1029,Z4989,Z1029,Z1029⟩,⟨Z1887,(R Z5966 u75 75),Z1887,Z1887⟩,⟨(R Z2756 u50 50),Z6886,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z296 u69 69),Z4151,(R Z7600 u118 118),(R Z296 u69 69)⟩,⟨(R u25 (R u10 Z1317 10) 25),Z5235,(R u25 (R u10 Z1317 10) 25),(R u25 (R u10 Z1317 10) 25)⟩,⟨(R u112 Z2065 112),(R Z6244 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3138,(R Z7006 u122 122),Z3138,Z3138⟩⟩,⟨⟨(R u10 Z568 10),Z4463,(R (R Z7793 u55 55) u119 119),(R u10 Z568 10)⟩,⟨(R u96 Z1556 96),Z5440,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z6548,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3384,(R Z7134 u122 122),Z3384,Z3384⟩⟩,⟨⟨Z777,Z4774,Z777,Z777⟩,⟨(R Z1760 u97 97),Z5704,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2477 112),Z6740,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3632,(R Z7364 u75 75),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z159,Z3870,Z7493,Z159⟩,⟨Z1111,Z5025,Z1111,Z1111⟩,⟨Z1934,(R Z6020 u122 122),Z1934,Z1934⟩,⟨Z2962,(R Z6923 u75 75),Z2962,Z2962⟩⟩,⟨⟨Z332,Z4219,(R (R Z7624 u118 118) u122 122),Z332⟩,⟨Z1377,Z5269,Z1377,Z1377⟩,⟨(R u105 (R Z2130 u97 97) 105),Z6310,(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,⟨(R Z3208 u118 118),(R (R (R Z7031 u55 55) u119 119) u122 122),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z633,Z4551,(R Z7816 u122 122),Z633⟩,⟨(R u96 Z1599 96),Z5524,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2339 105),(R (R Z6586 u55 55) u119 119),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3425,(R Z7160 u122 122),Z3425,Z3425⟩⟩,⟨⟨Z922,Z4853,Z922,Z922⟩,⟨Z1801,Z5764,Z1801,Z1801⟩,⟨(R u113 Z2551 113),Z6784,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3661,(R (R (R Z7389 u75 75) u118 118) u122 122),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z188,Z4019,(R Z7534 u118 118),Z188⟩,⟨(R u85 Z1186 85),Z5072,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1976 u118 118),Z6080,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3042,Z6944,Z3042,Z3042⟩⟩,⟨⟨Z374,Z4299,(R (R Z7744 u55 55) u119 119),Z374⟩,⟨(R u96 Z1440 96),Z5342,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,Z6365,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7068,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z668 u69 69),Z4651,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1647 96),Z5606,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),(R Z6656 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3488,(R Z7299 u75 75),Z3488,Z3488⟩⟩,⟨⟨Z967,Z4908,Z967,Z967⟩,⟨Z1840,Z5815,Z1840,Z1840⟩,⟨(R (R Z2650 u50 50) u51 51),Z6812,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3739,Z7409,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z262,Z4087,(R Z7559 u118 118),Z262⟩,⟨(R u96 Z1238 96),Z5147,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2027 u119 119),Z6132,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z3100 u122 122),(R Z6966 u118 118),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u10 Z472 10),Z4371,Z7770,(R u10 Z472 10)⟩,⟨(R u85 Z1501 85),Z5376,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2242,Z6418,Z2242,Z2242⟩,⟨Z3327,(R Z7090 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z735,Z4723,Z735,Z735⟩,⟨Z1723,Z5668,Z1723,Z1723⟩,⟨(R u112 Z2429 112),(R (R Z6698 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3536,(R Z7322 u75 75),Z3536,Z3536⟩⟩,⟨⟨Z995,Z4942,Z995,Z995⟩,⟨Z1860,Z5857,Z1860,Z1860⟩,⟨Z2678,Z6854,Z2678,Z2678⟩,⟨Z3794,Z7451,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3855,(R (R (R Z7479 u55 55) u118 118) u119 119),(R u65 Z68 65)⟩,⟨Z1037,Z4996,Z1037,Z1037⟩,⟨Z1896,Z5990,Z1896,Z1896⟩,⟨(R Z2864 u55 55),Z6892,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z300,Z4167,Z7606,Z300⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5241,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2073 112),(R Z6270 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3153 u117 117),(R (R Z7012 u55 55) u119 119),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4483,(R Z7803 u118 118),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1560 96),Z5459,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,(R (R Z6556 u55 55) u119 119),Z2295,Z2295⟩,⟨Z3393,(R Z7140 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4787,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z5712,Z1765,Z1765⟩,⟨(R u112 Z2481 112),(R Z6745 u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3639,(R Z7369 u75 75),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3875,(R Z7498 u122 122),(R (R Z163 u2 2) u3 3)⟩,⟨Z1121,Z5044,Z1121,Z1121⟩,⟨Z1951,Z6030,Z1951,Z1951⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z6928 u55 55) u75 75) u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z343,Z4235,(R (R Z7628 u55 55) u119 119),Z343⟩,⟨(R (R Z1407 u75 75) u89 89),Z5288,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u105 (R Z2135 u97 97) 105),Z6326,(R u105 (R Z2135 u97 97) 105),(R u105 (R Z2135 u97 97) 105)⟩,⟨Z3224,(R Z7035 u122 122),Z3224,Z3224⟩⟩,⟨⟨(R Z643 u9 9),Z4579,(R (R (R Z7837 u55 55) u119 119) u122 122),(R Z643 u9 9)⟩,⟨(R u96 Z1603 96),Z5548,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),Z6594,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3433,(R Z7165 u118 118),Z3433,Z3433⟩⟩,⟨⟨Z927,Z4861,Z927,Z927⟩,⟨(R Z1812 u97 97),Z5784,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2603 113),(R (R Z6789 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3670,(R (R (R Z7393 u55 55) u75 75) u119 119),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z192,Z4039,Z7538,Z192⟩,⟨(R u32 Z1209 32),Z5095,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,(R (R Z6088 u55 55) u119 119),Z1990,Z1990⟩,⟨Z3047,Z6950,Z3047,Z3047⟩⟩,⟨⟨Z380,Z4319,(R (R Z7755 u55 55) u119 119),Z380⟩,⟨(R u96 Z1450 96),Z5346,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2209,Z6380,Z2209,Z2209⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7074,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u10 Z676 10),Z4671,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1651 96),Z5623,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),(R Z6664 u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3495,(R (R Z7304 u75 75) u122 122),Z3495,Z3495⟩⟩,⟨⟨Z972,Z4915,Z972,Z972⟩,⟨Z1845,Z5823,Z1845,Z1845⟩,⟨Z2664,Z6816,Z2664,Z2664⟩,⟨Z3760,Z7415,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4103,(R (R Z7563 u55 55) u119 119),(R Z270 u2 2)⟩,⟨(R u96 Z1245 96),Z5185,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),Z6148,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3105,Z6970,Z3105,Z3105⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4399,Z7774,(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R Z1515 u89 89),Z5391,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2253 48),(R (R Z6434 u55 55) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3335,Z7094,Z3335,Z3335⟩⟩,⟨⟨Z739,Z4735,Z739,Z739⟩,⟨(R (R Z1736 u2 2) u50 50),Z5677,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2433 112),Z6713,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3557,(R (R (R Z7328 u55 55) u75 75) u119 119),Z3557,Z3557⟩⟩,⟨⟨Z1014,Z4957,Z1014,Z1014⟩,⟨Z1866,Z5868,Z1866,Z1866⟩,⟨(R u49 Z2687 49),(R Z6860 u122 122),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3813,(R Z7456 u118 118),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3860,(R (R (R Z7483 u55 55) u119 119) u122 122),(R u65 Z117 65)⟩,⟨Z1041,Z5002,Z1041,Z1041⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5998,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R Z6897 u55 55) u119 119),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z309,Z4183,Z7610,Z309⟩,⟨Z1360,Z5254,Z1360,Z1360⟩,⟨(R u105 Z2113 105),(R (R (R Z6280 u55 55) u75 75) u119 119),(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨Z3163,(R Z7022 u118 118),Z3163,Z3163⟩⟩,⟨⟨Z618,Z4507,Z7807,Z618⟩,⟨(R u32 Z1575 32),Z5480,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u105 Z2327 105),Z6566,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3399,Z7146,Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4816,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5743,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2485 112),(R Z6771 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3647,(R (R Z7374 u75 75) u122 122),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z173,Z3886,Z7523,Z173⟩,⟨(R u85 Z1127 85),Z5054,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1959,Z6046,Z1959,Z1959⟩,⟨Z3006,Z6933,Z3006,Z3006⟩⟩,⟨⟨(R Z347 u69 69),Z4251,Z7733,(R Z347 u69 69)⟩,⟨(R Z1411 u75 75),Z5306,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2153,(R (R Z6334 u55 55) u119 119),Z2153,Z2153⟩,⟨Z3250,(R Z7058 u75 75),Z3250,Z3250⟩⟩,⟨⟨Z651,Z4607,(R (R (R (R Z7843 u55 55) u118 118) u119 119) u122 122),Z651⟩,⟨(R u96 Z1607 96),Z5581,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),Z6608,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3443,(R (R Z7169 u55 55) u119 119),Z3443,Z3443⟩⟩,⟨⟨(R Z933 u81 81),Z4879,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1817 u97 97),Z5788,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2616 113),Z6793,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3679,Z7398,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4055,(R Z7543 u122 122),(R u1 Z201 1)⟩,⟨(R u32 Z1216 32),Z5118,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z6098,Z2010,Z2010⟩,⟨Z3051,(R (R Z6955 u55 55) u119 119),Z3051,Z3051⟩⟩,⟨⟨Z392,Z4335,(R (R Z7760 u118 118) u122 122),Z392⟩,⟨(R u96 Z1457 96),Z5355,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2217 105),(R (R Z6388 u55 55) u119 119),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3319,(R Z7079 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z705,Z4687,Z705,Z705⟩,⟨(R u96 Z1655 96),Z5630,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R (R Z6678 u118 118) u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3501,(R Z7311 u75 75),Z3501,Z3501⟩⟩,⟨⟨(R Z983 u81 81),Z4927,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1850,Z5827,Z1850,Z1850⟩,⟨Z2670,(R Z6843 u118 118),Z2670,Z2670⟩,⟨Z3764,(R Z7420 u122 122),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z288,Z4119,Z7591,Z288⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5195,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u48 Z2044 48),(R Z6158 u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3114,(R Z6996 u118 118),Z3114,Z3114⟩⟩,⟨⟨Z522,Z4419,(R Z7784 u122 122),Z522⟩,⟨(R u32 Z1532 32),Z5405,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),Z6442,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3351,(R (R Z7103 u55 55) u119 119),Z3351,Z3351⟩⟩,⟨⟨Z748,Z4742,Z748,Z748⟩,⟨Z1751,Z5686,Z1751,Z1751⟩,⟨(R u112 Z2437 112),Z6723,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3589,(R Z7354 u75 75),Z3589,Z3589⟩⟩,⟨⟨Z1018,Z4979,Z1018,Z1018⟩,⟨Z1870,Z5872,Z1870,Z1870⟩,⟨Z2738,(R Z6871 u122 122),Z2738,Z2738⟩,⟨Z3827,Z7460,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3832,Z7466,(R u65 Z21 65)⟩,⟨Z1025,Z4985,Z1025,Z1025⟩,⟨Z1880,Z5956,Z1880,Z1880⟩,⟨Z2749,(R (R Z6879 u55 55) u119 119),Z2749,Z2749⟩⟩,⟨⟨Z293,Z4139,Z7596,Z293⟩,⟨(R u25 (R u10 Z1310 10) 25),Z5222,(R u25 (R u10 Z1310 10) 25),(R u25 (R u10 Z1310 10) 25)⟩,⟨(R u112 Z2058 112),(R Z6238 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3130 u57 57),Z7003,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4443,(R Z7790 u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5416,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z6536,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3372,Z7131,Z3372,Z3372⟩⟩,⟨⟨(R Z773 u75 75),Z4768,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1756,Z5696,Z1756,Z1756⟩,⟨(R u112 Z2474 112),Z6733,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3618,(R Z7360 u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3866,Z7488,(R Z139 u75 75)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5016,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1929,(R (R Z6014 u55 55) u119 119),Z1929,Z1929⟩,⟨(R u113 (R u105 Z2936 105) 113),(R Z6918 u75 75),(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩⟩,⟨⟨(R Z323 u3 3),Z4207,Z7621,(R Z323 u3 3)⟩,⟨(R u25 Z1374 25),Z5263,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u105 Z2122 105),(R Z6290 u75 75),(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R (R Z3205 u118 118) u122 122),(R (R Z7028 u118 118) u122 122),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨Z627,Z4539,(R (R Z7813 u55 55) u119 119),Z627⟩,⟨(R u32 Z1580 32),Z5505,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2334 105),Z6578,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3420,Z7151,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4843,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1798,Z5757,Z1798,Z1798⟩,⟨(R u113 Z2508 113),Z6779,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3656,(R (R Z7385 u75 75) u122 122),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z185,Z3995,Z7530,Z185⟩,⟨(R u85 Z1175 85),Z5064,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1973 u118 118),Z6066,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6941 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z353,Z4283,Z7740,Z353⟩,⟨(R u32 Z1430 32),Z5336,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2164 105),Z6344,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3264,(R (R Z7065 u75 75) u122 122),Z3264,Z3264⟩⟩,⟨⟨Z663,Z4635,(R (R (R Z7849 u55 55) u119 119) u122 122),Z663⟩,⟨(R u96 Z1644 96),Z5597,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z6622,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3458,(R Z7294 u75 75),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4904,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z5812,Z1828,Z1828⟩,⟨Z2646,(R Z6803 u122 122),Z2646,Z2646⟩,⟨Z3716,(R Z7406 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z249,Z4075,Z7556,Z249⟩,⟨(R u96 Z1232 96),Z5137,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2024 u119 119),Z6116,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3086,Z6962,Z3086,Z3086⟩⟩,⟨⟨Z405,Z4359,(R Z7766 u122 122),Z405⟩,⟨(R u25 Z1485 25),Z5362,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u105 Z2229 105),Z6400,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3324,Z7086,Z3324,Z3324⟩⟩,⟨⟨Z721,Z4711,Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5658,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2410 48),(R (R (R Z6692 u55 55) u119 119) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3512,(R (R Z7317 u75 75) u122 122),Z3512,Z3512⟩⟩,⟨⟨Z989,Z4937,Z989,Z989⟩,⟨Z1857,Z5837,Z1857,Z1857⟩,⟨Z2675,Z6848,Z2675,Z2675⟩,⟨Z3773,(R Z7448 u118 118),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3850,(R Z7476 u122 122),(R u65 Z64 65)⟩,⟨Z1030,Z4992,Z1030,Z1030⟩,⟨Z1892,Z5970,Z1892,Z1892⟩,⟨(R Z2757 u50 50),Z6887,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z297 u69 69),Z4155,(R (R Z7601 u55 55) u119 119),(R Z297 u69 69)⟩,⟨(R u10 Z1327 10),Z5237,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2067 112),(R Z6254 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3141,Z7008,Z3141,Z3141⟩⟩,⟨⟨(R u10 Z569 10),Z4467,(R Z7794 u122 122),(R u10 Z569 10)⟩,⟨(R u96 Z1557 96),Z5441,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),(R Z6550 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3385,Z7135,Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4778,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1761 u97 97),Z5705,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2478 112),Z6742,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3633,(R (R Z7365 u75 75) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z160,Z3871,Z7495,Z160⟩,⟨Z1114,Z5028,Z1114,Z1114⟩,⟨Z1943,Z6022,Z1943,Z1943⟩,⟨Z2965,(R Z6924 u75 75),Z2965,Z2965⟩⟩,⟨⟨Z334,Z4223,(R Z7625 u118 118),Z334⟩,⟨Z1380,Z5271,Z1380,Z1380⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6314,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R (R Z3210 u118 118) u122 122),(R (R Z7032 u55 55) u119 119),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨Z634,Z4563,Z7817,Z634⟩,⟨(R u96 Z1600 96),Z5526,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2340 105),(R (R Z6588 u55 55) u119 119),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3427,Z7161,Z3427,Z3427⟩⟩,⟨⟨Z923,Z4854,Z923,Z923⟩,⟨Z1808,Z5765,Z1808,Z1808⟩,⟨(R u113 Z2552 113),Z6785,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3663,(R (R Z7390 u75 75) u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z189,Z4023,(R (R Z7535 u55 55) u119 119),Z189⟩,⟨(R u85 Z1188 85),Z5075,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1977,(R Z6082 u118 118),Z1977,Z1977⟩,⟨Z3043,Z6945,Z3043,Z3043⟩⟩,⟨⟨Z377,Z4303,(R Z7745 u122 122),Z377⟩,⟨(R u96 Z1444 96),Z5343,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2198,Z6366,Z2198,Z2198⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7069,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z669 u69 69),Z4659,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1648 96),Z5617,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),(R (R Z6658 u55 55) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3489,(R Z7301 u75 75),Z3489,Z3489⟩⟩,⟨⟨Z968,Z4909,Z968,Z968⟩,⟨Z1841,Z5816,Z1841,Z1841⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6813 u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3756,Z7410,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z263,Z4091,(R Z7560 u118 118),Z263⟩,⟨(R u96 Z1241 96),Z5164,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2028 u119 119),Z6134,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z3101 u122 122),(R (R Z6967 u55 55) u119 119),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u10 Z475 10),Z4375,(R Z7771 u118 118),(R u10 Z475 10)⟩,⟨(R u85 Z1506 85),Z5381,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2243 48),Z6426,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3328,(R (R Z7091 u55 55) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z736,Z4727,Z736,Z736⟩,⟨(R Z1733 u50 50),Z5669,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2430 112),(R (R Z6700 u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3542,(R Z7324 u75 75),Z3542,Z3542⟩⟩,⟨⟨Z999,Z4943,Z999,Z999⟩,⟨Z1863,Z5859,Z1863,Z1863⟩,⟨Z2679,Z6857,Z2679,Z2679⟩,⟨Z3797,Z7452,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3857,(R (R Z7480 u118 118) u122 122),(R u65 Z71 65)⟩,⟨Z1038,Z4997,Z1038,Z1038⟩,⟨Z1897,Z5992,Z1897,Z1897⟩,⟨(R Z2865 u55 55),Z6893,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z302,Z4171,(R Z7607 u118 118),Z302⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5248,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2074 112),(R Z6272 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3155 u117 117),(R Z7013 u122 122),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4487,(R (R Z7804 u55 55) u119 119),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1561 96),Z5464,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2315,(R Z6558 u122 122),Z2315,Z2315⟩,⟨Z3394,(R (R Z7141 u55 55) u119 119),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4789,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,Z5726,Z1770,Z1770⟩,⟨(R u112 Z2482 112),Z6746,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3641,(R Z7371 u75 75),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3880,Z7499,(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1122 85),Z5045,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1954,Z6032,Z1954,Z1954⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6929 u75 75) u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z344,Z4239,(R (R Z7629 u55 55) u119 119),Z344⟩,⟨(R Z1408 u89 89),Z5289,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2136,Z6327,Z2136,Z2136⟩,⟨Z3234,(R Z7053 u75 75),Z3234,Z3234⟩⟩,⟨⟨(R Z644 u9 9),Z4583,(R (R Z7838 u55 55) u119 119),(R Z644 u9 9)⟩,⟨(R u96 Z1604 96),Z5562,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),Z6597,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3434,(R Z7166 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R Z930 u81 81),Z4864,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1813 u97 97),Z5785,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2604 113),(R Z6790 u122 122),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3672,(R (R (R Z7394 u55 55) u75 75) u119 119),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z193,Z4043,Z7540,Z193⟩,⟨(R u32 Z1210 32),Z5105,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1998 u55 55),(R Z6090 u122 122),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z3048,Z6951,Z3048,Z3048⟩⟩,⟨⟨Z382,Z4323,(R Z7756 u122 122),Z382⟩,⟨(R u96 Z1451 96),Z5348,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2210 u41 41),(R Z6382 u118 118),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7076,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u10 Z678 10),Z4675,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u96 Z1652 96),Z5624,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6672,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3496,(R Z7306 u75 75),Z3496,Z3496⟩⟩,⟨⟨Z979,Z4921,Z979,Z979⟩,⟨Z1846,Z5824,Z1846,Z1846⟩,⟨Z2666,Z6839,Z2666,Z2666⟩,⟨Z3761,Z7417,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4107,(R Z7564 u122 122),(R Z272 u2 2)⟩,⟨(R u96 Z1247 96),Z5186,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),(R Z6150 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3107,Z6992,Z3107,Z3107⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4407,Z7775,(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1519,Z5393,Z1519,Z1519⟩,⟨(R u48 Z2254 48),(R (R Z6436 u55 55) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3337,Z7098,Z3337,Z3337⟩⟩,⟨⟨Z741,Z4738,Z741,Z741⟩,⟨(R (R Z1737 u2 2) u50 50),Z5679,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2434 112),Z6716,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3559,(R (R Z7329 u75 75) u122 122),Z3559,Z3559⟩⟩,⟨⟨Z1015,Z4959,Z1015,Z1015⟩,⟨Z1867,Z5869,Z1867,Z1867⟩,⟨(R u49 Z2698 49),Z6861,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3817,(R (R Z7457 u55 55) u119 119),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3861,(R (R Z7484 u55 55) u119 119),(R u65 Z118 65)⟩,⟨(R u85 Z1070 85),Z5007,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6006,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6898 u122 122),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z310,Z4187,Z7611,Z310⟩,⟨(R u25 Z1363 25),Z5255,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨(R u105 Z2115 105),(R (R Z6282 u75 75) u122 122),(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨Z3165,(R (R Z7023 u55 55) u119 119),Z3165,Z3165⟩⟩,⟨⟨Z620,Z4511,(R (R (R Z7808 u55 55) u118 118) u119 119),Z620⟩,⟨(R u32 Z1576 32),Z5491,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u105 Z2328 105),Z6569,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3412,(R Z7147 u118 118),Z3412,Z3412⟩⟩,⟨⟨Z883,Z4826,Z883,Z883⟩,⟨(R (R Z1789 u3 3) u51 51),Z5744,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2487 112),(R Z6773 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3649,(R Z7375 u75 75),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z174,Z3975,Z7525,Z174⟩,⟨(R u85 Z1129 85),Z5056,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1963,Z6048,Z1963,Z1963⟩,⟨Z3009,Z6936,Z3009,Z3009⟩⟩,⟨⟨(R Z348 u69 69),Z4255,Z7735,(R Z348 u69 69)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5309,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u10 Z2154 10),(R (R Z6336 u55 55) u119 119),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R Z3258 u119 119),(R Z7060 u75 75),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z654,Z4611,(R (R (R Z7844 u55 55) u118 118) u119 119),Z654⟩,⟨(R u96 Z1608 96),Z5583,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),(R Z6610 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3445,(R Z7170 u122 122),Z3445,Z3445⟩⟩,⟨⟨(R Z934 u81 81),Z4880,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1818,Z5801,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6796,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3680,Z7401,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4059,Z7544,(R u1 Z205 1)⟩,⟨(R u32 Z1218 32),Z5120,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2014,(R Z6106 u75 75),Z2014,Z2014⟩,⟨Z3052,(R Z6956 u122 122),Z3052,Z3052⟩⟩,⟨⟨Z400,Z4339,(R Z7762 u118 118),Z400⟩,⟨(R u96 Z1458 96),Z5357,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2218 105),(R Z6390 u122 122),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3320,Z7080,Z3320,Z3320⟩⟩,⟨⟨Z706,Z4691,Z706,Z706⟩,⟨(R u96 Z1656 96),Z5633,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),(R (R Z6680 u118 118) u122 122),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3503,(R Z7312 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R Z984 u81 81),Z4928,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1852,Z5832,Z1852,Z1852⟩,⟨Z2671,(R (R Z6844 u55 55) u119 119),Z2671,Z2671⟩,⟨Z3765,Z7422,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z289,Z4123,(R Z7592 u118 118),Z289⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5196,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2045 48),(R Z6160 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3115,(R (R Z6997 u55 55) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z531,Z4423,Z7786,Z531⟩,⟨(R u32 Z1533 32),Z5407,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),Z6444,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3352,Z7105,Z3352,Z3352⟩⟩,⟨⟨Z749,Z4745,Z749,Z749⟩,⟨Z1752,Z5689,Z1752,Z1752⟩,⟨(R u48 Z2458 48),Z6725,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3613,(R Z7356 u75 75),Z3613,Z3613⟩⟩,⟨⟨Z1019,Z4981,Z1019,Z1019⟩,⟨Z1871,Z5875,Z1871,Z1871⟩,⟨Z2742,(R (R (R Z6874 u55 55) u118 118) u119 119),Z2742,Z2742⟩,⟨Z3828,Z7462,Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39677 ok39677)
