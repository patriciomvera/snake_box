import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s39635 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391821) (lf 1107963581577871374) (lf 90117)) (node (lf 11879702697) (lf 1080959575597277230) (lf 1108000964973576260) (lf 11879702697)) (node (lf 7583965257) (lf 7379517379178834346028) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 141304022384690) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 3342711) (lf 1071939182068645910) (lf 1187857)) (node (lf 12416639129) (lf 1144024264971190339) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631495) (lf 9150485880549023481910) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302006923448) (lf 74769340923912) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698373277) (lf 1135014318145765392) (lf 135247849619492) (lf 14698373277)) (node (lf 516153) (lf 8043492064049366286352) (lf 516153) (lf 516153)) (node (lf 6241869853) (lf 74769341095944) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 1044909887320522760) (lf 1056893) (lf 1056893))) (node (node (lf 89464347826477860678582280) (lf 1116982328389730334) (lf 1108000964973576230) (lf 89464347826477860678582280)) (node (lf 1044953874766045382) (lf 6346436652957855711262) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 62129453998121) (lf 1157559254720086038) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195173) (lf 115454224252940) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926016521) (lf 3408215) (lf 1107963581578117134) (lf 40134926016521)) (node (lf 31339638579237) (lf 981883685752750132) (lf 8781596043866528170054) (lf 31339638579237)) (node (lf 1522263958689046594) (lf 8855355984270085161004) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104933028053) (lf 134151224066116) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252850312) (lf 3416479) (lf 9076689879462610255894) (lf 7674638256168252850312)) (node (lf 16845873339) (lf 1117009266760155220) (lf 16845873339) (lf 16845873339)) (node (lf 5973401685) (lf 9371900854828492554298) (lf 5973401685) (lf 5973401685)) (node (lf 140204578857147) (lf 8707502788712033533960) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 14832607389) (lf 878304192119652376) (lf 1126010965704917028) (lf 14832607389)) (node (lf 1548449) (lf 6420178589958019465240) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 1157562552315494408) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 9076861008551869251592) (lf 3318163) (lf 3318163))) (node (node (lf 163831125213194) (lf 918826693899681832) (lf 134148203774002) (lf 163831125213194)) (node (lf 44535388921925) (lf 7896044219945569435678) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930637) (lf 115454224138273) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260715) (lf 1107994367903711244) (lf 3260715) (lf 3260715)))) (node (node (node (lf 122891) (lf 3228003) (lf 9224416950041839468558) (lf 122891)) (node (lf 31339772698647) (lf 1116992774085738550) (lf 9224434997425697816650) (lf 31339772698647)) (node (lf 12544200349672429731908) (lf 9371765740242601426990) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1684412239320891446) (lf 1157552661139882058) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1252030385236410391) (lf 100066497421366) (lf 9076870023447705403414) (lf 1252030385236410391)) (node (lf 12685107357) (lf 1117012562409111619) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 9298122893429356281928) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245757) (lf 74770146426888) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270367) (lf 810737553593761820) (lf 1126035154961088548) (lf 270367)) (node (lf 1728707) (lf 7822230218754297856024) (lf 1728707) (lf 1728707)) (node (lf 1826975) (lf 17247535116) (lf 1826975) (lf 1826975)) (node (lf 3260687) (lf 891795194289242124) (lf 3260687) (lf 3260687))) (node (node (lf 15839133869) (lf 810742501865848876) (lf 1044950569250865202) (lf 15839133869)) (node (lf 1062970472298815690) (lf 9371765736944066543656) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135039063399170220) (lf 17247387686) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3440955) (lf 1108016358136594444) (lf 3440955) (lf 3440955)))) (node (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 82466727837718) (lf 81000834017446539126980612)) (node (lf 135252279746710) (lf 1135009369000796218) (lf 135252279746710) (lf 135252279746710)) (node (lf 52232641470535) (lf 9371900851529957670964) (lf 52232641470535) (lf 52232641470535)) (node (lf 113643749955258445950943320) (lf 1157559260223012968) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252200188107210760) (lf 900827137522073616) (lf 108856349179940) (lf 84628054252200188107210760)) (node (lf 8523341879) (lf 1144050653250650179) (lf 8523341879) (lf 8523341879)) (node (lf 14832853195) (lf 9298239994716249522262) (lf 14832853195) (lf 14832853195)) (node (lf 115457138711701987074490430) (lf 1044909887320277000) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1315079681447600132) (lf 878296495940796446) (lf 135247849619494) (lf 1315079681447600132)) (node (lf 40136939708425) (lf 6346391615862070296604) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810641) (lf 909815644944941070) (lf 1810641) (lf 1810641)) (node (lf 3473689) (lf 135247849357324) (lf 3473689) (lf 3473689))) (node (node (lf 104465417232526) (lf 1144008874291871788) (lf 1062958370958917700) (lf 104465417232526)) (node (lf 14966939791) (lf 9371909852132142661672) (lf 14966939791) (lf 14966939791)) (node (lf 111225898279995991730552880) (lf 135247849373729) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3162439) (lf 945833992576598030) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3162451) (lf 945833992576712718) (lf 1335435)) (node (lf 11879686289) (lf 1135002771931029550) (lf 1108013059601662020) (lf 11879686289)) (node (lf 1712329) (lf 9371765739143089799212) (lf 1712329) (lf 1712329)) (node (lf 16577880275) (lf 111055641018401) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854089) (lf 3449251) (lf 909809593067536406) (lf 26939175854089)) (node (lf 16711622837) (lf 981896879892283468) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 8043744286519220420662) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979451) (lf 945830694041518088) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102265185861770) (lf 878287699444989976) (lf 1044943972181000228) (lf 102265185861770)) (node (lf 499745) (lf 9371765723749927010320) (lf 499745) (lf 499745)) (node (lf 8389369933) (lf 88519813398536) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 1125974681821151240) (lf 2105597) (lf 2105597))) (node (node (lf 101166882300040) (lf 774711505823563816) (lf 1071986461069115430) (lf 101166882300040)) (node (lf 8560262142083443769480) (lf 7527046288075924013086) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551554600) (lf 1157562553255018518) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3326245) (lf 137447141163020) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110511187435657) (lf 3440987) (lf 7748542316153569624078) (lf 110511187435657)) (node (lf 64325255864357) (lf 1144013272338382900) (lf 9076843028238220197958) (lf 64325255864357)) (node (lf 133605092925651) (lf 8043735273822407524396) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982863572) (lf 137449758998596) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14295670937) (lf 3539325) (lf 9076707893861119770646) (lf 14295670937)) (node (lf 4094124085) (lf 1144030862041055299) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 9298239979323086733370) (lf 5973385289) (lf 5973385289)) (node (lf 1144052860663316666) (lf 675614714251886600) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10551816850933027094542) (lf 963859940656201752) (lf 1098993765584617508) (lf 10551816850933027094542)) (node (lf 2105529) (lf 6715371531134182948888) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 82472029306892) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 78067875823628) (lf 3449251) (lf 3449251))) (node (node (lf 3288702989) (lf 963862690173468712) (lf 945864778902454322) (lf 3288702989)) (node (lf 42336231399437) (lf 7527046293573482151976) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441600868428) (lf 127552006717476) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3195187) (lf 1062960569982205964) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13624270987) (lf 3178857) (lf 82465922514966) (lf 13624270987)) (node (lf 30239992635415) (lf 1144014371850010678) (lf 8781695129655400267858) (lf 30239992635415)) (node (lf 14564368595) (lf 6863008549512073887796) (lf 14564368595) (lf 14564368595)) (node (lf 136905775308983) (lf 1107996569813041226) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100615985504407) (lf 734172510832263184) (lf 3355754532) (lf 100615985504407)) (node (lf 16980091061) (lf 1144034160575987779) (lf 16980091061) (lf 16980091061)) (node (lf 9150562459341049888920) (lf 9372062992111659581512) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139104664527037) (lf 945830694041714696) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319071) (lf 918823944650850332) (lf 127550328553510) (lf 1319071)) (node (lf 11953868503918762827842) (lf 7896026202248525037592) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 761945) (lf 141303082745868) (lf 761945) (lf 761945)) (node (lf 3408145) (lf 1098960780235292684) (lf 3408145) (lf 3408145))) (node (node (lf 1433647) (lf 900827139401121836) (lf 1108000964973576242) (lf 1433647)) (node (lf 129757137707210) (lf 8043681228427855724584) (lf 129757137707210) (lf 129757137707210)) (node (lf 201218144985134) (lf 111061479538726) (lf 201218144985134) (lf 201218144985134)) (node (lf 3375425) (lf 675618013994729486) (lf 3375425) (lf 3375425)))) (node (node (node (lf 25840603766799) (lf 3457393) (lf 945838390623125526) (lf 25840603766799)) (node (lf 3825655861) (lf 918844288233209928) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 9372026952319524274228) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554793) (lf 1157559260491448428) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14563877015) (lf 954852740864573456) (lf 129749620244516) (lf 14563877015)) (node (lf 12819325111) (lf 5756068777307456864272) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356811) (lf 9372026973210245202010) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578824415) (lf 1107960283042988040) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 161631833489447) (lf 819744752982736926) (lf 1044943972181000230) (lf 161631833489447)) (node (lf 99135754527527676485877828) (lf 8855148809891132719132) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105561) (lf 1157559254183215118) (lf 2105561) (lf 2105561)) (node (lf 3391773) (lf 108856349081612) (lf 3391773) (lf 3391773))) (node (node (lf 1450033) (lf 819750800632234030) (lf 1126008766681628740) (lf 1450033)) (node (lf 16040648847) (lf 9372062974519473537064) (lf 16040648847) (lf 16040648847)) (node (lf 132507192107185) (lf 17247535154) (lf 132507192107185) (lf 132507192107185)) (node (lf 3293511) (lf 1098956382188896270) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 2483101701) (lf 3293523) (lf 1107963581577969678) (lf 2483101701)) (node (lf 16174686353) (lf 837768497676632116) (lf 1108015258624950340) (lf 16174686353)) (node (lf 16174948557) (lf 7527172396562072010796) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 115454224400417) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849072136) (lf 3187075) (lf 1107967979624628246) (lf 82209907429036952849072136)) (node (lf 9150418326558640242840) (lf 1117004868713644108) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804116066455) (lf 9372026953419035902006) (lf 135804116066455) (lf 135804116066455)) (node (lf 1702428837122097210) (lf 5534662808028219293704) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 119859250970762) (lf 878294296514854936) (lf 1107994367903711268) (lf 119859250970762)) (node (lf 96718788214909369626001440) (lf 9372080975723843518480) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 1157536164036034568) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 8560199052099731406856) (lf 3187075) (lf 3187075))) (node (node (lf 1044936280432255112) (lf 878300894658461736) (lf 1108019656671526950) (lf 1044936280432255112)) (node (lf 12175256454401242972170) (lf 7527055295275178770462) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 132506789159081) (lf 10804936740) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260711) (lf 127550328700940) (lf 3260711) (lf 3260711)))) (node (node (node (lf 109961364504713) (lf 3408225) (lf 8707809036785230168078) (lf 109961364504713)) (node (lf 11363716799950966136882) (lf 900819991971561526) (lf 8707809069770579001418) (lf 11363716799950966136882)) (node (lf 981902380739748034) (lf 8043744281021662281772) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1135043461982617780) (lf 1157540566243360838) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14228553880) (lf 3441023) (lf 8781596017478249103382) (lf 14228553880)) (node (lf 4094074925) (lf 1117010366271782998) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 9298077857433082495048) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084845) (lf 7748308125674411048968) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550765582) (lf 1134996726496591896) (lf 1071984262045827108) (lf 86441664369572614550765582)) (node (lf 9445588753034933305504) (lf 6715389545532692463640) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523603999) (lf 2550407180) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 1044913185854963724) (lf 3178761) (lf 3178761))) (node (node (lf 7315234853) (lf 1116985077504344104) (lf 1107994367903711282) (lf 7315234853)) (node (lf 44535388872717) (lf 7527082322370501181480) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 141303619682340) (lf 139104396091597) (lf 139104396091597)) (node (lf 3326259) (lf 1062964968028782604) (lf 3326259) (lf 3326259)))) (node (node (node (lf 42334217674763) (lf 3244397) (lf 909809593067274262) (lf 42334217674763)) (node (lf 65425170161703) (lf 900827140340645946) (lf 9003074085033454960744) (lf 65425170161703)) (node (lf 16443449557) (lf 7379535397975390371892) (lf 16443449557) (lf 16443449557)) (node (lf 1144050661371822262) (lf 1044950569250865185) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 100066162573463) (lf 774708755769425936) (lf 115454224154660) (lf 100066162573463)) (node (lf 9298010295745849426076) (lf 1135039055815114819) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072694859) (lf 8855419052257054507084) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872510601273245884) (lf 1098953083654012936) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 29140078370853) (lf 1080953531236483100) (lf 135247849472038) (lf 29140078370853)) (node (lf 1630279) (lf 9371783742546483036184) (lf 1630279) (lf 1630279)) (node (lf 663585) (lf 141304022384652) (lf 663585) (lf 663585)) (node (lf 3522833) (lf 4563697676) (lf 3522833) (lf 3522833))) (node (node (lf 3154436111) (lf 954870334929666092) (lf 1126029657402867762) (lf 3154436111)) (node (lf 14027415695) (lf 8043699242826365239336) (lf 14027415695) (lf 14027415695)) (node (lf 16175194287) (lf 127552006717478) (lf 16175194287) (lf 16175194287)) (node (lf 3506497) (lf 8707538820807587446798) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1215997189231337482) (lf 3178869) (lf 1098960780235423766) (lf 1215997189231337482)) (node (lf 3825639465) (lf 963880284506996808) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 7822257256844736544822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456441) (lf 1157560360137310318) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563877001) (lf 981874338628845584) (lf 137447141163044) (lf 14563877001)) (node (lf 12819292335) (lf 9371648630159615164432) (lf 12819292335) (lf 12819292335)) (node (lf 14698569931) (lf 9372063014101892137072) (lf 14698569931) (lf 14698569931)) (node (lf 140204310388927) (lf 909801896485994504) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31338833174565) (lf 900827138461597726) (lf 1107994367903711270) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 9371765730346996776988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9445732885817342951584) (lf 82465788272662) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522845) (lf 129749620146188) (lf 3522845) (lf 3522845))) (node (node (lf 7583703087) (lf 900827139535339566) (lf 1071967769371164740) (lf 7583703087)) (node (lf 1071971074081079438) (lf 7379508371979579588652) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057856721) (lf 141301337702450) (lf 132507057856721) (lf 132507057856721)) (node (lf 3457353) (lf 78069889286158) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 4630814725) (lf 3424597) (lf 1044913185855406094) (lf 4630814725)) (node (lf 168228903354419) (lf 918841538447507508) (lf 1126030756914511940) (lf 168228903354419)) (node (lf 16174948497) (lf 9371846803936382615596) (lf 16174948497) (lf 16174948497)) (node (lf 1675405039931916340) (lf 141302814277700) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 114910844559497) (lf 3309947) (lf 8560181045397803286550) (lf 114910844559497)) (node (lf 4228341811) (lf 1144026463994478659) (lf 4228341811) (lf 4228341811)) (node (lf 9076770979996205891734) (lf 9150485882748046737466) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204713140411) (lf 639585918440816648) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10478164998020239958028) (lf 878297595049787416) (lf 1062960569982205988) (lf 10478164998020239958028)) (node (lf 1564833) (lf 6862891440528599253016) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 1157552656710696968) (lf 16980353237) (lf 16980353237)) (node (lf 3252619) (lf 8781695088973470040072) (lf 3252619) (lf 3252619))) (node (node (lf 3959808011) (lf 878304193193394216) (lf 115454224400434) (lf 3959808011)) (node (lf 14698520779) (lf 7379517371482252951582) (lf 14698520779) (lf 14698520779)) (node (lf 131957033337000) (lf 10805084196) (lf 131957033337000) (lf 131957033337000)) (node (lf 3522857) (lf 135247849619468) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1138699) (lf 3514795) (lf 8707908115977032499214) (lf 1138699)) (node (lf 134153036562613) (lf 954863182198366262) (lf 9224317903835385970762) (lf 134153036562613)) (node (lf 1744981) (lf 9150666019036560490540) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 1157559257941311558) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 30238650343447) (lf 89620667195420) (lf 8781713111068560949270) (lf 30238650343447)) (node (lf 8389107757) (lf 1144031961552699459) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 9371900862525073948744) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 9002686722688942260232) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12819095695) (lf 878288799225069596) (lf 1108015258624950308) (lf 12819095695)) (node (lf 614467) (lf 6715425574329711493144) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 8657453068) (lf 1827031) (lf 1827031)) (node (lf 3293453) (lf 1125977980355592204) (lf 3293453) (lf 3293453))) (node (node (lf 33538124849165) (lf 1144006672785104936) (lf 1071967769371164722) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 7379517376979811090472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 138554573168844) (lf 137449758998564) (lf 138554573168844) (lf 138554573168844)) (node (lf 3424567) (lf 1071986461069115404) (lf 3424567) (lf 3424567)))) (node (node (node (lf 42334217707533) (lf 3211631) (lf 1071939182068531222) (lf 42334217707533)) (node (lf 135802505322647) (lf 981886984287633466) (lf 9224471044914414518380) (lf 135802505322647)) (node (lf 48934106587207) (lf 7896107282434980642868) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 1157559258746617938) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 819744752043212816) (lf 134148203528228) (lf 1253401)) (node (lf 4228341791) (lf 1144046259834699888) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844703002698) (lf 9372081008709192351820) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 115457138711704186634747998) (lf 74771354402824) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10773132750418941878276) (lf 1144003926019784732) (lf 127550328700966) (lf 10773132750418941878276)) (node (lf 14430052551) (lf 9372026936926361485336) (lf 14430052551) (lf 14430052551)) (node (lf 1827025) (lf 88520215805966) (lf 1827025) (lf 1827025)) (node (lf 3326231) (lf 127550328438796) (lf 3326231) (lf 3326231))) (node (node (lf 7449468943) (lf 1080958479508570156) (lf 1126035154961088562) (lf 7449468943)) (node (lf 14966939847) (lf 9371900844932887904296) (lf 14966939847) (lf 14966939847)) (node (lf 62129856946281) (lf 141303082745894) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195205) (lf 78068681310222) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10671497359) (lf 3211639) (lf 891795194289471510) (lf 10671497359)) (node (lf 8120639529) (lf 1117002669690388552) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748119) (lf 7822320307239519846454) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641107641) (lf 1157560360539963508) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550660253) (lf 1116982327450206224) (lf 127550328700964) (lf 12550660253)) (node (lf 17114325167) (lf 6641539514444890226704) (lf 17114325167) (lf 17114325167)) (node (lf 1810525) (lf 141303082745889) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 1107960283043086344) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57728185999397) (lf 954870333990141982) (lf 1098989367538040870) (lf 57728185999397)) (node (lf 119310502125705) (lf 9298077833243826683932) (lf 119310502125705) (lf 119310502125705)) (node (lf 16241934498) (lf 909815645481811990) (lf 16241934498) (lf 16241934498)) (node (lf 3473695) (lf 137447141064716) (lf 3473695) (lf 3473695))) (node (node (lf 3288670225) (lf 963877534318641198) (lf 1044950569250865220) (lf 3288670225)) (node (lf 1712209) (lf 8855247897879028072492) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014928) (lf 141303216980018) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3195211) (lf 1044913185855160334) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3440973) (lf 78069889384462) (lf 548869)) (node (lf 11879702673) (lf 1116988376039227438) (lf 1126015363751493700) (lf 11879702673)) (node (lf 5436416017) (lf 7527091331768779194412) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 108856349327393) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 3375481) (lf 1098960780235522070) (lf 9346855575561)) (node (lf 16711622839) (lf 1144024269602144328) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068499) (lf 9371846809433940754486) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854496202495295672) (lf 74770146230280) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550660235) (lf 1144003925214478352) (lf 137447141310500) (lf 12550660235)) (node (lf 516145) (lf 6420241635954756255760) (lf 516145) (lf 516145)) (node (lf 6241820749) (lf 74775448043528) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 1062924286098440200) (lf 1056889) (lf 1056889))) (node (node (lf 89464347826477860678565896) (lf 1134996726899245086) (lf 1062977062656868390) (lf 89464347826477860678565896)) (node (lf 972891882211819656) (lf 6715371534432717832222) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66527500509225) (lf 1107967979624341526) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227941) (lf 127550328553484) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 1125977980356034574) (lf 40134926082057)) (node (lf 64325255864371) (lf 1080962877555081268) (lf 9076743949046417866822) (lf 64325255864371)) (node (lf 1522266157712302146) (lf 9150503889449974857772) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104933028021) (lf 141303619682372) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 936845490254913672) (lf 3441021) (lf 9224263832052555104278) (lf 936845490254913672)) (node (lf 16845889723) (lf 1117009263874179139) (lf 16845889723) (lf 16845889723)) (node (lf 5973401673) (lf 8043744288718243676218) (lf 5973401673) (lf 5973401673)) (node (lf 140204578660539) (lf 8781289765007005958152) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1302559) (lf 900809545872900120) (lf 1044950569250865188) (lf 1302559)) (node (lf 2105533) (lf 6641539518842936737816) (lf 2105533) (lf 2105533)) (node (lf 9298154428528259072156) (lf 78067540279308) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3326211) (lf 9224479997138087886856) (lf 3326211) (lf 3326211))) (node (node (lf 163831125229578) (lf 918841537642201128) (lf 135247849619506) (lf 163831125229578)) (node (lf 59928820162635) (lf 7896107270340352737310) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930605) (lf 115459526115364) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309867) (lf 1126008766681628684) (lf 3309867) (lf 3309867)))) (node (node (node (lf 5033287691) (lf 3260771) (lf 8781713106670514438158) (lf 5033287691)) (node (lf 65424767508519) (lf 1116992771199623222) (lf 9076870052035007725642) (lf 65424767508519)) (node (lf 12544308438262711230546) (lf 7896044228741662457902) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684415537855774774) (lf 1157554860163170378) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1252047979033067543) (lf 117658683621443) (lf 9224443976037650251798) (lf 1252047979033067543)) (node (lf 16980091067) (lf 1135026963804553306) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 9371909869724328706120) (lf 16711885001) (lf 16711885001)) (node (lf 139105067180253) (lf 74771354386440) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270365) (lf 819744752848519196) (lf 4563812390) (lf 270365)) (node (lf 46734412161093) (lf 7896017195049270280216) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 111061479538700) (lf 17114587295) (lf 17114587295)) (node (lf 3293455) (lf 909809593067159564) (lf 3293455) (lf 3293455))) (node (node (lf 129754989985965) (lf 819749701120606252) (lf 1062964968028782642) (lf 129754989985965)) (node (lf 120960239378634) (lf 7379535391378320605224) (lf 120960239378634) (lf 120960239378634)) (node (lf 1957999) (lf 4563714081) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 1108019656671526924) (lf 3506491) (lf 3506491)))) (node (node (node (lf 81000834017453136196747268) (lf 3342703) (lf 82467935797270) (lf 81000834017453136196747268)) (node (lf 1107989974287310998) (lf 1144016570873266234) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65427317907539) (lf 8043744285419708792884) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445950812216) (lf 1157560359734657128) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573028833030774792) (lf 918823943845543952) (lf 111055640870948) (lf 10330573028833030774792)) (node (lf 4228243487) (lf 1144052854756982908) (lf 4228243487) (lf 4228243487)) (node (lf 16846135515) (lf 9372026971011221946454) (lf 16846135515) (lf 16846135515)) (node (lf 140204578889967) (lf 1062924286098194440) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 30239724216359) (lf 783715955963707422) (lf 137447141310502) (lf 30239724216359)) (node (lf 44535120453641) (lf 6420178592157042720796) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105565) (lf 1157536164438687758) (lf 2105565) (lf 2105565)) (node (lf 3490073) (lf 137447141048332) (lf 3490073) (lf 3490073))) (node (node (lf 130854635831471) (lf 1144008871808360492) (lf 1071965570347876420) (lf 130854635831471)) (node (lf 16040681615) (lf 9371927866530652176424) (lf 16040681615) (lf 16040681615)) (node (lf 111225898279994892218925104) (lf 141303753916454) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3211591) (lf 1044913185855143950) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3195219) (lf 1044913185855258638) (lf 1597579)) (node (lf 16174686381) (lf 1144009973803499566) (lf 1126027458379579460) (lf 16174686381)) (node (lf 1974481) (lf 7379535393577343860780) (lf 1974481) (lf 1974481)) (node (lf 16846315731) (lf 111061479538756) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361898505) (lf 3473785) (lf 945838390623371286) (lf 44531361898505)) (node (lf 12416524441) (lf 981896882039767116) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164759) (lf 9371909859828724056118) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727731871803) (lf 1044909887320064008) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119857371906186) (lf 734173610880778264) (lf 1062958370958917668) (lf 119857371906186)) (node (lf 466993) (lf 7527109330774125920272) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 141296371531784) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 8560181037701221892104) (lf 2105593) (lf 2105593))) (node (node (lf 127555698294953) (lf 783718705078321192) (lf 1099008059235991590) (lf 127555698294953)) (node (lf 1044953874766045320) (lf 7822194193255813709854) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1621361843598065704) (lf 10804838436) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3162407) (lf 108856349327372) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261177481) (lf 3539291) (lf 8707773007988211138574) (lf 110512261177481)) (node (lf 64325524299813) (lf 1144013269854871604) (lf 9076861042636729712710) (lf 64325524299813)) (node (lf 133605361361107) (lf 9150539918246993887276) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863540) (lf 141304022384708) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14295670941) (lf 3359103) (lf 9224281846451064619030) (lf 14295670941)) (node (lf 4094124077) (lf 981902377450422358) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 9372026955618059157562) (lf 8120901717) (lf 8120901717)) (node (lf 1135045111048782010) (lf 675614715459846152) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10551960966121102950414) (lf 981874339165716504) (lf 1108000964973576228) (lf 10551960966121102950414)) (node (lf 1450145) (lf 7822176175558769311768) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 141297310679052) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 78068681129996) (lf 3482023) (lf 3482023))) (node (node (lf 7315267629) (lf 981877088682983464) (lf 1044943972181000242) (lf 7315267629)) (node (lf 59929625469003) (lf 7895981175048344272936) (lf 59929625469003) (lf 59929625469003)) (node (lf 1639378441600868396) (lf 141302814277668) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3227955) (lf 1098989367538040844) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1663115) (lf 3211625) (lf 82466727821334) (lf 1663115)) (node (lf 65424633258023) (lf 1144014369366499382) (lf 9224435001823744327762) (lf 65424633258023)) (node (lf 134705007206611) (lf 7379517383576880857140) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310421687) (lf 1157560357721391178) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171548823) (lf 734173610343907344) (lf 4563714084) (lf 118208171548823)) (node (lf 12684992669) (lf 1117024659922944112) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 9372081006510169096264) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 1044909887320260616) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319069) (lf 954852741669879836) (lf 129749620244518) (lf 1319069)) (node (lf 11953832472922519257092) (lf 8043600154838469885976) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 761889) (lf 141303619682316) (lf 761889) (lf 761889)) (node (lf 3440913) (lf 1107967979624251404) (lf 3440913) (lf 3440913))) (node (node (lf 3288719399) (lf 918828892922937388) (lf 1126015363751493682) (lf 3288719399)) (node (lf 129757137731789) (lf 9371846801737359360040) (lf 129757137731789) (lf 129757137731789)) (node (lf 201219084509230) (lf 141300800765990) (lf 201219084509230) (lf 201219084509230)) (node (lf 3408193) (lf 7305586271203111387150) (lf 3408193) (lf 3408193)))) (node (node (node (lf 25840603750411) (lf 3482023) (lf 1044917583901671446) (lf 25840603750411)) (node (lf 3825655849) (lf 954873083104755784) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907527) (lf 9372080995515052818484) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775554777) (lf 1157560360003092588) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 119307280507017) (lf 954842291477438480) (lf 130849266090020) (lf 119307280507017)) (node (lf 12819325103) (lf 5829855753602429288464) (lf 12819325103) (lf 12819325103)) (node (lf 14967070923) (lf 9372063002007264231514) (lf 14967070923) (lf 14967070923)) (node (lf 140204578824383) (lf 1125974681820905480) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 161631833538599) (lf 837759151492251678) (lf 1062958370958917670) (lf 161631833538599)) (node (lf 99135164195684672269221896) (lf 6862963500321660567580) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1777825) (lf 1157560353694859278) (lf 1777825) (lf 1777825)) (node (lf 3440925) (lf 111055640772620) (lf 3440925) (lf 3440925))) (node (node (lf 3288719405) (lf 837765199141748782) (lf 945866977925742660) (lf 3288719405)) (node (lf 16040845455) (lf 9372080988917983051816) (lf 16040845455) (lf 16040845455)) (node (lf 132507192074449) (lf 111055640870945) (lf 132507192074449) (lf 132507192074449)) (node (lf 3342663) (lf 1107963581577854990) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 4630585349) (lf 3342675) (lf 891790796243107854) (lf 4630585349)) (node (lf 8855234388183685070992) (lf 900818892459933748) (lf 1126029657402867780) (lf 8855234388183685070992)) (node (lf 14027432081) (lf 7822320301741961707564) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 115459526115396) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849055752) (lf 3219847) (lf 1125982378402545686) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 1117004865827602499) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 9372062982216054931510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702429936633724986) (lf 639585916293333000) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1286173) (lf 774708756306296856) (lf 1126008766681628708) (lf 1286173)) (node (lf 1564861) (lf 5829873772398985314328) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 945844441561317384) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 8707773004689676255240) (lf 3195139) (lf 3195139))) (node (node (lf 3959808045) (lf 819747502097350696) (lf 1126035154961088550) (lf 3959808045)) (node (lf 1486229663507824650) (lf 7822203200455068467230) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 136904835670185) (lf 8657453092) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309863) (lf 129749620391948) (lf 3309863) (lf 3309863)))) (node (node (node (lf 109962438246537) (lf 3440993) (lf 8781596013080202592270) (lf 109962438246537)) (node (lf 11363716799950966136868) (lf 900827140072210486) (lf 8781596046065551425610) (lf 11363716799950966136868)) (node (lf 1089988771796639938) (lf 9150548925446248644652) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 2023543) (lf 1044943972181000225) (lf 2023543) (lf 2023543))) (node (node (lf 14228553884) (lf 3473791) (lf 9076743922658138800150) (lf 14228553884)) (node (lf 4094074909) (lf 1135024764781297750) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 8855392028460266979400) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419804) (lf 8559964864919107715080) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10671546511) (lf 1144003925751349272) (lf 1108013059601661988) (lf 10671546511)) (node (lf 1597507) (lf 7527046284777389129752) (lf 1597507) (lf 1597507)) (node (lf 14967070935) (lf 10804838412) (lf 14967070935) (lf 14967070935)) (node (lf 3293449) (lf 1062927584632881164) (lf 3293449) (lf 3293449))) (node (node (lf 4094009357) (lf 1116985074618228776) (lf 945866977925742642) (lf 4094009357)) (node (lf 59929625468997) (lf 8043591156435308150824) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091565) (lf 135247849357345) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375413) (lf 1126015363751493644) (lf 3375413) (lf 3375413)))) (node (node (node (lf 24740152582149) (lf 3309933) (lf 945838390623109142) (lf 24740152582149)) (node (lf 65424633159703) (lf 918836589504331834) (lf 9076861061328427384936) (lf 65424633159703)) (node (lf 16443482325) (lf 7896044232040197341236) (lf 16443482325) (lf 16443482325)) (node (lf 1117028513516011702) (lf 1157552661676752978) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 117658348617879) (lf 783715955024183312) (lf 127550328455204) (lf 117658348617879)) (node (lf 1564735) (lf 1135039060579942512) (lf 1564735) (lf 1564735)) (node (lf 12765570287955625001034) (lf 9150666036628746534988) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2089087) (lf 1107960283042971656) (lf 2089087) (lf 2089087))) (node (node (lf 24741763391493) (lf 1080971123422527516) (lf 108856349327398) (lf 24741763391493)) (node (lf 179225227747394) (lf 7822320290746845429784) (lf 179225227747394) (lf 179225227747394)) (node (lf 106390194915959185433296928) (lf 725162012908371982) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162391) (lf 108856349065228) (lf 3162391) (lf 3162391))) (node (node (lf 7449468967) (lf 963864889196724268) (lf 1108016358136594482) (lf 7449468967)) (node (lf 16040730823) (lf 9371864816135868874792) (lf 16040730823) (lf 16040730823)) (node (lf 17114718383) (lf 141302814277670) (lf 17114718383) (lf 17114718383)) (node (lf 3522881) (lf 8781325797102559870990) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1215997190170861578) (lf 3277173) (lf 1107967979624382486) (lf 1215997190170861578)) (node (lf 3825639449) (lf 981894680869027912) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215052822) (lf 7896044233139708969014) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775325369) (lf 1157562559160598638) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14564139161) (lf 981863889644314640) (lf 108856349327396) (lf 14564139161)) (node (lf 12819292319) (lf 6198817656675055681552) (lf 12819292319) (lf 12819292319)) (node (lf 16846119123) (lf 9372081028500401651824) (lf 16846119123) (lf 16846119123)) (node (lf 140204310257855) (lf 945830694041829384) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 22542605918217) (lf 918823944785068062) (lf 1126008766681628710) (lf 22542605918217)) (node (lf 128107132035271) (lf 7527109337371195686940) (lf 128107132035271) (lf 128107132035271)) (node (lf 2900034) (lf 88520752660502) (lf 2900034) (lf 2900034)) (node (lf 3359007) (lf 130849265991692) (lf 3359007) (lf 3359007))) (node (node (lf 3288703017) (lf 918829992434565166) (lf 1098989367538040900) (lf 3288703017)) (node (lf 1071978771065159822) (lf 7527082324569524437036) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057856689) (lf 141302814277682) (lf 132507057856689) (lf 132507057856689)) (node (lf 3490121) (lf 891790796242862094) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1122313) (lf 3473749) (lf 1062927584633323534) (lf 1122313)) (node (lf 168229171789875) (lf 954862087988478004) (lf 1126035154961088580) (lf 168229171789875)) (node (lf 1728595) (lf 7822338316140471222316) (lf 1728595) (lf 1728595)) (node (lf 1675407238955171892) (lf 129753177489476) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 792721505079378056) (lf 3342715) (lf 8707754997987748134934) (lf 792721505079378056)) (node (lf 67624193450035) (lf 963886879429279828) (lf 67624193450035) (lf 67624193450035)) (node (lf 9076798002144061472918) (lf 9371846811632964010042) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067229403) (lf 7305550239107557474312) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 10478164998020239958028) (lf 810737553325326360) (lf 1071967769371164708) (lf 10478164998020239958028)) (node (lf 2105535) (lf 7526974227183351070744) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 1157554855733985288) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 9003056017858387312648) (lf 3260675) (lf 3260675))) (node (node (lf 1342104577880981514) (lf 900812295390167080) (lf 127550328700978) (lf 1342104577880981514)) (node (lf 13758980235) (lf 7379535385880762466334) (lf 13758980235) (lf 13758980235)) (node (lf 136355079848104) (lf 141300532297764) (lf 136355079848104) (lf 136355079848104)) (node (lf 3162411) (lf 137447141310476) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006739467) (lf 3539297) (lf 8781695092272004923406) (lf 1006739467)) (node (lf 1499191) (lf 963870386754863158) (lf 8707908148962381332554) (lf 1499191)) (node (lf 48933972369477) (lf 9372026947921477763116) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826975031351) (lf 1157560357452955718) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836387863) (lf 94568939282476) (lf 9076861016248450646038) (lf 47830836387863)) (node (lf 8389107741) (lf 1144031966183538774) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 8043744296414825070664) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792886373586534460) (lf 9076473698983914684424) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14966579343) (lf 756694358065217564) (lf 1126029657402867748) (lf 14966579343)) (node (lf 680003) (lf 6862999526919656341528) (lf 680003) (lf 680003)) (node (lf 17114587351) (lf 17247387660) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 82465788182540) (lf 3162383) (lf 3162383))) (node (node (lf 59926403915789) (lf 1144021519011135528) (lf 1098989367538040882) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 7896026211044618059816) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 138554573168812) (lf 141304022384676) (lf 138554573168812) (lf 138554573168812)) (node (lf 3506487) (lf 1099008059235991564) (lf 3506487) (lf 3506487)))) (node (node (node (lf 42333143932933) (lf 3244399) (lf 1098960780235407382) (lf 42333143932933)) (node (lf 104465954168982) (lf 1080966176089964602) (lf 9224480056511715786868) (lf 104465954168982)) (node (lf 65426915254355) (lf 9371846808334429126708) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440393833) (lf 1157560358258262098) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 48929945346057) (lf 837759150552727568) (lf 135247849373732) (lf 48929945346057)) (node (lf 8523341883) (lf 1135043456478969976) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 9372026969911710318676) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711704186634747966) (lf 891787497707978760) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1315079681447624741) (lf 756694358199435294) (lf 129749620391974) (lf 1315079681447624741)) (node (lf 117661167575234) (lf 9372062965723380514840) (lf 117661167575234) (lf 117661167575234)) (node (lf 2105567) (lf 88520215904270) (lf 2105567) (lf 2105567)) (node (lf 3375385) (lf 129749620129804) (lf 3375385) (lf 3375385))) (node (node (lf 61026049777679) (lf 1116987276527599660) (lf 909835981346619460) (lf 61026049777679)) (node (lf 16040681671) (lf 8043744278822639026216) (lf 16040681671) (lf 16040681671)) (node (lf 111225898279995991999184976) (lf 130849265991713) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3227973) (lf 78069889269774) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11745239183) (lf 3228023) (lf 909809593067388950) (lf 11745239183)) (node (lf 8120639513) (lf 1117002666804314179) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 7896107283534492270646) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360920) (lf 1157562559563251828) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698143901) (lf 1116971880478695440) (lf 129749620391972) (lf 14698143901)) (node (lf 17114325151) (lf 6862900443329807499280) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 141296371073032) (lf 6241869909) (lf 6241869909)) (node (lf 9445881518900173848766) (lf 1125974681821003784) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 57727112224777) (lf 963859941058854942) (lf 1126010965704917030) (lf 57727112224777)) (node (lf 128106595147913) (lf 9298113862040845713436) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1044917583901630486) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 4563812364) (lf 3490079) (lf 3490079))) (node (node (lf 7583703081) (lf 981880387217866798) (lf 1062964968028782660) (lf 7583703081)) (node (lf 5436448841) (lf 9150395803058917769260) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107209818288) (lf 141303619682354) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3244363) (lf 1062927584633077774) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548875) (lf 3457357) (lf 891790796242960398) (lf 548875)) (node (lf 16174686383) (lf 1116988373153112110) (lf 1062977062656868420) (lf 16174686383)) (node (lf 7583965201) (lf 7822239236948668891180) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 108860308766788) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854093) (lf 3408249) (lf 1107967979624480790) (lf 26939175854093)) (node (lf 12416622761) (lf 954875282128011340) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631447) (lf 9371864823832450269238) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056315) (lf 74771354189832) (lf 2056315) (lf 2056315))) (node (node (lf 14698143883) (lf 1143993478645571600) (lf 909835981346619428) (lf 14698143883)) (node (lf 499769) (lf 7527046280379342618640) (lf 499769) (lf 499769)) (node (lf 8389369941) (lf 88519813251080) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 1071931485487398920) (lf 1056881) (lf 1056881))) (node (node (lf 128104984289417) (lf 1144003926154002462) (lf 1071984262045827110) (lf 128104984289417)) (node (lf 1044949476249747592) (lf 7895963155152276619294) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1621361844068098120) (lf 1107967980363235350) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3260709) (lf 129749620244492) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205152083120300036) (lf 3359067) (lf 7453376396575170412558) (lf 9740205152083120300036)) (node (lf 33538661834789) (lf 1116991674574110772) (lf 8707908146763358076998) (lf 33538661834789)) (node (lf 1522266157846519874) (lf 9371864818334892130348) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641074869) (lf 135247849619489) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12147990681) (lf 3473789) (lf 7748542320551616135190) (lf 12147990681)) (node (lf 137451705696443) (lf 1135023665269669972) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901719) (lf 9371909862027747311674) (lf 8120901719) (lf 8120901719)) (node (lf 1144052860663513306) (lf 675614713312362504) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 34636696838159) (lf 918823944382414872) (lf 1062964968028782628) (lf 34636696838159)) (node (lf 1515697) (lf 6862900447727854010392) (lf 1515697) (lf 1515697)) (node (lf 1826911) (lf 88520215609356) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 675618010907656204) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 954855490918711336) (lf 137447141310514) (lf 1417261)) (node (lf 51132458688581) (lf 9372026940224896368670) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722466349) (lf 141301337702436) (lf 62129722466349) (lf 62129722466349)) (node (lf 3326251) (lf 945866977925742604) (lf 3326251) (lf 3326251)))) (node (node (node (lf 614411) (lf 3309923) (lf 9224434964440348983310) (lf 614411)) (node (lf 34638307680295) (lf 1135007172595253302) (lf 9076897073632771997770) (lf 34638307680295)) (node (lf 12544308438262711230532) (lf 9372026949020989390894) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204444672215) (lf 1157555959674814538) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10256777044239291973655) (lf 734170311808974864) (lf 9076897045045469675542) (lf 10256777044239291973655)) (node (lf 12685058221) (lf 1135026961187029059) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 9298239987019668127816) (lf 14564270233) (lf 14564270233)) (node (lf 139105067180221) (lf 891787497707962376) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270361) (lf 837759151358033948) (lf 108856349179942) (lf 270361)) (node (lf 42336097181701) (lf 9371756720948718764056) (lf 42336097181701) (lf 42336097181701)) (node (lf 778333) (lf 141300800765964) (lf 778333) (lf 778333)) (node (lf 3326223) (lf 1044917583901540364) (lf 3326223) (lf 3326223))) (node (node (lf 15839232173) (lf 837764099630121004) (lf 1071972167417741362) (lf 15839232173)) (node (lf 129756332400842) (lf 7822320299542938452008) (lf 129756332400842) (lf 129756332400842)) (node (lf 69826572574767) (lf 10805084198) (lf 69826572574767) (lf 69826572574767)) (node (lf 3522875) (lf 675618011847245838) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171471) (lf 3408241) (lf 891795194289373206) (lf 1171471)) (node (lf 135252682399894) (lf 1144016568389754938) (lf 135252682399894) (lf 135252682399894)) (node (lf 65426781003847) (lf 9371909858729212428340) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445145505848) (lf 1157562558757945448) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268893321) (lf 918813493921603600) (lf 115454224252964) (lf 10268893321)) (node (lf 8523341871) (lf 1144052852273938499) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066955) (lf 9372081014206750490710) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889951) (lf 1071931485487153160) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1324087980348211239) (lf 810737553727979550) (lf 909835981346619430) (lf 1324087980348211239)) (node (lf 57729259986953) (lf 7379409283991684235292) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810593) (lf 1157540562485264398) (lf 1810593) (lf 1810593)) (node (lf 3522841) (lf 3355754508) (lf 3522841) (lf 3522841))) (node (node (lf 130853696299150) (lf 1144021519279570988) (lf 1098987168514752580) (lf 130853696299150)) (node (lf 16040845511) (lf 9298239969427482083368) (lf 16040845511) (lf 16040845511)) (node (lf 132507192107241) (lf 141304022384678) (lf 132507192107241) (lf 132507192107241)) (node (lf 3227975) (lf 1062927584633061390) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 13020446858) (lf 3227987) (lf 1062927584633176078) (lf 13020446858)) (node (lf 11879653521) (lf 1144009971319988270) (lf 1071986461069115460) (lf 11879653521)) (node (lf 1712273) (lf 7527109346167288709164) (lf 1712273) (lf 1712273)) (node (lf 2007157) (lf 111059332055108) (lf 2007157) (lf 2007157))) (node (node (lf 82208726765350394861289480) (lf 3506553) (lf 1044917583901917206) (lf 82208726765350394861289480)) (node (lf 16711622825) (lf 1080976071694614604) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068487) (lf 9371927874227233570870) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 1062924286097981448) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 119859250970780) (lf 878288798956634136) (lf 1071965570347876388) (lf 119859250970780)) (node (lf 466977) (lf 7896044212248988041232) (lf 466977) (lf 466977)) (node (lf 8389369885) (lf 1157533965012746248) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 8707754990291166740488) (lf 2105585) (lf 2105585))) (node (node (lf 127555161366664) (lf 878297596123529256) (lf 1108015258624950310) (lf 127555161366664)) (node (lf 1663051) (lf 8855211861385427648542) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 17247289380) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211559) (lf 111055641018380) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 8781559984283183562766) (lf 110512261243017)) (node (lf 11363464596172608782372) (lf 1144021519816441908) (lf 9076870049835984470086) (lf 11363464596172608782372)) (node (lf 133605361377491) (lf 9298113870836938735660) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117027414004367540) (lf 1157536168196784198) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 12080873624) (lf 3383707) (lf 8560235088593331830806) (lf 12080873624)) (node (lf 4094124061) (lf 1080981569252753494) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 9372062984415078187066) (lf 5973385241) (lf 5973385241)) (node (lf 1144052310303523002) (lf 7305586267904576503816) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10551960982613844549654) (lf 1080953530968047640) (lf 1126015363751493668) (lf 10551960982613844549654)) (node (lf 2105521) (lf 7895963151853741735960) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 10804822028) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 78069889089548) (lf 3514795) (lf 3514795))) (node (node (lf 4094009381) (lf 1080956280485314600) (lf 1062958370958917682) (lf 4094009381)) (node (lf 59928551710733) (lf 7527055300772736909352) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639371844329504812) (lf 141303082745892) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3277107) (lf 1107996566926999564) (lf 3277107) (lf 3277107)))) (node (node (node (lf 15944059559947) (lf 3309929) (lf 82467935780886) (lf 15944059559947)) (node (lf 65424633258007) (lf 1144021519950659638) (lf 9076870056433054236754) (lf 65424633258007)) (node (lf 14832804051) (lf 7896026217641687826484) (lf 14832804051) (lf 14832804051)) (node (lf 140204310192311) (lf 1126010968322555978) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782161559) (lf 878288798419763216) (lf 108856349081636) (lf 118209782161559)) (node (lf 16980091053) (lf 1117024657037197379) (lf 16980091053) (lf 16980091053)) (node (lf 51133398278219) (lf 9298113888429124780108) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345000124) (lf 1062924286098178056) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319065) (lf 963859940924637212) (lf 130849266090022) (lf 1319065)) (node (lf 11953868501719538221060) (lf 9371765728147973521432) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 729169) (lf 141303753916428) (lf 729169) (lf 729169)) (node (lf 3457297) (lf 2550431756) (lf 3457297) (lf 3457297))) (node (node (lf 3288719375) (lf 918841537910636588) (lf 1062977062656868402) (lf 3288719375)) (node (lf 14027415751) (lf 7822338313941447966760) (lf 14027415751) (lf 14027415751)) (node (lf 17114734831) (lf 115459526115366) (lf 17114734831) (lf 17114734831)) (node (lf 3440961) (lf 7453160223793056235534) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9961448981879765196810) (lf 3506545) (lf 1062931982679588886) (lf 9961448981879765196810)) (node (lf 3825655833) (lf 954873085252239432) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 7379535399074901999670) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554745) (lf 1157562559026380908) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 119309428007063) (lf 963859940119330832) (lf 134148203626532) (lf 119309428007063)) (node (lf 12819325087) (lf 7526956208386795044880) (lf 12819325087) (lf 12819325087)) (node (lf 16846151899) (lf 9372081016405773746266) (lf 16846151899) (lf 16846151899)) (node (lf 140204578693311) (lf 74771354501128) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1384489) (lf 878304192522305566) (lf 1071965570347876390) (lf 1384489)) (node (lf 99135754491495030974873608) (lf 8855211860285916020764) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 2105553) (lf 1125988427059118094) (lf 2105553) (lf 2105553)) (node (lf 3473693) (lf 115454224154636) (lf 3473693) (lf 3473693))) (node (node (lf 3288719401) (lf 900815593925050414) (lf 1044946171204288580) (lf 3288719401)) (node (lf 1071978771065159878) (lf 7527055302971760164908) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507192074417) (lf 111061479538738) (lf 132507192074417) (lf 132507192074417)) (node (lf 3375433) (lf 1125977980355772430) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 2483134469) (lf 3375445) (lf 909805195021025294) (lf 2483134469)) (node (lf 32439284441139) (lf 900827139937992756) (lf 1099009158747635780) (lf 32439284441139)) (node (lf 16174948553) (lf 7896107278036934131756) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 115457378631748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059465) (lf 3244411) (lf 7453376400973216923670) (lf 114908697059465)) (node (lf 4094124083) (lf 1135019267223158860) (lf 4094124083) (lf 4094124083)) (node (lf 8191327264458147414166) (lf 9372080996614564446262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204713140467) (lf 639585916427550728) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1279072873855819788) (lf 878296495538143256) (lf 945866977925742628) (lf 1279072873855819788)) (node (lf 1564857) (lf 6346382606463792283672) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 1157540562082611208) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 8560235080896750436360) (lf 3219847) (lf 3219847))) (node (node (lf 3154485259) (lf 878301994170105896) (lf 108856349327410) (lf 3154485259)) (node (lf 12175256454401242972170) (lf 6715425577628246376478) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 136355549880520) (lf 17247387684) (lf 136355549880520) (lf 136355549880520)) (node (lf 3326247) (lf 130849266237452) (lf 3326247) (lf 3326247)))) (node (node (node (lf 109962438312073) (lf 3473761) (lf 9076743918260092289038) (lf 109962438312073)) (node (lf 16443187381) (lf 918834390481076278) (lf 9002956974950468698186) (lf 16443187381)) (node (lf 1089990970819895490) (lf 9371909854331165917228) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 69827109511255) (lf 1157552660871446598) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 116560313417880) (lf 3506559) (lf 8781695096670051434518) (lf 116560313417880)) (node (lf 8389107765) (lf 1135024762163740739) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 9150539933640156676168) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658419772) (lf 8707538817509052563464) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12819095703) (lf 1143997876692082712) (lf 1071986461069115428) (lf 12819095703)) (node (lf 565315) (lf 7822194189957278826520) (lf 565315) (lf 565315)) (node (lf 1827035) (lf 17247289356) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 1071934784021839884) (lf 3178765) (lf 3178765))) (node (node (lf 7315365933) (lf 1134999476013858856) (lf 1044946171204288562) (lf 7315365933)) (node (lf 51132458639373) (lf 9371756729744811786280) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057627309) (lf 135248588226596) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391797) (lf 1062977062656868364) (lf 3391797) (lf 3391797)))) (node (node (node (lf 24740957921293) (lf 3342701) (lf 1044917583901655062) (lf 24740957921293)) (node (lf 93694038668630720082395158) (lf 954865386523361338) (lf 9076870068527682142312) (lf 93694038668630720082395158)) (node (lf 1098999269854716114) (lf 9297996781644673400884) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144050661371592886) (lf 1157554860700041298) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 117659959230615) (lf 783705504496336912) (lf 129749620146212) (lf 117659959230615)) (node (lf 4228341815) (lf 1144046257687216240) (lf 4228341815) (lf 4228341815)) (node (lf 12765696389844770185298) (lf 9372026965513663807564) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 69827243729007) (lf 1125974681820889096) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 29139809902597) (lf 1116982328255512604) (lf 111055641018406) (lf 29139809902597)) (node (lf 1468220762355195970) (lf 7896107267041817853976) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1827037) (lf 78067741761550) (lf 1827037) (lf 1827037)) (node (lf 3211543) (lf 111055640756236) (lf 3211543) (lf 3211543))) (node (node (lf 4228243471) (lf 981879287706239020) (lf 1108019656671526962) (lf 4228243471)) (node (lf 14027382927) (lf 7896161319033439420456) (lf 14027382927) (lf 14027382927)) (node (lf 139654084812974) (lf 129749620146209) (lf 139654084812974) (lf 139654084812974)) (node (lf 3547567) (lf 9076473702282449567758) (lf 3547567) (lf 3547567)))) (node (node (node (lf 87420906365067) (lf 3309941) (lf 1125982378402299926) (lf 87420906365067)) (node (lf 8120639541) (lf 1080973872671359048) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 8043618185729653817398) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238745) (lf 1108019656671526945) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7969822190145161576584) (lf 1080953530431176720) (lf 111055641018404) (lf 7969822190145161576584)) (node (lf 17114325175) (lf 6346391609265000529936) (lf 17114325175) (lf 17114325175)) (node (lf 16846119115) (lf 9372081032898448162936) (lf 16846119115) (lf 16846119115)) (node (lf 9445881521099734106334) (lf 1044909887320375304) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57727112241189) (lf 918841536971112478) (lf 945866977925742630) (lf 57727112241189)) (node (lf 114912455614601) (lf 9297996768450533867548) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990851) (lf 141297310810134) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 134148203528204) (lf 3408159) (lf 3408159))) (node (node (lf 3288702993) (lf 954858789453594670) (lf 1107996566926999620) (lf 3288702993)) (node (lf 1071978771065127054) (lf 7822230229749414133804) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057660081) (lf 129753177489458) (lf 132507057660081) (lf 132507057660081)) (node (lf 3539273) (lf 909805195020779534) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 22541666230281) (lf 3539285) (lf 1071934784022282254) (lf 22541666230281)) (node (lf 168229171806259) (lf 954870335466537012) (lf 9076707920249398837318) (lf 168229171806259)) (node (lf 50033618231379) (lf 7896125292435443646508) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028083) (lf 141303082745924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836693155233928) (lf 3375485) (lf 8781541974282720559126) (lf 936836693155233928)) (node (lf 8254873651) (lf 981901277938794580) (lf 8254873651) (lf 8254873651)) (node (lf 9076798001593970114710) (lf 7896125300132025040954) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067229371) (lf 7453124191697502322696) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1548445) (lf 819744752580083736) (lf 1098989367538040868) (lf 1548445)) (node (lf 1548473) (lf 6198817661073102192664) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 1157559253780561928) (lf 16980353229) (lf 16980353229)) (node (lf 3285391) (lf 9076842994153359736840) (lf 3285391) (lf 3285391))) (node (node (lf 163831125229612) (lf 900812289283219496) (lf 129749620391986) (lf 163831125229612)) (node (lf 981896882577490058) (lf 7527109338470707314718) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1117024664621220008) (lf 111061479538724) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3195179) (lf 909835981346619404) (lf 3195179) (lf 3195179)))) (node (node (node (lf 106507) (lf 3162467) (lf 9003056021156922195982) (lf 106507)) (node (lf 31339772796967) (lf 981884785264377910) (lf 9076843030437243453514) (lf 31339772796967)) (node (lf 51132995625029) (lf 9298276000423524368428) (lf 51132995625029) (lf 51132995625029)) (node (lf 1684415537923154006) (lf 1157562556476244038) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 47832447000599) (lf 95668450910254) (lf 9224434968838395494422) (lf 47832447000599)) (node (lf 12685107381) (lf 1080983764853276739) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 8855401035659521736776) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245805) (lf 9224047651573859532808) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627843072142) (lf 774708756574732316) (lf 1108016358136594468) (lf 8191210140627843072142)) (node (lf 1630403) (lf 7379508360984463310872) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 4563673100) (lf 14967038111) (lf 14967038111)) (node (lf 3211535) (lf 82465922400268) (lf 3211535) (lf 3211535))) (node (node (lf 12617908397) (lf 783720904101576748) (lf 1107996566926999602) (lf 12617908397)) (node (lf 130306155323595) (lf 8855256902879259574312) (lf 130306155323595) (lf 130306155323595)) (node (lf 131957301805228) (lf 3355754529) (lf 131957301805228) (lf 131957301805228)) (node (lf 3359035) (lf 1108015258624950284) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42334217674757) (lf 3260783) (lf 1107967979624366102) (lf 42334217674757)) (node (lf 135252682408119) (lf 1116994973108994106) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426915254343) (lf 7896125296833490157620) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440295513) (lf 1157562557281550418) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10330573015638421454856) (lf 900809545336029200) (lf 137447141064740) (lf 10330573015638421454856)) (node (lf 4228309039) (lf 1135043453861691459) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 9372081013107238862932) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634616894) (lf 909801896485896200) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1315075283132653572) (lf 774708756708950046) (lf 130849266237478) (lf 1315075283132653572)) (node (lf 1646665) (lf 9372080980121890029592) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 88520216051726) (lf 1826977) (lf 1826977)) (node (lf 3408153) (lf 130849265975308) (lf 3408153) (lf 3408153))) (node (node (lf 131403519221903) (lf 1135001675037114412) (lf 945864778902454340) (lf 131403519221903)) (node (lf 13624729743) (lf 8855401018067335692328) (lf 13624729743) (lf 13624729743)) (node (lf 111225898279995991999184944) (lf 130850541649958) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3293509) (lf 891790796242845710) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11745353871) (lf 3252619) (lf 945838390623223830) (lf 11745353871)) (node (lf 12416639157) (lf 1135017068199903304) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 8043681236124437119030) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812360888) (lf 1157562559697469558) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550643851) (lf 1134996725959720976) (lf 130849266237476) (lf 12550643851)) (node (lf 9371806279240076607646) (lf 7526983229984559317008) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869901) (lf 725157614459142152) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 909801896486141960) (lf 2105473) (lf 2105473))) (node (node (lf 57727649128457) (lf 981874339568369694) (lf 1062964968028782630) (lf 57727649128457)) (node (lf 128107132035209) (lf 9372026939125384740892) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 1157552657650221078) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 108856349179916) (lf 3522847) (lf 3522847))) (node (node (lf 7583703057) (lf 981880382318731310) (lf 1071972167417741380) (lf 7583703057)) (node (lf 7583965261) (lf 9297969755648862617644) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464106941382832) (lf 135247849472033) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3293515) (lf 1071934784022036494) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 141841429250052) (lf 3490125) (lf 909805195020877838) (lf 141841429250052)) (node (lf 11879686313) (lf 1135002774548742190) (lf 1071984262045827140) (lf 11879686313)) (node (lf 1712333) (lf 8043600165833586163756) (lf 1712333) (lf 1712333)) (node (lf 16846348531) (lf 141300532297796) (lf 16846348531) (lf 16846348531))) (node (node (lf 44531361898509) (lf 3424633) (lf 891795194289618966) (lf 44531361898509)) (node (lf 12416622745) (lf 963882481382768716) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164807) (lf 9371900852629469298742) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979483) (lf 909801896485683208) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14698373279) (lf 734172511369134104) (lf 945864778902454308) (lf 14698373279)) (node (lf 499761) (lf 7527055287578597376016) (lf 499761) (lf 499761)) (node (lf 6241820701) (lf 74775448141832) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 1107960283043233800) (lf 2105599) (lf 2105599))) (node (node (lf 128105521160329) (lf 1144001175226966046) (lf 1108013059601661990) (lf 128105521160329)) (node (lf 1044953874296258696) (lf 7379472335485979164702) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1621361844068098088) (lf 1157560354231730198) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3309861) (lf 135247849472012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92919001391241) (lf 3391835) (lf 9076689875064563744782) (lf 92919001391241)) (node (lf 64324987412517) (lf 1135006073083625524) (lf 8781695123058330501190) (lf 64324987412517)) (node (lf 120410953392339) (lf 7896161321232462676012) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 141303753916484) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295474329) (lf 3506557) (lf 8707773012386257649686) (lf 14295474329)) (node (lf 1548349) (lf 1144030864524427348) (lf 1548349) (lf 1548349)) (node (lf 5973401625) (lf 9371927876426256826426) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663513274) (lf 675614713446580232) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 52228882882575) (lf 954852741401444376) (lf 1071972167417741348) (lf 52228882882575)) (node (lf 1515681) (lf 7379409281792660979736) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 88520752545804) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 78067741605900) (lf 3416479) (lf 3416479))) (node (node (lf 3288703013) (lf 954870334661230632) (lf 909835981346619442) (lf 3288703013)) (node (lf 59928551710789) (lf 9372080983420424912926) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 127550328438817) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162419) (lf 1044946171204288524) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1171595) (lf 3342691) (lf 9076870019049658892302) (lf 1171595)) (node (lf 65425170161715) (lf 1135007169977540662) (lf 9224471026222716846154) (lf 65425170161715)) (node (lf 134704738771155) (lf 9372080992216517935150) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672183) (lf 1157559258209747018) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1252047979033116695) (lf 684626312694005776) (lf 9224480004834669281302) (lf 1252047979033116695)) (node (lf 12685058205) (lf 1144034163059310682) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 9372026963314640552008) (lf 16711884953) (lf 16711884953)) (node (lf 139104664527069) (lf 909801896485879816) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270353) (lf 900809546141335580) (lf 115454224252966) (lf 270353)) (node (lf 46734143692805) (lf 7822239225953552613400) (lf 46734143692805) (lf 46734143692805)) (node (lf 778329) (lf 129751030005772) (lf 778329) (lf 778329)) (node (lf 3375377) (lf 1062931982679457804) (lf 3375377) (lf 3375377))) (node (node (lf 129754989985965) (lf 900814494413422636) (lf 1098993765584617522) (lf 129754989985965)) (node (lf 1062970472298815690) (lf 7896107275837910876200) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 201219084517487) (lf 17247535142) (lf 201219084517487) (lf 201219084517487)) (node (lf 3350935) (lf 675618011981463566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 17043571204107) (lf 3441009) (lf 909809593067290646) (lf 17043571204107)) (node (lf 1515577) (lf 918844286085726280) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 9371927873127721943092) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955257345633878072) (lf 1157555961956515948) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12416393367) (lf 918841536031588368) (lf 127550328553508) (lf 12416393367)) (node (lf 8523341855) (lf 1144052856904466556) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356819) (lf 9298239996915272777818) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889919) (lf 1098953083654029320) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 161631296618535) (lf 878300893987373086) (lf 945864778902454310) (lf 161631296618535)) (node (lf 57729259970569) (lf 7526983236581629083676) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777873) (lf 1157554856136638478) (lf 1777873) (lf 1777873)) (node (lf 3375389) (lf 4563714060) (lf 3375389) (lf 3375389))) (node (node (lf 130854635823246) (lf 810743601377476654) (lf 1107994367903711300) (lf 130854635823246)) (node (lf 14966907023) (lf 9372026945722454507560) (lf 14966907023) (lf 14966907023)) (node (lf 132507192107217) (lf 10805084210) (lf 132507192107217) (lf 132507192107217)) (node (lf 3260743) (lf 1071934784022020110) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 872488965) (lf 3277139) (lf 1071934784022134798) (lf 872488965)) (node (lf 16174686377) (lf 819754099167117364) (lf 1099008059235991620) (lf 16174686377)) (node (lf 14027432137) (lf 9371783753541599313964) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 141300800766020) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072140) (lf 3539321) (lf 1071939182068793366) (lf 82209907429036952849072140)) (node (lf 16711622809) (lf 1080976068271767619) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 9150666024534118629430) (lf 135804653068439) (lf 135804653068439)) (node (lf 1702429936701104186) (lf 1107960283042775048) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 119859250954378) (lf 756694357796782104) (lf 1098987168514752548) (lf 119859250954378)) (node (lf 401441) (lf 9372026932528314974224) (lf 401441) (lf 401441)) (node (lf 14832853205) (lf 909815644542287880) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 7748542312855034740744) (lf 3162371) (lf 3162371))) (node (node (lf 127555698237576) (lf 810740302842593320) (lf 1099009158747635750) (lf 127555698237576)) (node (lf 50032947060747) (lf 7379481342685233922078) (lf 50032947060747) (lf 50032947060747)) (node (lf 136905372803241) (lf 3355738145) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227943) (lf 115454224400396) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92369178460297) (lf 3375457) (lf 9002920913168100835342) (lf 92369178460297)) (node (lf 93091568025198314593337380) (lf 837769597188259894) (lf 8560235117180634153034) (lf 93091568025198314593337380)) (node (lf 8929206034056162730178) (lf 9371900847131911159852) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135041812513849524) (lf 945864784204152902) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14228357272) (lf 3408255) (lf 8707809041183276679190) (lf 14228357272)) (node (lf 8389107771) (lf 1080981571400237142) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 8855355999663247949896) (lf 8120901705) (lf 8120901705)) (node (lf 2072701) (lf 7453160220494521352200) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613844549646) (lf 1116982327987077144) (lf 1062977062656868388) (lf 10551960982613844549646)) (node (lf 2105505) (lf 9371702677753190219800) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 17247272972) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 909805195020582924) (lf 3547567) (lf 3547567))) (node (node (lf 3020201997) (lf 1080956277062393896) (lf 1071965570347876402) (lf 3020201997)) (node (lf 59928820162629) (lf 7379508369780556333096) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639378441399271468) (lf 141303216980004) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3309875) (lf 1126010965704917004) (lf 3309875) (lf 3309875)))) (node (node (node (lf 42332338626571) (lf 3178861) (lf 891795194289356822) (lf 42332338626571)) (node (lf 34638307581975) (lf 900822190994817082) (lf 9224480037820018114642) (lf 34638307581975)) (node (lf 16443416787) (lf 9371765743541136310324) (lf 16443416787) (lf 16443416787)) (node (lf 1144050661371822294) (lf 1157562556744679498) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 118209782210711) (lf 756694357259911184) (lf 111055640772644) (lf 118209782210711)) (node (lf 16980091037) (lf 1135039058432458864) (lf 16980091037) (lf 16980091037)) (node (lf 52232909905995) (lf 8855401037858544992332) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445872513899808129212) (lf 1071931485487136776) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319057) (lf 981874339434151964) (lf 134148203626534) (lf 1319057)) (node (lf 11953868503918561476612) (lf 7896044216647034552344) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 729121) (lf 137449758998540) (lf 729121) (lf 729121)) (node (lf 3490065) (lf 3355738124) (lf 3490065) (lf 3490065))) (node (node (lf 4228243495) (lf 954857689941966892) (lf 1108013059601662002) (lf 4228243495)) (node (lf 16040730827) (lf 7896125290236420390952) (lf 16040730827) (lf 16040730827)) (node (lf 140203907735727) (lf 127550328455201) (lf 140203907735727) (lf 140203907735727)) (node (lf 3473729) (lf 7748308128972945932302) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1215988393138315274) (lf 3539313) (lf 1071939182068547606) (lf 1215988393138315274)) (node (lf 8120639543) (lf 963880282359513160) (lf 8120639543) (lf 8120639543)) (node (lf 103366625961301253300994070) (lf 7527109351664846848054) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775456473) (lf 1157559260625666158) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416393353) (lf 963877532305375248) (lf 135247849472036) (lf 12416393353)) (node (lf 17114325179) (lf 5829873768000938803216) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855819) (lf 9298276037806919712880) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204310388959) (lf 891787497708077064) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 26940786663461) (lf 900809546275553310) (lf 1098987168514752550) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 9297933718055750565916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1712289) (lf 1157562552718147598) (lf 1712289) (lf 1712289)) (node (lf 3490077) (lf 127550328455180) (lf 3490077) (lf 3490077))) (node (node (lf 3288719377) (lf 900815587818102830) (lf 1062960569982206020) (lf 3288719377)) (node (lf 999913480043151502) (lf 6862999537914772619308) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507191877809) (lf 111059332055090) (lf 132507191877809) (lf 132507191877809)) (node (lf 3424585) (lf 78068681326606) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 4630618117) (lf 3391829) (lf 945833992576860174) (lf 4630618117)) (node (lf 1378133375436881971) (lf 918833290969448500) (lf 1108016358136594500) (lf 1378133375436881971)) (node (lf 14027399313) (lf 8043681230626878980140) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768852) (lf 141301337702468) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 114910844559503) (lf 3277179) (lf 7748524306153106620438) (lf 114910844559503)) (node (lf 8254890043) (lf 1144026466477916236) (lf 8254890043) (lf 8254890043)) (node (lf 9076798002144061571222) (lf 7896107285733515526202) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204713140443) (lf 639585917232857096) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1279072875734892573) (lf 783715955561054232) (lf 1044946171204288548) (lf 1279072875734892573)) (node (lf 1564849) (lf 6420169582758764707864) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 1044909887320236040) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 8707908112678497615880) (lf 3227907) (lf 3227907))) (node (node (lf 3959791627) (lf 837761900606865448) (lf 111055641018418) (lf 3959791627)) (node (lf 1486237360089219082) (lf 7896017198347805163550) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 136355549880488) (lf 4563697697) (lf 136355549880488) (lf 136355549880488)) (node (lf 3424553) (lf 134148203773964) (lf 3424553) (lf 3424553)))) (node (node (node (lf 900812294652559497) (lf 3490145) (lf 9224317870850037137422) (lf 900812294652559497)) (node (lf 16443220149) (lf 954863187500105782) (lf 9076743951245441122378) (lf 16443220149)) (node (lf 1089990970954113218) (lf 9371927868729675431980) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 69827109511223) (lf 1157554859894734918) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1237015) (lf 3539327) (lf 9076843001849941131286) (lf 1237015)) (node (lf 4094009373) (lf 1144031964036055126) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 9298113886230101524552) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 8781325793804024987656) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14966579351) (lf 734173611149213724) (lf 1099008059235991588) (lf 14966579351)) (node (lf 581699) (lf 7895981166252251250712) (lf 581699) (lf 581699)) (node (lf 17114587355) (lf 10804936716) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 1098956382188716044) (lf 3244301) (lf 3244301))) (node (node (lf 7315234829) (lf 1144006675268616232) (lf 1062960569982206002) (lf 7315234829)) (node (lf 59928551661581) (lf 6863008542915004121128) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 141303753916452) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424565) (lf 1108013059601661964) (lf 3424565) (lf 3424565)))) (node (node (node (lf 42333143965709) (lf 3162479) (lf 1062931982679572502) (lf 42333143965709)) (node (lf 93696104730989123407855638) (lf 963872585778118714) (lf 9224444021117626990696) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 9371783757939645825076) (lf 1761367) (lf 1761367)) (node (lf 1144050111280234678) (lf 1157555960211685458) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 117659959279767) (lf 810737552788455440) (lf 130849265991716) (lf 117659959279767)) (node (lf 4228341807) (lf 1144046255204073539) (lf 4228341807) (lf 4228341807)) (node (lf 12765696389844770185290) (lf 9298276018015710412876) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 69827243728991) (lf 74770146443272) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 29140078338053) (lf 1134996726765027356) (lf 115454224400422) (lf 29140078338053)) (node (lf 179226167271490) (lf 8043681219631762702360) (lf 179226167271490) (lf 179226167271490)) (node (lf 1827033) (lf 88520215789582) (lf 1827033) (lf 1827033)) (node (lf 3277079) (lf 115454224138252) (lf 3277079) (lf 3277079))) (node (node (lf 7449600047) (lf 981879282807103532) (lf 1126034055449444402) (lf 7449600047)) (node (lf 16040730767) (lf 8043735271623384268840) (lf 16040730767) (lf 16040730767)) (node (lf 1974385) (lf 129751030005798) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 78067876003854) (lf 3178821) (lf 3178821)))) (node (node (node (lf 96217938927759) (lf 3162487) (lf 82467935895574) (lf 96217938927759)) (node (lf 3825541145) (lf 1080973869248479299) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415315) (lf 9371783759039157452854) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238713) (lf 1108019657409740916) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10671595659) (lf 1080943082922860560) (lf 115454224400420) (lf 10671595659)) (node (lf 12819226783) (lf 6420178585559972954128) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675210) (lf 141302814277665) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099733975230) (lf 1062924286098292744) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727112241161) (lf 954852741804097566) (lf 1062960569982205990) (lf 57727112241161)) (node (lf 128107668906183) (lf 7822338307344378200092) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990819) (lf 141297310908438) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 135247849373708) (lf 3440927) (lf 3440927))) (node (node (lf 7583703085) (lf 963865988708352046) (lf 1126010965704917060) (lf 7583703085)) (node (lf 1071978770662473870) (lf 7896017206044386557996) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132506789224625) (lf 141303082745906) (lf 132506789224625) (lf 132506789224625)) (node (lf 3162443) (lf 945833992576614414) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 40133852274697) (lf 3359063) (lf 1098956382189158414) (lf 40133852274697)) (node (lf 1482805) (lf 963869287243235380) (lf 8560235114981610897478) (lf 1482805)) (node (lf 12470404365078758056002) (lf 8043699245025388494892) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 134706483601589) (lf 141303216980036) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 936845490254913678) (lf 3391869) (lf 9002902903167637831702) (lf 936845490254913678)) (node (lf 11585104751533025091634) (lf 1080980469741125716) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1777753) (lf 9371864826031473524794) (lf 1777753) (lf 1777753)) (node (lf 139105067032763) (lf 8559928836122088685576) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1810589) (lf 837759151089598488) (lf 1107996566926999588) (lf 1810589)) (node (lf 1548465) (lf 6346391613663047041048) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 1157560353292206088) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 9224416946743304585224) (lf 3293443) (lf 3293443))) (node (node (lf 163830319906826) (lf 900827139132686376) (lf 130849266237490) (lf 163830319906826)) (node (lf 1679437) (lf 7822257243650597011486) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 141300800765988) (lf 1941613) (lf 1941613)) (node (lf 3244331) (lf 1062958370958917644) (lf 3244331) (lf 3244331)))) (node (node (node (lf 5033271307) (lf 3195235) (lf 9076842997451894620174) (lf 5033271307)) (node (lf 65424767508531) (lf 1080963977066709046) (lf 9003074068540780544074) (lf 65424767508531)) (node (lf 64327135158341) (lf 9372080991117006307372) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684415537923153974) (lf 1157540566511796298) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 47832447049751) (lf 98966985793588) (lf 9003083047152732979222) (lf 47832447049751)) (node (lf 12685107373) (lf 1117012565295038554) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 9150548940839411433544) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245789) (lf 74769341120520) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1318945) (lf 783715955829489692) (lf 1108019656671526948) (lf 1318945)) (node (lf 1663171) (lf 7527082313574408159256) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 10805084172) (lf 2089183) (lf 2089183)) (node (lf 3244303) (lf 82467935666188) (lf 3244303) (lf 3244303))) (node (node (lf 129754989985965) (lf 783720897659125804) (lf 1126010965704917042) (lf 129754989985965)) (node (lf 130306960629963) (lf 9150404808059149271080) (lf 130306960629963) (lf 130306960629963)) (node (lf 138554371571884) (lf 8657453094) (lf 138554371571884) (lf 138554371571884)) (node (lf 3391803) (lf 1126029657402867724) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42334217805837) (lf 3285391) (lf 1125982378402283542) (lf 42334217805837)) (node (lf 1107989974287310998) (lf 1135009371618508858) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426915254295) (lf 9371864822732938641460) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440295481) (lf 1157554862176436328) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330573028833030774806) (lf 900799095143686160) (lf 4563812388) (lf 10330573028833030774806)) (node (lf 4228309023) (lf 1144050655733727352) (lf 4228309023) (lf 4228309023)) (node (lf 14832853203) (lf 9150666042126304673878) (lf 14832853203) (lf 14832853203)) (node (lf 115457138711704186097745982) (lf 945830694041731080) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1315079681179164676) (lf 774706001822973982) (lf 134148203773990) (lf 1315079681179164676)) (node (lf 57729259987013) (lf 6198817663272125448220) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810649) (lf 1157533965415399438) (lf 1810649) (lf 1810649)) (node (lf 3424537) (lf 134148203511820) (lf 3424537) (lf 3424537))) (node (node (lf 131404458745999) (lf 1135001672419401772) (lf 1044943972181000260) (lf 131404458745999)) (node (lf 16040845515) (lf 9150548923247225389096) (lf 16040845515) (lf 16040845515)) (node (lf 111225898279995991998988336) (lf 141303619682342) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3342661) (lf 909805195020763150) (lf 3342661) (lf 3342661)))) (node (node (node (lf 783713206245908618) (lf 3277175) (lf 1062931982679687190) (lf 783713206245908618)) (node (lf 12416639145) (lf 1144024267454660680) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415255) (lf 8855337975369133785142) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812229816) (lf 74769206706184) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698127499) (lf 1134986279256612880) (lf 134148203773988) (lf 14698127499)) (node (lf 516157) (lf 7822131135164449013776) (lf 516157) (lf 516157)) (node (lf 8389369947) (lf 88519813136392) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 945830694041976840) (lf 1056895) (lf 1056895))) (node (node (lf 89464347826477860678582308) (lf 1080953531370700830) (lf 1071972167417741350) (lf 89464347826477860678582308)) (node (lf 128107668906121) (lf 9372080982320913285148) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 1157554856673509398) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 111055640870924) (lf 3178789) (lf 3178789))) (node (node (lf 11879702701) (lf 1080959579020197934) (lf 1098993765584617540) (lf 11879702701)) (node (lf 5436448785) (lf 9371756731943835041836) (lf 5436448785) (lf 5436448785)) (node (lf 9445818463007429755056) (lf 141303753916466) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3342667) (lf 1098956382188912654) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p39635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf405380a5190e313c28293bd856a1aea9ddc27b04ea2d340528c4ea7730aec28686670d764ede44293b59142227a9d9c0a916994ec62b6832f065a028a9d6c60f095614143338443269e221297cc7df0f12058294ec605253931de97c816898831e1c40bc82d0fb91ad638687090b761c1c3858c93192a2924526832906460c6c3db85790c164cd46278611275e4ec214dc7071492293414d86b50f6f18142bc46b585361c1c386870b19261c2464a8a49149a0ca42dd9335189e18442bc93ad0c164ebc63b429b85361ad23dac7b71112228a35ac7070e16324c3848c950ad2158c22a8c4085371c1c386859f1492293438485b9073e15e4383870b19261c34648857d190615fc5e0856d0af615a41c5802d169a12cc13d802b161207f40a3801b0c1a1c2464a86fd102e187c62782b501c61d743af87270e521ed444f87cd04621aec35a83110a1a13fc14d8b71191a040463b48178e0e1c2c64984b304f61c34648840503fa051c306857d0e12325452586fd190e1414071875d0ebe1d8c39387290e5a205c3a58833111a111422180930aa6198c00b834b08c6190c3eb889110ed4ec61528c76a75f39ec14e8dfa9bbf15cc3eb889110793106643860f188135a66a481af1b5931063838a49149a00346ef8707065a0c6c0238d6903c2074462053ad86460c6c30582a4a757399c0e98dd8a7530a7495f53a7808e04429d2c70d0e1216e29d1c2a502214e86212880f800e203c42f871aa73f0ea40d7808316091cc64488730a5db4b0c0b547958f2a4bb41aa539d84924ad29cdc04700194e66383853f0ae14e5e2c78682a72b1404293935496eb081c0c44b6b96d60abc1558b6e96d72dac15c8b74a7271294381826f05ba18e49c8c3110cca4e3e9ab87cca6ab4d5408d538d83a23d9a9c5c0fd00194d462a9935108894e2637f84fb0d1a4e162a993850db94e1e2a986e1270b4d14417538381fe00329b5c14b0a2a4daa9c0c7270f6a08ca9bfc2f126fb08040f0537b915622b444e5379897a02c29bbc14b05820ba4198537585e2096a9b9c32526e30c540f0536f8c0615e29b6c1ff03854dae29a85709a8334fc6a08330a6d3145c1e145ff8e1a17fa9b3c7cb062149ae2b9926b033d4d962ec85c8a6c70e641e35347a68e0c429b0c0f700194d7e19e800ca6bb181c3274b5b8dfe1c0c5ad535b8e5e20ea9acc6ff0e062fa29abc729110d4d562a98769114220c29a9c4fb0a4e4d4a116c2d504594d4e250841d0aa611049a8c831269f228440b48378e5a20dc2a9534da222119c895534b8aae0fba403c839100d4d26134863b06221b849a3c7c9268b22b4455534191261d52116c2a904d20854188934104594d0e45087b4a6831ed445087caa67f130c340533d840e0b140de4db99b7236ec198533b829a4c9c2b48330a67322243db53378c0e15e299ac2c504714cce14280aca6630b141038330a65702b499580b2a65f0a2c99547a190be1e82996c33f00194cae2609326a5230e4c94881a0a653053426280f4a64f053407a52dba5b61e32992c7fb10194c8e039873f0fc94c8693287f8a63f0cfc7c6531785764c5a98ec0730f1f1e3c39fc87d0e7d4c6e3718656a63322b43de46e18dfe1b8298bc7010a1a0c4408d87cb262b22843b453138e0a1784988c31110d221ac3e7530f8e021c142d5530d90fa2252985c8ad103d4c26408861b0e4221d2427c891109d4c1e9489292a60b4b0c0b35303907e15ca980c7910eaf217c3ab52ffa5ca0d4a3f4c82d0fd11c5e38b8006a5fb4a440d152fb808207440d152f9a54a1e2a66fc0e509351fae386870b19bd1e963f581a30e4b1c943d252f78f464bd600392f38e421c7a978c7250f294bbe3ca835725db1c943f547158e2a0cdc3f18356a5d70cec96f473d91261cf2974c33725114ad695a816aa567092c95992aaa5cf0cdc386870b0b2a165c1ae816d06a6059c972c7e9105a1e4a971c35f1c4d4b863018628991f1c3438585810b06323a66fc5810b06337a96fc357084a4b763f192db9126202a3fdc87d0ff54b661a792d78fae1c44387c70f000d4b5600c81608e331e7c0ae87190f054b4e19d843f25811e263928788a5a30cec21152cfa54a1e6a966d285101149fe003927f02c14b2e19d86110c1e086c95e8422a59320b440852c790be203a962c165258715cc3c68893107d4b06211871d901e1c7495452bf8676109410e92bd902220b43d752bb83b605aa95cc17502d14ade12592998ae64a6410e52b58f1a1c543d4821ca56705ac958d2650f514abe10c87a90e2a1e340b452ad8492361a955c24b04394aa64218572a54f1e9c952c8910efd4a8e95092990ae54a86113821a8e6b224439a528b86724a2a94fd2690ff54a763858709089e18a294dc57304364a66421929790be1eb21cac395000e1fec43e8716a52b49b40d05293867201141ca5289a5120e5a948c7a3251f20b43fe528d86720e9c945c395251349c43fd5287a4ee1fe23fbc7f7250b22443eb52838e161c1c243864ea503001c93fc77f11221c3a93ec1b11b5d49ee2b9835724f320fc93bc8930fc549d62b9926b034549ce43e879ea4e31c64937c8410ae549b62b9926b8f3e49a643e8840a4cf1e74932c8930f19498e19b83391c59107e19d841ea4c30cb418d81e0a4bf10040fd85810bc1497619683290315) (ReplayFast.packedGroup 6 0x198c07193d3911a4f4641c8762a79b07c42f153cb83224e929e4c0cd264d4ef630893bca7871cb40a2876301c54ee638687090b754e963868707274a15f49e853a58e1a1c1c9e58cc6a6c3386441752af8aa64ab63af888910651d3671a93a48e571cac3a6482b8e5e20aa94fc6bb114e1cb43b781169c6b15b42b1800d00960f0a70cc8ad0ee5377e03d85d49a771c34384832d0646346e0de85ba8e231c443bf4c938f5230fe449887882b30564384870b0e1a18a430085b919262aee38687090b7230fc66a415999aa1c3438487070ad2156c21c844f02b20ccc19e8ad915ce16e42d08e371caa37dc57884931cd6119455d4c3b8f6a005c6a44af18e161c2438386010c9e194431584570476087c21087dda57a08623dacddf06991c463888c908e431c2c3838af08e371c6c003461f8f6a08c20acc721089e056466a870d0e1230ec14d8d1b0aee180430f85b919261f7407280d126c202b23eec5690ab6125c3ee8de29a371c8461d8d1b0e161c1c3284d1b99aa4e9461f8c9298771c2c38383290636096c12e860115e31244327472199aa1c3438587090e0e15b42b4872107022bc430086510c56165c11d821f02da4e942a681c71bb24abc6fb4af182b2113c66a85690ab60ca418d849304ba0a6c44f8de30fba4e94649489f81ca03523eec70d0e161c1c9e4472182b24e94390844f19aa1c2c384862b0c021f7461f8e1d1c6e0d7c94f47218e1a1c2c1968329015200d4211c5950315056666a870d0e1205649dc8721113e16e42b4856d0706108c9dc832d065206449e6489f913e0d9c71a47dd8ab615a424987070846330c3ebce371caa1194735472182b24ee42b4856d07061c343858707065a0ca46858e071c320d946638cc90afe06445e544238e1a1c243838ccb0b42331a0acccd527a61c3438585970b2a0d749d2833d1a76056461f8e1c838f1c34384870718764ab46794159865a05b466a870b0e121c1c2b6832f084618ac31493c3043e10e405181c71b5a35240ac805f00b22bc2211c16d19aa180c211821f038e346c7368dad0026057c3bf87110f4e0a7410d44238c0a180c19a816d0e161c2431884390e42346c72a8e6d00260d343eb87111012108c26584d11c86012c1ce4721866a335438687090e0e0edc6978019069a1f74390878727aa057269dccd51bee34ec6f453d58b4a169c6794d3b876e34ea620c4d12751056619a801902b231041a64c939bee39ac194831b19254f4e66a93a5279e30fc9e641c7a7a616840e34c3f8e121c1c9e985a10b4a153461f53d38e1a1c243838cf30a9a30ea9e6c56d0ad20e2c386870b0e0e4f3472f8cf1198e4f462c18be6a79f0cb41948190a79b15b42b4838b0e161c1c72f8e1d1a360d9c66493cb8afe2f2a9e4d3c50b4233c49e3c63919c54f1638587090e0e33d431c8ce4a7871c2c38493bf8c564eee0558628a55b169461f41c78e121c1c3868cf30ada0cbc19683230146071c5888c3f00b216946a44c3b8e1a1c1c61d4e3586c238d26f1cdff255a378a61dc5a10b4e30ea9dcc70d0e1615b42b483830b294ece620815e99b31cbc3a84cd5865a1c1c9d2870919b21c3466a8323038e30942d18d68a76349e42b9529f8e1a1c2c2ca8e5e9a1b08cc9a1875c9927376412e824b0535324641e8572978315cc94f839296e331040ae4b098286143415d86bb114e1cb43b7811890d31cac4344a4d865a0c8c0de489f9a1a342c1af8d188f33222c35ac86b0fe11526397879885371c3438585490b2a1c1c3868c910e16324c2a48c830afa0a6c3848c950ada158c72f85a10d69221e386870b0b2915263838887190a152400d856d065e0cb4051889f16111526383870b19261c34648832d065215242bd857f17820644383870d19221c2c64985490afe2f040158b09110e321444fc7070e1a32443848c950b420a6c19683231a9201640e18c08910f1c1c14d8a49149a15b42b183c7009600322a4c7070e1232543868c910a92168c604829b0a9b0cb419181c68a930a6c383870b19261c346488709192a1bf468d854d113e219c394888716e21524643860f0956199a2a4c7070e16324c14d8d1b16e2397c1bd870d1922153444f88670e521e5c70e8e3706ba292c21c8549094a12cc5a6802d1782060c00c8355069a33e694287e096e309e413d8bc1005a2d322a4c29b1a361c1c3868c910a9a227c4338729110e1d7c67c870b19261c2464a86fd0cce19943088549189e03849d9489f85361c1c3868c910dfa15b42b185e307fa1ad61e58c848a9b07ec0fe8bc100562c222a4c0b70c660a6c38385690ab6397c1bd8e37093611b4645430b81c64ee43ae429b8536167c383870b19261c346488709192a1bf42b485630ab61ad418585490a9a129425584b31916321c5a684550c1a029c0548b710c560aec30086bb092e227c07287272762219458481fd0bc50c2e35a87090e0e1c2c6498c950ad2158c185860d0c1e115464353b98e4e1da408b430b8536167c383870b19261c346488709192a1bf42b6832f065a4eec5b8850d05764ee435d830b04f209ec44f8bc1169a1c9c43285e3080210146418b09005a028a9ddc70d0536167c383870b1926324437e93bb0cce2214443888d0e4e1ca4396889f10ce1d8c9df8b4d028a038c00d93b116124f060fe84050bc54efe3848707192a)) (q (ReplayFast.packedGroup 6 0x2ec3a6812d105738643ad481f896e14e42048570903316342c780328fe30d0c1fd83ba8f2b154c9b081308efb12a41a1836a822f050c15681168ec704b426a882b0ef91d3625380bb01bd046e0a380570a16046a394c143056e015408d46fd8e02141430a86ba865f18141a0844f08690a6e13d84b30aa64ab406f4263804e01fa0c8c1d31c8903d607a8047161d05660e79312824b1e540b440f58e121c1c07a8ae315ce311c3a68d6681eb2e9438487070e160cbc2b68569065a0ca4092815906f60284588819101ea098c06580c9192a19549e28d1f01063532131cba5024a05641bd832f0e0e1c242b6832d01422c4418d8be7174d064638387090ada0cb41978ba5024a05641bd80a116220ca45ae8191198e00740c48bea83231c24383870b19ea2d74259827b174a04940ac837b010a15b4196832f01422c4420281fd028e15ec1a886fd0ab6106c0c880b70912037c672875b0ec622b441c881f10da11bc2f085270b8633b427883f283231c1c3848ba5024a0ca418d835910321ca41318c9482b31c24383870b19ea02140ac857f24ba2faa0accba50e121c1c571870d0ada158c196832326be012c14d81bd0786170472f4125974a0d4438487070e1633d40428ccb080215f4257819106de1fc44358761110e33dc0928b5d04f6038a092c7070e12049463580850e1633d4665857d0322221c67b8d19080212bc5d2835106de1fbc44488330dfa0cbc2ad831b01ca02a4052813d1afa33745bf8ba7024e141c2a941258322021438487070e1633d4665857d110e346467b81591cc236ac20084af174a0d441b787f110d61d843f988390fa21bf4197856d0ab60cb418d82750456038c5ae80e5027a35f45d38125013e0c440fe8b1083231c243838ccb0e161c34197856d065a0ca400d80a1162200845f585950321336e9618168908f211c2b948198c122062663cd0b02b2347438487070ad2158c68a8455087e3372623c7090e0e2b8c5738c469957182494147518ea231a63ea87f4988f0a6c0064be780d207846234ba58e121c1c2ad8ae315ce15b4006804b07dd2df6436874f90721d3a5acc1fd080a023a40cc70b0e0e193a0acca4d10320562587c7090e0e2b8c573800c95b306c46d548198ada158c9dc83ca8e531c2438393c50e5233923e5c14504f612cc06f93d30ccd1dbe28682bb253d1da6453872f90721dba396c6010af11ca605e8d8684bf1cbc3be41c7a622178a07fcdd31cc6092c6f940858ac61c1c386808502b22b5456c856d001a012c69d83c6810b1c1c386808516fa071c56a870919e62b64006938b01fe32ac674868b0d5239ea0e3c7070e1a02145be870919e61c2c678860f0c224f62042c7090e0e1c34679870b19e215b4197832d06520c8c18d8085016e097c051933b161e2d643948cd500ae33ec00e8be702b2352c3088c69267a17040e38d488e5315b43b485630785097e38487070e1a33cc15d850d0e1633c400d825f16b212cc3e5430b82860c2a12fc7690e121c1c3868cf3057614340a186fd0ada158c196832327ae045c3b7872d114e1aec2cf825e8e4f1ca439347cb828609ec18547698e0e1c3402593de8e4f206422143018576143435b93b70cc50a6e2cf856d0ac60cb4191804b04bf070c1e381c719a9021604287270ed21c1c386870919e60aec286808b8286045a044c2bb0a1a021e0a1811a810b1c1c38681430e1633c43ae808516b212cc13d80de810b1c1c386808518d222143858cf10e120ca418d808727ae02a46c08cdb09560224137829b04be1804314408986524f5c6c0831b0e0e1c2c3868cf10dfa198c319825f05364a749e340878e0e1c342b6832f065a021c58780e50145021e383870b0e1a33c40448ce3094a20c43ba870919e614340a186fd0f960c04137829b019203945d2852f0aa604c4045808719f51f2e44287070e1a1c2c678808919c6129441887750e1233cc28681430dfa4f5c07286630c720a6c0648ba50a5e154c9f3812b011633ea044c7070e1a021463488850f961c2467982bb02861c2c67886fd0ada0cbc19680cb019a2e9414d826f05be0c449eb80e50152028c66d8b0f095607e43338be70af64f3a042c7cb0eea1d7438487070e1a33cc15d81430e1633c437e856d065e0cb4308827527ca2d649e58547094a12bc6718cc71a56032c0668ba505360b7c188813100ca027c5878085011134ae386870715aa2b6471a40858e1a1c1c2b48329060607e40428be7026200b45d280cb264d0226383870d0e1633c49e584af198e129467185470eba4f945ac82750f961dd43848cf30576050c37e8d2b019603345d2829b05be0c4409881f901122f9c0168cfaa7cf20c43ba87090e0e1c34679850d02861c2c67886fd0ada0cbc1968639053603245d2852f0aa604ac0328087013e2c3a9e5c7070e161c3467882750e1233cc30886fd110a199c3ae93e516b21c24383870d19e61c2c678861115aa2b649e58e359b0238d40ac53cb8af61c1c385870d19e20cb419480e5279615b42b4838aa7cb09d40a184b301bd4f1e383870b0e1a33c42b4855b1b0e125c9e353e38c0a18a29f0c31101c21f343afc8890ebd4f7e56a8ad900194f763e68310a71f4e3c18853db8ebe22243a553d999b602ac63453d78e121c1c3868cf30e1633c4307861119b602a463453d584f6) (q (ReplayFast.packedGroup 6 0x16bc3ea88a90d6d18fe19c8573108221f44288845105a20443fe883f112621e414981c9036201143aa846308ca116c234877f1b56132c2668e350da618fc381878d039a0e4c3dec3a3074e370c3cfc3110aa64d6c3e9478d9ffe180c35586af0b5e0e9c7f8477f9aea132c6f183e920c91c7e86a83390ae6211441687fd008a0e4c1d68f4c86d70dac38f91b3236a438c8db833b02ea06c42b9883f108a20f4449882d11221e34408877f257205740ad823b04a6004410f907b1de2039406a80b108ae10e4210471f84961c7c3cf8ccb246248bc0d8817525060594001878b99d21e2a3cfc71f0496332c88a471f84961c7c3cf9231245e06c40ba9271000631dc0ae479f84960cec2b992b7033235f238fc1d10392092c88d911522323f7c19d92b70ae60a4c0c9883f108a2104449882d10fa21e440888510e3e1d5632184250da6132c71a471f88ca0fa4882436b86721d541b591cd21d205d498283390ae62114416871f107e224c3c6804503a240340b4823b04a641fc19c800700223bdc072813301a10dae19c836b238243940ba81b10ae620f4448877f02ba00547c0436b808a0ce41b5879f036249aa3cfc0450672363c6c98573108221f43cf819f034606ac0da87bd04a2090c3e447bd86724bb21b5c0450672073c45581b10ae620fc4228841107a224c416887d11221e3442588790e3e20443cf877f03423604121816302ba056c00c801500223e0c154833906d61094267829f0f8a1ef43ea88ad116e1ecc118865b0b0e18f438286de86d7119422d86390b16161c200836b0fda43ae45687bd053d360695c8d81000d1f26188829f26321f226c0c0151f0522ae0e881cf03960ce487390eb1fb215cc422882d1022360494888ab0476094c8258133191e034425d853907d2124a455c3390ae6210443e879f107e224c43c8d931b1e190c320865f0cb622ac30190eca5230ce421248ab8da6011426584cf0d5a1b7c14988ab034222b40da8d878f920c426c0c46507d243823aac7551b02361a941c1752589360619c824b008a360293cc3110faa1f4a938c24b24d305d466d4d8784960ce489791251b0e4bb26d4c21d03461e863d087ac9b0f07447f2824b008a0ce42b992b7107e21141498893105a21e43fe885b0996378c82b84690c861904369865b0d5a180c89b475584960ce46c38da90ae620fc449878d0eaa449c95b816b05260ce42b9884110fa2144422882d0ffa20fc44988790392064c0e88fe124d2132c6f18e3520a61b4c321846d07d2441a934d293075a3d5a3aac3390ae620fc449878d04964adc3aa8fe9832605aa3aac339256e0a4c1258573108221f43cf8845105a1ff441f88930eaa361c022819f03a23fa47f3804710b6132c6f1905908d2031c09181109fd3011419c8573108221f43cf819f03a20724428883f112621e43c68dab099638d436986430c7e119432d81690afe16ac35786ab0c06443c1f48fe89c6b1aa435785ab0bae1752718d04f1bc704cc9d34dab86720e5e2b98845105a1ff402283969b53092c6c383390ae64adc41f884510860a5414c8893105a217c3c6871f0f5a08640b580450672072c0b48da71b5209c400383110f9a22243cb8183001e3d626c3c045067236062b98d7d907e21144218893105a217c3c6871f0f5a05a410c8155000d35d6022885b86720e5a1fbc33708ca35d21f8c57324d2216a0f3c3f70ab20fc20f2c1e5062e079a6bbc04325d1049619b81249aeb134496f4d67815604226a5c337276134ae36a88949a3f1b540424d1d8e121c1c27a8d198c0e1a9268ad2770f51342e98e816a99f7089c0ad4cf78476115c63547458f8e1d123a1c82d0e852fa600c8cc28fd71fac5f44cf5866e0cec7184cdd99ba37925dec65b0c811fae5de87ea99e71c2438384ef0d491f9e19b83570c821f9c43fc85f10fd225e42f8896977b18ec5de4cbf89ea1a925eece3d17ba39f25efd26d25f51fae38587eb197d2f762328e5c8fd71c2c5ee87eb17bd0d4e19b8352997f2f7465f857f178d330e38881608fcb0cdc1ab85c919da1f92660c6b10ae61a44986884098d70cdc6354cbb8e121c1c6618cbb0d0e3302678c33725fe05aa676c87d10b533a6448877f02b922563499271112933960b58ce3800e4bcc3c94cdd9c0209246c44cc98ae6001c979884497bb1c345ee4cbd88ce32025dfcbbf1aea378c1268dc097cb1c34385870917c92f765ee87eb19792fa63858707010a4e945f485811991332e19d92ec991f04cc06b4c81866e0d5c3f1c0070fc6224c3894c7f866e119438ec71d08492ef6386870b177a323c63f857f19012efe6f1824b04a635da5dec70d0e162ef45df857d17712fa63858707274a2fa2663c2492531172e36a85ca992b4bdc0d1485991262162635d2ef02d52f7e2be8bde97cb33bc5f28583198931a66ec8e6b049637da623c68d0d1603d2608c04517812fae022929097cf0eb40db930703412e9e2b9927906a52e966588c110b4632ba3b2c0e306de31a43b24b7f8e0a07ec2c085e290c317241c9928f10c12d7629b86fa8ee714ec24940ef81de02c21c3c419042202821c2c3850ace0e1a3a3c2cf0d9d04660978773115a1d1c3b3808f060e0462588c40f0a2215c22f0c7050bc12c3e20b809e95cf07c42ef46278c4e1464366488785761ae22a2c54b0a8a) (ReplayFast.packedGroup 6 0x5e4022833908ca116c23184cd219a15cc40b928f17d6454a266c45706b60d741bd8045067215cc9378c910fee205c947927310864a940d8930710b60e4c5f581a1033e4c3c0b0815d099a0e8c6e182a905ae07b4138879e8fef3afc86583a71ba21fdc1c953078032004476c52f38502034a0bcc5c30b3e4bcc0bc52ff82e64c12979c5c30b3e0e3420d92ef8c661a141b552e9808a06dc1d6877f8efe132c1c852df83a2067a96ec7c10dbd4b1607280348eff06842d782930efd4ab61d683a71f294a9e32d8618a2373ff488d47bb8f7615ca94fc43906aa4a4696e8420a507004c97a525fa5ea1ebc10c51cd826601fa8b5c8690bc13ff61508ffca237180c35686ab0dd61b041984ffd85460cc26eec4c70161376e44293b50d6d375e41a87a69bab1ec410c4dd1874e004c1a54d8188ca11a48274d7d836e3d4a665c17b198700440ae4beb874e00641a78b7f883a0e425aec01500323e423eec7dd08412d6630186bf0d552c3e10c8af1a54e0582573c01502b922b661f86408f8320dc45a471f836e0eb42d7417982f21c7a3dec3ab1e991eee96484208f5b1c4c93b83548cbf185410d43ab875a0e4a11fc3930fee0d220bcc23f02f2452a12ac33d0af105e611f8045067606c43de93030ae649bc6488c3f251e4b249398843254a067c0d0930f05ba05e48a4914d0526072434288ab04aa1b4c31e42558cb6197c12a865f02b607b421284cf07550956154829f0f824ce4118417988b611a423191490f5a216c1c9815b099a0e9c1d181791b8620dc3dd82548f7b06c411f804506764c0c2b9926f187e4b249398843033e06840e482930f7a1d548a648ab9c6a1f16265885a8f7b118c22d81b1008a0cec9379273033e068416b8843261e15cc94787ad198600648a143ab875615fc15785aa8f5b1a141548dbd10b60e4c26683a3053e1f142a9463fa51e216a11fc045067608fc8c4926f24e618fc3de833b19224a949379273008a22ac3d681a0915708540c981610032456a450c5df10d220c231fc33b25524a5c93792730ae64b249479303187e011494c821905260a6414a82270442462c301865d0c7e1ef60cf87ad835e3dc232ec643084a1b4c26586ac8c7f37546eb804508ca116c231916b07d2216c1c98ffb09fa073418888370742456a11fc045067606c4935863f047e091c0d8804506760724981857324de324461f928f259249cc42192a503424c3c1498215052a056c0b081ed00221eb43de84250996133c32e83ab0c79197698786850da61b7c71a88b71bb649e21d5d30f0afe19741d585ac8f7b116c23187bc8c7f06c4022833b0d0a18fc935411982860462449c2e126911d9625887648ec705043b1489182864d52444c1432729221e16d938890c30ce443043018e020c0214dc145053521f619d8af090f31c0c9ea487384fe4dd23b7c1430edd21c638093ac90d7050c98b485f8e0a2b9a428c33917d51f2e38187ca8efb0fec3be474d828a1d323f8c5030fe1212e380888690931c0c9de48398e0a4f32416c70b272d1fce14293308fab09fc12d4349866a0d221a7c335069d199e38186668ccb1c0c33246618e06198208ac14302291b7637f86dc8dbf1bfc36f46d98dfe1b6236dc6ff0db502360a3808c869b0cd41a6434b866a0d2a331c7030cc50d5619b83548127051c049408f828e023a2eec7050bb9176e38285da8bc71c142f140e3828a038a06ec14501b9037e0a280de81c3051407046b78e021ada35dc7010d751ace38086b28d731c0435c439386720e4a1c8c3390721177e38285de8f8b1f543e247718faa1dc23e3c8390fe51dee41c877a800f1f1c00347b18f8e1ec23acc7c70eb11ce641687388e6720b4399480590d62012411c88910451fbe44487ee8f7322243dc48279142209a400c8a110011efe45087be904b22b4412484590be21ca421c87d10a11cde43e87369077224c4254835912221c2419c891109115ce42285728aa720ec2a94831906a154a417c8330aa51f4641885528f9f20bc2a943118fa20c42391c7cf0621001e39180068e271c4c003442186761082212c33b084904ae0a0812a825b0504096412f828204ba094c141025102460a3809086af0cdc1ab4131828204c2420c40116fd20fe3838b5c8c4f1c24313483d8e164cfa3a3c7090e8d20460a78b0e8ffb0afc9b646fd856a1bf23f6c14716b1045e28081168fa71c149e047cd881e4da2051c14f014502760a7809c8137053c04d40a1829e028204fc14f013d04f60a4813c8bfb1c342fe45fb8e1a17ea2fcc70d0bf110ce1a0843288630d04218442f868210ba3e4c70524bd0d6e19e835a886b0d0421a4437868210da1cec33f07391b4638486d08d071c2c34146fb8e0e1bea340c70b0d0119fe385867e8cfb1c2c33e467b8e1619ea37cc7070df11bde38386f68deb1c1c37a46cf8e121b3a366c7090d991b2e38486ca870f053c1c347bd86720eac1c947ad9b9e37440c083110f9a1e5e44487968f1b08743d081a08eff1abc35543ab87561ef231fc1b1067215cc94c8843052a0a6442f87ad04320884113863f067215cc421885f0f5a086410f884110fa2144422882d10221ff441f889310f24a6414c82950526463c301877f0842190421c86590c591dfe6ee8ddb08c6116c234906f1aea132c2668de31ffa073418887bd0fa6)))) (q (q (ReplayFast.packedGroup 6 0x10d29fdc24b02d14fe61298168a7ef102c2ff53f5849a08729f9c34127354fc627986ac9c6b0d0471a53efa5ee067a9f6c24b04314fae24980d2a7d30eb41d38f7aa7cf05342b2814b0ad6115405753e5841617ea9efc87f0f214f660d281a0a7af0394018539588d24e529ead3470dbd37461b38dd0a69310841ae845706b5378e9a487fe8f7b004c75f4179867249bc3fd8045072605e419c926f24e601143de819f19da378a3dec179067249bc3fd93d5008a074c3de53d582f2011419c926f0ff606c4939819f07260e9c1d681d31ecd4f3e22b8356a79b0e9c1a753b9a7721c5a9e3d2970e354a06940815ca4db1aac35382f5107d38d630585789b870b243684b71850619fa3d0cb7106951dfe3c19273034109960d087a104350986132831504c10eae0b6930482f3011498e8179067249bc3fd83ab1ea11d8e1cf933e8c7b13cc9c644cd8a561d8a217c44d086905e60228685036205e400c83a7067249bc2b98c910ff6210c40b92a5072216bc2d6834b069e05840ae84fb056a1854266429584963aa20bcc179085e1dfc19c829524de1fec1d5926d1f29118e279860b08690dae2cc8595051a19fa14ac17906d61dfc305857b0362011419c915d1b8649bc98192730ff6210c61f81a1033e118c14981c905ae0e8c279938d1c6a1aac22b86d30d5e18f432185ab04de07c49898295228549c60c3867e8eff0ce493787fb07563e3a1b5c42f06d61dfc9369270a5d306fc4ae526d89e60ce4937884324e606c4022819f039206841499303187e15cc3f48e350da64e3422b864304960d5c8ca48ab896e10ca273c4dd09ce15c23bfc33924de49cc42187fb06d6182c9748f6686d705e42cf838d0d0a18cc1b5833924de1fec99f83ad1ed910be217877f02f2011419c93c7115649bc3fd8393075a3e52455c339279a49b424481b1008a0ce40d0819f052607249e7926f26061fec4218c3f11561b4c3218253049641da9e7c293090211d430583d31b8a371c2b884dd0d56146421a53cd867249b40d88045067206840cf8293039249bc9818c910ff6210c61f92a511561b4c31e865922ae330c9e685cd0b294f361bd8efea78f49c4217877f278d4f2e4278c90a78f0ce493683e907a614e40d88045067206840cf829303924f1c23a848924de4c0c3fd8843187e22ac36986430c7a4f2c0e882531f914f2e8ac865b27954f1e0d88045278e067a217c1b102f20ce41ad8409085e49c4022833924de1fec42d84cb036249cc0cf938d07d24f1e0bc93c68eff06c40bc833908ae1dfc1ad8409085f0ddc1bd93cd24da011419c81a1033e0a4c21753cda2ba3c143888cc2885f0f941f493c70c164f346e28dc70ae2137421785190d554f360e88c911d324a9466153cba2be37146e3857109ba2d629e3d15703a2405a3bfc045067249bc3fd877f072549c619c919f22ba49c4903538d8c1610da3bfc339071a05e422b926f0ff6011442d84cb0b3e1a14319877f0aee10dc1b591568eff0ce422b926f0ff6011442d81b124e60684265835b08120eb4149833d271a0e343bf93c5a7360fca3bfc1790b3e155429f85410d52043416786d10c0610dc3bf8f6ca71b0ce49378045036249cc0cf83e9271a3cb29e0c2350c594ef6210880d27731fec1c953b1802e004c73f52d7a5ae0d2a9d6c045274b0ce46645397843e08629bac40b0bf54ab642d932525a138c60088e848e871d0c3d14179a6c24dd40bc92ad1c62011498e90fca72b094c063538986ba0d22956c3390ae64a3c0228393036201149ba833924de49cc0cf81d302f24ab29bac045067215cc947839326d30e9c1d68f66a6c301145e0c33917814d6e9478392a6931c940cf52ef84f61e7a718c1d3008a0ce49379273033e4c0c42c8de38b4a17221d5c0450755330e0b98cc28eff06c4022833924de49cc0cf81d30b3e0e34977475583b2067a231c1b1008a1dfa0dac25302d505e60bc833908c64d840da825325d906d69ba936126d206d43aa804506721a142b9926f251e49cc0d182931bc64d6c9a48e30a6eb4d849b481b50eaa119402283390ae649bc947927303460a4c9ba935b1c6343cc7ee83a70722132c71853758d0a378a9b6c77b06214d863aa9369036e4db49a4875526c14db60e8804508ca4d6c7a95369a6d211949a453698eaa011419c926b26c301149b0931d21e54d860e883390ae64a3c99f83a707d23f6a9adc3e9263a3f6a9a4c33924f54a1e943885a9bc70ce498185730e7a4994947807302d6216c16f824b04a6133c14f812d0ef61f0a5f5c1d102d5090e12882430f3d1d56022833903624c0c2b9926f108e49dc61f8817251e4b2493988430342067c14981c903a24cfc5f583a70eaa4d241ab8de2a69322ac36983e90c86092c801475584a61d525f5c1b1008a067c0e881a10526115c232846917d6378c9a4835a9bc7404c843885b0996378a9a4c33906f60fa474c8011000d4cfe0228392a6774c0c2b992772592108497a834706a94c3e9d8835488c7118c022930f21964c7619c83a717814c3e022833903624c0c2b9926f192230fc947927310864a940d0819f261e0a4c0e488ab0da6190c31e826f263a0064998c0151ecd4c7616b868502c20574154821503da1fde14f8dbd0fed4c5e2cc8595051a4c4625c867e8fef1efc9b344cd8f921adc9da886488c7) (q (ReplayFast.packedGroup 6 0x34ec6548834872f498c1cb8caf0ad215b42bd83811a7630ec7349263072e1c2c38384570fae0d04608864f1cd6196c53c8578982334ec3858323063618243058e6b1cda0a946fb865b053a32623ebc4571a763874734870b0e121c1c2b485631caa1f5c22a843f108e193c3038df7196a32e465b87b1182239b2657cd3b261e38da61dccaf072e15ec2b6856907024a7469d8e1d24c61c2c3848cb10c5210e461d4cb19a7615a42b1855b0c02180c24987d71cda13dc65d4caf872e15ec69d870d0e1215b42b48563199e0f041c08caf0b4a169c6624caf8e1a1c2465785a31961333e61f804524c61c34383856d0ab649bc939819f039217541f64c3f872e38b49318ba6883f0a7494c43978e1a1c1c2b6855b06ba0e5c931841f187e17540e483ef00f634647168dcb06ca34441d5c3ab006530fe1cb8be4883f333c1cbc397083e10ae21593611c9d10ae69d842b1cd9153670092a9258e211c3d89303187e08642a68d8906b6115c24886411cf9153610f870b0e12153473d86310c5610e4300842108d239f22a6ce01044e36ea20fc35d0a9a1c3438385d506b6115c1f481c9083e346471f8d6306760104677454d9a6a35142a68045263a387a69acd451a6a15326b4c1b1187134d619c926f0ff633b49b281d3267e0eb469a4d459c8a107c71f833b0a9a49bc676936503a6372a20fcce10a9a107c1ae8d451ad205e47224d698e1a1c2c2ec8acd24de4c0c676883b187e0d6c9b2858708ae19040b181791b9535166708cab0a9a35142ec8e709a8b0cf4305841f0e1a1c2c56585789a5f072468cc04506721c2438388470ae61c9494781a32852216a677c7090e0e211c9548725258e068ca1484248a9b107c69d833d0e160cb418d8ce103c64eac501939b2891107e20f857d0b0615ec2a68ce7867a15b42ad93c519c31c34383832d06360fa40f085d499a734ec196832906460c6c73681b11b71334603d9412995335a40d881b71a5d107e66787070e12107c2658d191951333e2bd8397284132a61cb857b2842498c20f84cb0afa021438487070d520a4c6548603199e4b8c32d8637253237ea667ce3b1c7132a6384841f09961c1c35243c79a7615b42b183c697cb15b42ad83ec951f220c9a286dc8a9b1c341968329031626b220fcd3b083e36ac721441f883e36ac6708e0e8857393c1d38e2a883f339c69d856d0ac60f041cb8e4f0afa0d742bd870d0e161c245478cd125524b1ca118e0f06b6115c20f8e3f0c1632ac213862924c2392a20fc70b0e12107ca2b843925c2391a1cbcd3b0e1a1c2c384856d0ac6156c342854d010a32a45f286870d620e5c66983c1151e334427b8573251e10ac94993e31c8d10ae386856d0ac634ec1e08a8f19224a142ad8cd109ee02143858707087210aca18864f199e18d47138e4b069e00049454ce7808a4a2a669cd3b0e1a1c2c2b685630782334a1cbc54d17ca339c04283971c1d339e65483a719c30edc6a24cd782860adc02f9354995b04b412f855297cb15341ae925d17c932a62a6870d0e1232b466b8ce7188e32a4342832306360a9266bc7090e161c342a68cad19de02143428d3b0ac6156c27b8cd71cd6196c31a8e6919c21814a18862899af158c2ad84f71a7632ac71b835f1c3932b669d8e430a9a0e5c0424c118d0e1a2469d870b0e124b2c10d8e69043e1804315439786720e5a2a6c54d0afa304419c8573251e011419c868506460c6c1cb885b09960a946564c118a9a0ce441a8cd70b4a304266bc57d0a9a34ec38587090ada158c1e38d4919ae0ea470e53cb8c1215e2611d3cb0b5d20d60228339108e49bc39287fb28851c4641a8c908a9b15f42c08d3b0e161c242b685631c86383c1e083350a9a335c2d287108a9b34ec721870b0b4616842a68c22a8db00641a752fda5fa4cfaa35c17502cd51a694792929c0f381c9738dc69b3f4a143cd47a180321e82388cd9f0e2250f2a33d2cd084151460229450a4bb15ec92e5465844e36e2a18c5630ab6109c27b4de3a862086a1c9c0451bc60e4a930c65b1c8d33ae196831b24c20fa40f14cad8e161c1c6758c471959518e942834ca5234a441ab5461865a0c6c0f183e303c133ce3058cf2a8bf05b4a1e545d86be2e9aa2dc7e906a551660ed8166a8af10fc20f5455935a26dc2e2898aa8a7074c0b35445808a50f43c394450f05514631f81a2a89f4ed43e8544d8fa62df43f6463f8c7e1e8aa25c4f7274d21f6314843910f951262b6855b07e54bb60e992eca88f0ce4268871ca88b4a3c939944390b6311c0d05441a64e02c26f2cde51cfa092c700543f873213daa1ec01902b950e619e9438a8770a7401e878ca8730e6c0065437887e50d61a78817066a15caa19c4910ca950c695e92d0a5971a24965542f8a6250b670c812ca857338c0b4526b83a649aaa14c4cb05261aa2a13c74b284b1d7c07153c3a7860c421cbc687072d35d63fd8d749c77196c71d54239c8238b41af8e0ea84338f4715835f1cc9507e01e819ea83b06bc423878915cd506e024932ca833005c1af834b19f333e41a954178ba61beaa0ac2830d01504e101809ea82317649e585aca81f1f8c1a9540d86ba1662a05c2f128130a0412e540788ca0d5a68acd150431501629f83eca8070d741ad5401855e1adc9da9366a7ff11a4210539784764e5a9fec4390996) (ReplayFast.packedGroup 6 0x396c1e386031cb215b4729865b0e1a1c2c67a8acd19c20e5a2b6c191010a33cc2b683351c2d15b6385870d0b2e05b469d8191010a33cc72a83c70c0639646f888470f1236942b1c1b119f5153631d8424878f06446578085810a0644025857726590e5e69d8c691ca903d601d92f4810b06443868707010a51842ea40859a7603d40428323063637dc152829d1a76064419f832d0636078c9d589eb0af10596964887481eb03d40428191067e34ec3848707065a0c8c18d82a502ca15e40df89c513c21a244ee416583221c3438394610baa49f207ac08503220cfc69d870d0e120cb4191831b01ea311c2bc81bf054a271452d85a314bd03d604283970d6203d436a832306360a940c8870b0e121c1c1e3829d1bfe19442a685d90b8a37cc0b2833b158a13c46f841658e1a1c2c2cb816d010a0a7411d884725e205946e0454d810a1ac40c8833f0e1a1c245678578878f1ac43848a6119810e5e191831b054a021438587090e0e0e5c32783c70c56087c2a68dff053a158c94d454d8e0e064419f86d515760e645638578872f0c8c18d82a50e161c241cb83c70c5218ac21c821f010a15b46f4829d0ac615322b6c0850e1a1c2c19a854d0ae60a7440b8dff199e1b546f98cb5271216522b1c707066a299436a8e268a9b021469588471bfe10ae3d8821a878f0c8c18d82a5010a1c1c73c93af0daa2994695439788ae021438587070ca208ec1cb93af1bf64ea472c8cab1c720cdc94c43978e161c1c328832306360a9438483290c5218ac12d80cf0322012c6b3434980324ecc1a640859a7639b40428e3d066e0f1c73d8573102e211c3c4870d0e1215b42b485631c5610ac732838128420e5c72e8455087e0d2465b85a1196510ae715870d0e16165c0b68dbb19a650f21cbce2b010a38f419b8573102e1fa41af835508ae0e5c0c8834d087213c421843c7a53a0c8c1968d3b037e334c0428e3d066e15cc96488470f62380472e870b0e0e15a42ad83c710fa15342498e7d186618dc61a43c79cba21f45ee40859a7639b4386870b010a39942ca837b06ba38ac6908335002615cc40b834b076e3542042c32d06520c8c18d8e01010a32ac72e833b10fa211c73d87b128ca380410c823b1b723372042ce011a7639b40c883db1ce617640428e7d078e10ac31a8637253a397419d88470ae61ec4964854d8e161c242108cb1043110ae1e38d3b1cda06441ed8e730bb20cfc386870b159a2b2c9818579107618142c28e5d06ba37942a643c79cfa34ec736819107b639cc2ec870d0e1639ec32d8acd24de33b41ee936503b235ba0c8c19117da10aa1cbc0171aa106466088397032234ec1968323149a0f1c6738577037e1c8465489cb075a3532673cce7072d35360c88c1102f2353271bc1b7283d38b629882e72709381e17386de977f14c4173879e949b381c1cb833d0e161c24383832906362934006857704b629143288bbe9c3f4d1436f4e0f89e6042a703c397008e3384a244dd982021a9a6e9c0690725371e2bb8dab8d4a041c3534b6d8b422db2526cc11072e0cf4386870b0e0e0ca418d800d149a15dc12d8651177e270c2d18a3e9b37229c6bfc72f01151fb604387ed19df1cac3b64c698bb2395a608cd3b1b362fb473683970322304472a80451a7633843848707275613cc3548df718d20a4c6d44c11872e33845f68d3b1cda30440c88d3b1cce376419c804503a633ba608cd3b17da39b40c8870d0e0e304469d8d9b1cd611a46bf84570ada156c194831b07e609746474d9b9a760e5c6558e5517da39b43038191008a1c1c385864f08ae338419c93ab19dd352613d84b30cca347e2f08cd590d2222a667c5d91a3d30860bb816690fb1c2c384860110f92fb60c88bed188e011419c926f24e6068469d8ca897db36ac0c8483586724a221cbcdc706460cb469d81bf072e0644386870b0ada158c19480651a9220d42cb8dd30312006c1e08ccf19522fb45828cd518422f960f885c5080a2b662f08b7d012120d61cb8ad9072e2f947328835032135265f28d49072e06440e48e0f1a761c34385859725ce05b471b8d9b1c7a06c4a228e069c1f2b6441a8e6497cb0644386870718222f926e9c70d0e160cb419485970b2a00ac0c44dc78ada156c1f74d49872e374c0c88d3b1bb21c34385859506ba165c0b68d8d036235246e34dcb8492086265fcd3b197d33ae39281a087e3196c2ec8acc83230fc4675819087e306440e48e3b1b950646386870b0322498c71683971c8216541ae8ba68323387c1f88dcb07d206421f8cdcb1c7e3914386870b07e239042cb816d1c1e0cd498243f19a76390c38685d926ca28041f84e3f9c3e372c1f48e3b9c5a0e5c9738e409c3f0cb418d81e10e1a1c1c2b6855b0baa0fca70ec49104b936e638587072865362624484369a8305d49824ccf865a0ca4191831b199e0eb46a083a7199f34ec6678e1c9ac711540584d49874e1e823a8c75106dd351613c86669a6b00641a54d2f887e0d3268cd2a91a234a5c10c4ccf8752352256ccd3b15b2397a662c04100e132fe73581b11b6d32ee42185ac9973012c1ce4cb5810a168407a4cb1843e10e43184caf8e121c1c65f4c99809613c41ce47438e8601ca61fc44f086530ee025932c8faf07641c9439797ca0e5c61f93610e1a1c1c1d687d71aa2304669785d48faf))) (q (ReplayFast.packedGroup 6 0x36c629f8db09c730bec71c4d6b85f635aa6b4c3371ad115a614785688fe712e43f94571883215c23a3c5210e8d4dae2658457086d4d9e206809ea6ab17942cb532d862e0c9412d5325880a023c5be8e7ca6130c5c0de52ef895e15f433252e785920a24366855f0d054b8e28986cca5c307fc0f052df85861a7436652cf855209a439152cd8a6e1be2965c27b0cc94b0615581f524f14ab60718445269e1d7294ec75f01c14a26248835aa4fb509c0485263896609ec9f052618ebe037a0e3c1fd080a071a92ec4ff0d6546ae11393090841446e2f285791ffa1a542dc4ffd8bca175277fc609090e10da73ec1fd0bbd39ee3b48086914307f420288a09cf312cc9774e738daa190a5b9c05516e504360a4814b021933be67780929ce34bdca0f4e6f8cd21652736c27b09664e4208bc72f022d35fe6bf83109cd71f4498a808a9c0f14c47034e699bb6199a733d3d101bd399613b801d03f24f0a731c82f1cc3208c2384e5f8e561c8a5acc51116b1397619d83351dfd396e0d7815c9b9f0cec19a91f899f7393c67d4d1780824b7a5b2c143028e0504577802916c9030612480c09a03373c68b81751a01373e0b9817b1b9d39660ec85c88777005400c83ba9b6737f41138db29caf12ac30786629cab00d40504e538412028a578c1b115e20682727c40906b5392e0d08e47a59e0582722c2cd03fe06f2721c6070d591d0e3a181a29c83101c1ce4e3f8c061af43554be7807a2f9a665c36702f6332c2c4883b0f0120363d5880d04364b4410f8e3d887202ca71dc1c1139538e62a186f69c5710fc9534a65880e182c2b1860b271a299421a4e278a6a0e7270bc33b258133466a18cd10072053c0a4832b06320f8c70b4e238e2a202a70ec1bb15cd385e0f1807e9c030c9c0a48319029a034470e80d29bff053c0a6803099a300f46684dfb86ba05b42cd4df9a5ca0d4a578c00115e2086a6fbc6690c55350e022803d1a8537ce045812d1c321d9a6f8c0df0ebe4f726f4c53105ce04ba6f2c2bb0d6d37060438cef011d36ee16b83109a4b4f1c10e47e1a8c61f82668c0411a4907162068cd08383070418f81c49b7300d401784b7082e06426dbc1fd080a17826d8c33d067e173420583ec893b09ec25980e127b6024224cc49d0aae12626d7c341067a0cfc29c83ef0ace124a6d6c06905c604c26d2c33d067e10241f74d9587fe140c4174d8d87420e944174d6f84f6198a6b5c543027935a619a833923b5359625e84b506b5357e21092cd0699354617a853b0c9a1bea313c2c90c4d353620585fc9a7732dc2fe8419006534ae25c867a9a43119c2104d1d881617e267dc38b06b533d628986ce99e710340514ce78c22420a655c2f91955338641284d299bb0bd437b4cd3898a02ba667c2050bfd0cc6299833099830ea41a54cbf8502096a65cc4d1255932de20a85fc996b46ac1b0919a8793101c1f943c5879215841e24cb3a7d23dfa658c6510cae12e43414caf8a7e1be2655c53f282d32a614280b098d313446084c478a6a14e421b4c3989de4e32619c4b501610cc625b83309823216c992842497f314441e14bed840e0afc07f4bdd8082001a5b8c2a502112c462dd85bd059214743664abb8816174410285fc94cb12d4526c539032121f6371864e90eb13bc1ce481f849250aa3f9c64916e11fae25c86808e4312d421384968e1b122c304843282ff152493c824502fd1c2e16a826926cd1c26286805f0b4e1c1e04387690d711aa613a86110cc5045602b81148b0f14ec17a864d0ded15c610880a28adb12dc26280d48ad3131c34145638a22145c21a455b8bca16f2273d07d087e41da042c08522350f1e04284e6872f02147fe4331810a2c42196c085103d0ca6042936a864702143f9431b810a4dda0c8c0850ae103fe19880858e161c3404283c70c060c6c19d856901fe36c40d88c9103224a94730859702da50f47114191810a0f1c301855b01fe39bc2b4831b06760644a08839f1972064427a808481ff15a42ad8d3b0e1a1c2c1968323037e161c07f865b065236bc2ec8ca918710ca61cb858701fe196c1948085078e180c1918239065a34ec0df85690e1606c41138bfa872f161c07f865b06460cb469d81bf0ad2156c386870b1bf236542ec8d6881ff0c6c19d856919224a94386870b01fe36546f981b10b2e05b4a1e8de881ff0c6c19d8191010a1c2438380ff072e15a418d833b19224a94385870d0b2e05b42b185870496363207fc191010a347407f856c8b0f0ca404283c70c060c8c11c832d1a7606fc18d833b032234742b48c91254a156c386870b1ce237fc65f8db719f6089c0b68bf90b2e1764731456d86360cec0c880850e121c1c6f98397872e4a622b4cd3b1b5a15a418d8d3b1bee02141e386031cd20cec9514569810a06443848707072d156e042819107c60f6c18d833b1a3a4c0c93b855b1abe501c6b5455b8082064404287090e0e1c342ea81c906360cec93792730ab50c6e042819119e61c3438487070e4249bc939831b0baa0f8c0e48d650082156e0d18397852613d4354431b8322021467988750ab615a468e8493078e180c72c8721260620ec72d856d1ca6196c194831b072e161c2c2816d06ba09743f54875832202146798d3b1caa1c8498188590ada394c6708e5707ba4d940ec8d648e4306440428cf31a3a) (q (ReplayFast.packedGroup 6 0x537479352ed84920cd49765549905604baaa3c33528fd551621c9388912714b4449550d80965432943c043250d4e8619d93a091431c1445041c78e0a071aaa1c337281d38b637f8e2c96131c0458454d78096535a976d2ed221955061438238aa7f0a748b9553d8d7a1a92a72c35d29c954ee1bd859aa9ff0e84a7f55398a72195a6fbc6011bed17262e4940caa6f1af42df553584962faaa99c5e50b29357e2328d5eaa631af42dd552f88ca4ebaa06d27724ca0d4ca0681669abf00646af547f84924c0c664929924ca06640b547e186be1f84a3f4c938c5e18a410f86590432324c3204d0d9a1a038aa37c3350ae61fa4232834786aa0d1c9c452ab88ca51bc955552d896a194a035c75925e201aaa95c59b041e17eaa94c465084153b630086690c511a4694b8897043653b434855278d7a16e2a92c20d0141548e29d86f4aa430c5c41f551f8bca166244dc89b0d2550360b6940caa3b09fc12e551b85f61beaa8cc035006208340c545c98bae172295dcce3257553c635e94f11c7d545e35e862eaa2b092c95d53e1866a004c9f05283866a4a0aa89c4b310f154461459326aa1f07640d1550d879a0f640c883bf09c20e72a60c24929810d3621f834ca9830a74a60550b89a2542614e9450aa0f074c93a52f7853a010497b550587523d1aa81d38f0cc5540629d86f8a97f09241269180a72b52fc32741b58cd239bc2cd820f26e901ae9ca81b500d6001aa7fc43d08761e7aa7ed2a910fe39ca76ac29d1da953e630094f88b27164c41e54fb84be22daa7cc6690c5953de229862ea9eb10fc11f54f38cd2193aa78c6a505de1beaa77c2890fd54a4e3ff9292a9db1abc10f862e99cb092467254e382ea538a43ac43f10e953ae17c85d3195d4bde97b92faa9d30a4c10e525f8492497a692c0171ead1e661248d2486df19943cc836ea9cf06c40cf54e5873e34d2a71cce328b153861f383d50321505e19a94650ae6000440b92c9282e0d3aa6fc317037d53769618beaa9b7010c66454d98ed2212aa6bc4f50739535627a86aca9a700f47bf548f80824bd4a474cbb99760d3aa68c01928c9533e35b8769011153363a28862a9971be432854c9866a4b629dec29d043908fe9de845706b60d7411f54c788f653161bc835aa6930bc40f0434da6920d32a61c24925754ad60e892b4a983074c95a54bf8ca60bd465754bd849a39caa36c33528d952ee108820f00654a060ba9280a50f4a1c1ab54b9900a20c2401c3710fde200aa5bce7d27a74f4c07054b5832e086aa3fc35f28fd52ce9ab8e7c8fc70cdc3f1947ea963006400b8f54a95f0064a4854ad836e0682a55c015007a06bc93f54a9807a3322a53c35d0069529637186aca94705d472d546b896e00d23c5c1750f1651aa407c337101d528600b949f807a5242a4ec20d26cd526e0178811006952660d79294a92f00f497a5495866e15caa42c7c90302152443752bd844e5212958cdcb25624af2037c73d00dd4c8e9918352a73b07449ce54939066162aa48c337199131de63b815ea8db0064a36548f8f46345aa46c73f00e551b60208cc8a57b05d4a364425a57a10926a5cd4b27dd4cee0008467066e4ceaa36c24902d14afe26592bea8cf519ca36548b88fe21f2a44c35f1d952e9e1b08ba6a90f439c0bb90c8901310fc40447a1806200bc1ae816d0f4152163c3816097d3089c19a8be891371ec444d4cbb99761f6a532c36114c9520e10180fea7df119c1ab4e2383a64fba690c4671c4634825d3c337174d520635786a4901f203c690547f88ce0d52a3ed35b0f0d51ee00c87b5866a1ed2a3cc23928ef0b1c0575475850e12ec9935473857a08e2a38c287015d2efe0a08bbe908705842d788430f0551be95e842086930d841a452f9a5f251b2a32c3351991518e17480fea8c30dd40184c4d827a2dc2526ce4114992e5e37186a4972b31345ca80bb16712c8e5918b9701722d0a591c0bf017a2c8aa2bc2f7027951260a6814b0159511610180a09a23057c6888784a8870be437c4dd784be223a67cc4b519f1186e6eb861aa87b1b8c3284809844e006421091ab10124a9494281610b4e51b2a19c465271150c61bb847d06b550a628785170739508e25f867aa80711242194cf9897602c2532ccf9069921d619a8573102e508ca0144ef89de299443a5427a84e4c126a0c17500320cd46a09427908e33243c4819502b9508e22b9388a8430dec1ad5403a8060d32a0bc38f25a1372e1138dcaa7c700649f15411a5ce211a9f1c33527c3011466453dd8476115c98d53db853a391a9e3c163083d391e0d88e4715e14f16337864ea75f10fc9c453ab9c2e4ddc2659391873e0e720bfc26b02fd39e60a28e78977f1bfc5df538986761eea96bc33525ad224e37f8892a55b12b49565263828a498a0e3c147038d22860a388a09cdb05147364e65828e39929c2c04319011d0e02087429c5b05047164cd78a16335a3b2c1450ec9221e2948886a59f0b5496752c1828e4b026cac1471b294dde00c94348e170aa4385429b8e060a6a43cc14510f14c960fe93249cb7005472d52e7866e001a08ac50b02291c2615c87088edf1c043b752cb8c464b9a73ec4b3259537962028e7c831f14346f2418d831e0c940c64d6f896635ba390c5330e414c6e303931a90fb181c43e484b8a1a212a416c28d1059) (ReplayFast.packedGroup 6 0x35646b08d5d035e05cc1d48ba896c705340a48b5f01a615bc2ae83ef06b237fa5afc7a10292052c025810a961b053c0a48c43174201a45864b27801e03d2581c083035e2c0a57cccd10f892bde57c92fa82bf00640af47a195d215ac3d08de695d313c427a8aea8f4315ac69b814f0ade15944ba8ded07860ea457480471ab636440d7939f0f423412574c5650ade0f0c6f689751a6e132c0a4814b02122bdc149869f17ce16fc6fa495f808e2ba23d6c3370f5915ae0a4856b029a0c9c068831901a6122c12e456b864e0c842b5895e8f1f01c43c78166869310fc1a44b25a7424bd426587af29d2043258cc4b3162f09ec33187dd9cce22322b5c7dd06a215ac0a4814d01a208ec3ee83371632373458b8d131b4600440b98cd128552c660a4814d01a2034c22b823b0c022c64590c009001615e258fc5d103c515ae2b5855d029205349f54b198292052c084810b05264afa3eecb190296053405794490872087c0a4814d01a2034c11d84570fb9217642e8786963338047174aeb8292052c190831915d60a940258108962f05240a680d101a608ec22b84911b9a38bc0a7814d005e00c40b6835d02492c565b68b6e96270cd419c8e0a960307449824aff95fe31ec05d8b9895ff02f405c8ba295f7011c0854af9a4ce2faa57bcae915d71574190856506320a9427b810c95d305240a583210632383c5b8463f8c7e067a490c1890b311e0e3c38783251e49cc490885a8f1707443c5497586560c840de4971842a05aa4afc239289124e63038b96924306842658293021924660e983928f43053c0a687a0922b12fc6ee490d8d021fac484c4bf08651e5e25d84c108651d4610680a28e8312d428c819089d70b24366430f8ca61bda186c6991c7108c613482150461060e29686890dba4dec35b4181895e00842c187510121040e20383c3078a14742dd40758fa2209c26b406d80da0bcc3a0807480db01b40818143028224dc49c939a820701d40368551061e050c0a381410036040c5778b65004e38cc5af8b690b024d9c0e2820916c62d840c0879710ce1f242f181d9036e348a0c0c30f061a06040c181d1035e348a081c07501920bcc03bc541027901d60368075028605140a38ae900ee2c54104936680ef05140a1806d120e24240a08b1300ea00340a38ae90206105c04f820300ed040e0a2814300da241c4848141162601d4006803526fe01de58b819302062c6203ac143028a01b40a08b13028e2ba403a890712120032036c06d05e601dc27588118266096a275c90d102201b40a284eb063e0b049a480f70a9d13ae0368077121a20441798145027e03e407f80f701fa13ac1018201005d01de486881100da0c9413f949b01f200bc03b8075028a153e07e84eb89d6153c006490d902201b4179813f0596561419281bc902301b417987418502032412d454983021524447454f9226064c48b44eb922a064c48c40fd923e2484006406d823a01b40a08145121a242c9c5806d0282051407e8197163e051c575890d121604fc592819316421fd413f94a7164e20449c193a6832f0b2c0de40fd828e05040a2806d15d608241018b1f1642064c5928141028a01b4486890b2715031610381bc80db039408e8281028e050407e806d15ea06f418b825a80db051c0a080fd119a232c9c58147014e050457f80a515f2233446580e5028a08ec57d8193032e2bdc4398af302a235c44ba9383008e2c046aa806d0e821d5c0628457083a10c46d040fd814e047408f8281027e05040148b9b0a9e1fd427580fd12be2e3a275c13f050203c4072897108260644275811117030ba412d44eb89d62e4a4afc14101fa012c5ce8b9317211fd617894828a9f00a401380a7023e15442a7830f061a050400d8b9f0072012c0238e3312be2e045c38b8b171a160469e83710fea1f1c2a4886d030249ac3e44d3d86862e245c9c41307852e465c8834317252e7e0a0896112ea0b2c5cdc209037925d60a38141119623340064971828200a45ce897112f20d0c4b98975001925e64bc8977001925c64b7897100192e3e5cd8193171d2e7669e81af1b2d2e4e5cf819317252e465c88193173925864ae8961001925b64b5896d001939469db86669c671064ab84d7b9c6635ec2338e50ab0f0bcca8e5585859603fc1038209005d2e561408b94a7930a049e45583866e517242fc86903a6217aac0c2e3025d518e13e946290bb0cec97a45cb8b961b5442e557f889e55bc302843329f214ccaaf849a972b12ec9e44b2396462e52abec099030a0df401b5565a2ee45541db8f6a912f50a4ab2485d8d26225c42e53e58b6a4f92abdc8590b9555d61549574aaf310642fe55778c724172abac2711b0d55ce07280d2aae3084404f556f8c0a10d2ab6c2f1040a03faab5c4c30cf555a6301862f0c52130c1448680aacf16f42dc82cd0a321b32ab2c4b51499503e1b2940eaac7143c25a85330321558654a8e3b0b462a32aafcddd0c590e4601f83a9072155762cd955b8b2a083c0c455598cf2131c06a80d32aaf0bcc12e55559c824e62aa9c62b015218a2aa8c2a505da042aaa7c0cb0c8a125aaa6c53b0d59552e13f8188aa8f0a14144859aa7670b2411c434ba7660d2a8bfc1d103b245fa976d5472676551c00c801725da0f6c7a952edaa8e00649769547002e0064124833507ba))))) (q (q (q (ReplayFast.packedGroup 6 0x842c080330b323b849e4816312850e3e1c781c0875f167c0e0429b858a4cf40e08b9b037a167c18b81e9064a07fc10582390c1a1b1c2dc851f0a220efc14d83af0ede2b0a1d7c2c5267a2e6c0e0859f037a0c5c0f481ff04160c9411c860d0d8e16e428f8511077e0a6c0a18161015e15dc2b186290abe155427c80090ede2a9447e8acf080a1c14085810f054a1a941c5954f15650e2e293841d09421c9c417429b8ac2157c2aa894f12ae24ec464893f12a20ebc202925d114a1cac43485df108220e42e189470af60e2c1f9801b00ca02420b0c5170a320a6c0b0880903810e3e3c285b885370a6c2cf81c1071d0a6e28c8517053616fc404c5b9058a1e1610581bc8c330024152810e875f1a1434582a512890a6e28d81c1053622e449e429b8a1e146c28c8009285213e40e088b913ba0aec5b641619172146c49e85171396015c468838f0a1e14642df800902c20ea48ad81c5137a074480d80790215058600494290a32145c2df838f1172272c5b7851b127a016c28789d50872087c27c9177236e47bc1d881610f0e1e149649297108a114c91f844d0152372c91889130c320a6c2938420871f146c45c893d0a32277415d87010a1e275428b89cb001250a410f8453089a02a44898b73071e0ebc7aa438f93ba16844ec89d5117615dc9b483a7071e3e5c358926b1f363e542e686a4875f3eac7c68fa51efe20241d784a711112dce2bb83b7075a016c8cb90f523e6391c35882930d5647da45cc0090a36145c2878519285210e410f84f908a6113405488b9036e00240d88f571e9e0cec0878b6985264a6a45cc5bf0012087c5b488b9129e25244838b711f523dc47c98fb11eb63e1402283a10032133c268925f05363efc087895505420a2411c4b71835e2dbe87d83a922312da62df82b716d22db402f8a89035e449488c84d129b2022a5b6c21f00123ea47b88f931eb63e140438339008a006492f872f1e8e229c0858135021e212c15e868505492da615b8143152a2b0c498805f1f52351c7c98fb11eb63eec7c280870742133c8d59315094e1f425b3c9570b4e25225b2c55f0aae35945b384b9096e12ec23e847b13b6271c489826113862d941e38031041a03be0c5828501dd2d9e6b2857713a60d6c2618379098a276c0c68913131202c45b4856d0ca6270c5b38639017a15fc8488ebb199641725b4c35b098a244c26189db04f60de46b289cf093e159c13e8b69016e034c179825d0c662db4468801d01c24f444468e571ade277430693b296db01e404e4b698aee098412d82f50c9d2d9e26289130986276c4e985770ada194c4e18639017a42da5b2c18d1312160c0118b619dc23c741258ef4966709e42bf866483e307c46dd4b25897e02d258dc1fd01212c4e727853502992c3609980d29617042c16082a4960b362424494310a6a393c26f814c95fb011401e8f6a95f309240b59301018d2bd691f822722312bbe78d8ecb044e3bd2576c60729491c6638c81a095d307443a14a6982ce4b941ab47f594ce29a42bc410d821a1fd23a0c10d0e812936086956c912f043444b4975821a55524afc10d1499226608695628d270434a31456f821a56122b2c10d2a19157608694e089df043427743c7821a36e2198c10d06610e5e0868bec810b0434042432d821a0f1a193c10d072d0c8e086832c832304349cc414f821a0c8a0a6c10d032103fe07f810d95d204320a5c35f25ad052619a839f25b10436086856f0aca0f0a09fc33b1991043609f94d712ea1a4c7058d3f0aba052401f8de7162604fc193814f021a38845b495371c360eb444c8b05017202ec6e98b251aba257c709410d8d26379c09f814b029a02b4306821f27ce13cc086829304c91576349855c95d7089ca5546938d26006400b8d2c8d2704fca6b83351a8633220a4c1490d2522660a5814d1636053c0a68b3300aa2bb20a4c14f0292052c44c8b6700aa2bf244cc14f0292052c02f805915dd1dfe23393a08d27053c0a4814b17122d8402b8af48abb06bc6cc4321802e0c6619a81b3875200f49dc41a3807a06bc3bf8e5a827f2bac1908319054a043466884cb15d2257c5898b6516d204fc6f38ded07520e5209fc97516260434265813f1c5239346b683a917ba4a4a09fcb13029e052c14e813f1aba35841d48c0d16e62c2a09fc29d064e043466884cb0aba04fc2b792f50e2e1e8c3d788990ff606840d193bd27ea086c34981a9036607240ec889315f22c34724848707dd2da600b80151b312d965898cd11a6e34fc6a78b65003234b25b2c29d064e1e646994b6386be550a5afc1d113791e0e0d7819e864f0c9c69383272892087c5af8d791ae600fc00a81af0f052d7e1938b631aa601241938cd12892087c5af8d7295d305240a5804b15d2042a5b1c03b2892087c1938d73002a2d7c02581af1af21e0e3c1816096bf00540a4814b02120a4c0d78e4a960f20ac0944b038c0e194a57dc2271a21056e0ba815a90a30ac45df47a182d64b941aa456b866e0cae6718166864f15ac69b87a1064e05240a58afa864f2d7c4ba87a1021a0a4c0a7856f0aca0cac18c83c303c22d8c1938b0710a237246878b031b3921461d48850960f053c6e28d091b322c0e0e88b0290a3053c4288d8b19fe07440418b0690a306bc428432786560c9c0c485650ade0f0c4ba8cfd1aae) (ReplayFast.packedGroup 6 0x45c30c85170a1e297c1498159144e25044c782bb028605bc0b8817302ea1c1c44d8b7302160afc09185bf138206bc043876d15d21cac0468f3300f2235a44dc05b144e1c0427c85770d0a1a9435c82ef114a22a44349279039e279c0f185c30b9e1774511470780b6250418f829b85362dca0acca5f0c32143c28b811709f21c1c0b7817102ea054406085bf13ba24f44e58701056a050c44d8159063e2dcc34286b9114e22a43979279010e073c02b89bd0406234244dc9d513ba15dc4f086a50d0e4744113876e82b30ad42b082ef02b2226c2e689d89137170c15a83fd2626073c2e989bc82b317ec0f189d9137a0ff40e981588e0f26d449d82b511362d645b482bf16e61a143834b73801255425b4c5bf1f092d660d780c11311297e30c88b98a1e1da244dc227164d07fe0ff81e28a470afc087429b80b6285c513868505421c241c789c0822f002408b829b0a460e3c15f86190f4f143c087461980b602ca291c05b02c10a6e02d829b035e27044ee82270c2a452c4e785170b7d0a6e02d8f710b7e058628b80b2822f045c02d918b08a602ca08bc05b001202cc28b850f0b7e043c060c2bf071d016e2bb821f02c20a6c30c8b730c1a18a4144811f00b6158c28881170a462d643528293057a0bbc07f80af018222e40d887a70b7617cc1078b2714be3db444d8f6494bf05cc0ba8dcf1f063a2c0728cc71e891e9e45c81170362030408f800900b614445b9852316b218642bb86a50216058431480af0526087c2aa8f711f0a086c3d392a514be057c7c94a5f82e605d47468a5f1f692c9e4da876f1275297e07286691ad60f141f1951a9173030402d85770ac63d5c45c80c11e9d22e619d821f00b62dcc2918b6916b103060b0811f0aee18645b986290512016c2918b59057a02bc28886a505de03fc14981170ac60a6c10f8555036e06bc06090d12192226e19d929a81830024085812301b2226c87491250676086c3d487af268222e40609056917304cc0728fe5164e3b3244dc5770d4a18342dd85e90422081410794f10c8e22e402a876f11f91da6004810e8a47002408f805b0a221384087411780b6144408f8b730c1a186414d89dd0a46045a3b3c769031d138600484e08a470a6c30c89dd023e24f415d8b730c1a13e43428d9b031d045e0048117138a138615e9550822f275449e868b031e045c453405b823e186414d8161043e158429185bf0ece226c4e589dd127a271452f805711a2138c27085a113b2084402d85fa89c3138c5c583a9173a13848db4b9d853a13849204b89a33a0ea48db4a5f8536186444d89dd023e24f415d8767138a05844e585bf0a462dcc30684f914be1a14a674a5f857613e45c384e1010e1cbc45386b7053a32ca44dc767053618642df811f02c2148c44d8957152a297c02f8b8909c22e660d88b8f9ea20e9c7aa4b8989c62e1a44dc767053618642df889b14a62e245c78b8717320a740d790e8971f2e243b3889b036e2e3c529489b8c32047c0b0852309c613e45b9860d0b4e087c0b08619023e0a6c2df852309961d9c5cf86d3173a2e844a2805f1f0a226c10d4ba1970e13845b84b9f857215dc3538b8d0b4e1aec453872f173a2e7c4ac8a6300be2e1a5cfc2b90d12251402f8086973b2e647df805f12892e365298a970d122e640db8b8c97332e1c0d7913a972300240844767853618642df811f02c2148c15e8b89054a137c270810705a60bbc17482eb17221d9c4ab894b129225644a18937127e2d9c38082b90a6205040f58b711f263e147b88fa91f6208f4a7f476797220af45c482a505d60bbc18b861902c2047c291810716e618342b084f9056e022c3b38e19172e2e645718983140e37a40328069013e23f25ccc5a70edd2e5e54b897313e637a40328069013e238a5c8c2bd17120a9417482ef062e0b4c30c8161023e148c08384df0aee2dcc314829b0b7e18342b0855f0aaa13e44e589dd127a270c4f0895d05761dbc29885a11be6276405b80bf0bfe274c3348496971318640b0811f09c6148a5b9c11f02c202bc1438239057a15dc30c8b7309c61aaa5b9c161015e0a1c11c82bd00122dcc288810e96e70584057828704720af430c8b8916e62e440db8b8f971e2e325c8ca5f0b4e294a5c7c1b1053a3d3a5c6c1b11ec52dce5c4829b0c3216fc5b98161015e0a1c11c82a7063e087c2b084f9139627744e785a113b217fc2fd857b00b6021c3b59357171a0d0c4e388890b1a26244ed84ab0c1e35125c6cf970d623e6a02dc9cb00ae0edc1d6805b11a2027c1f191f7232e4f6c87a4b89853618642df8b7302c202bc1438239057a0c7c2b08b891396273c4e28b8700ae23440518029138e0d0c5c5d213053a46725c4c29b0c3216fc0b08b73015e0a1c11c82bd063e0c4c2af8b8914a6295402f8fbb1f263e147b88b6d087e19fc7d8870d04b63d1c1248a2e971315845c3805500be238c04f800900f204225c3cfbf053a3e125b9cb7302c2186414d893d129e252c28885bf12922d9c26f84e116e23eec7c9843f1f612dce0b080af050e08e415e80090996043a5b6ca5f14ba183c52a461982c20b24290861928e208e230cc5130012148430c810b05da043a45cc93b1286058c49f46bf92960d0c4a446198a261afc16485210c31222601681889013015402b89ca8e4f24ec464895106ba)) (q (ReplayFast.packedGroup 6 0x2ea41f580b704c215dc29c8535086e15041248ba11476074c233924c97530fac2ab805b0aba150429a91b1245a074c5d04ba3801204425d0c045001209246d4829302212e7e00482eb16152e7612489e896d353ec37048ab8aee22aa5acc57728052c26074814c94bf016c1ad847d0ab922e614082f504b922ae25e88aa914709f4058489b80b60d6c29c888587a60532435c0d32816035a424c7071e951e9e82e93ad002a3d2a3b6c577086614cc21a4769a0ba06bc7a5456b82e600442b54707835e005473845918b220632047c3ff0a12023c35c93b50e91148e0e881d32649146e20e8e1526a50ebe00d8173031a263a159cadb154a184c513429b881e10442ca423f81e202ba0f8c18d098a0a2caad41ab81aa2a8454d8927146e02f4abb4161870a02340b08ec31d8a0d7c08b4161811a05dc8658367022f29e42bf8a74811b26b44d8857d1335016e004808d00b6145c28c942902c207c42df81ab022e2a544ee805f171e3d6a0d5c05b0a32145c0b081f10b7e002428d9429011a252449e8b6716de3d6a08bc11700b6146428b816103e216fc00494290872023401e81ab22320ce42268b6f21f6449400b9411047e442a0d5c16103e2002402d94290a2e02340db89cb076e0eb487a411780b6023408b84531ebd045e046800900b6145c0b081f10a3216fc7ad9429171e38ec0d58f55008a3d3c7a68293022e088c43581cf048a36a20f8c05b0a32145c060416180120acc02dc05b023e02ca08bc1f1023e016c059850f0a361da402d851b1282145c2878a27022e0a6c2df411780b6146c4a08517142e02340e089c10b4e017c7ad408d80b602342cf8117036207044e0411780b6058408b42b38a361e9a08bc08d0362045c113859f00b615dc0048e3b03e20acc1d7862f0e0e0edc29191f28e0f016c0048fab0a470e7428a80b2875f167c71d800928520ebc1db84531f550ebe004942908a647ca159c08d0b3e07040d88e3b022e07c44ee85a113b20894113805b09f204841d382b30a1e146c4ea893d010e1cbc453818f0d0a0a7434389c513c20bbc1d0c5cd195d0ace2bb862f1f2d07c602d82b2822f016c0f881170567146429080b283e3023402d81b1075e27020b0c51f02c104862cf81bb075a38ea08bc08d00b6002408b80b30242147c28a838f073a07c49f49197076e3dfa0f8c1b11395045e08b86850a1e146c28b800928520234229844d03e21ac40d889dd1092043a0f8d1a12376471c1d384d11511045e0049429022e07c422991ba83e3143c21c808d0aee114c8d091d7036207c208bc22b045202340d8850f0a36145c0049429087213e42bb844d022e472c8d9919903e31aac0228019052606846cf93cc822f06c42bb833b022e46fc355829329a64a5208bc33b0362011408b9143234a49ac0bc919f1272468a08bc045036200641d393cd197625243ed87050286022c939872f034207c40cf408d823e016c059808d0a46045c02d82b3144e0aec2aa84f9001250a428b850f142e28843b4829b138206bc0d38fa9010e1db43978869114e212c342868716e628a418986f91f26170c2e683a10bbe288a046c2b30a46045c04685170a1e16fc383829b857e0a6a383c8b9011b045c02d82b3144e02342af85770c5e286c3838207037a1aec189831d031622142dc8a17105a16442f28a251426078c307834313ce457c0e99214910b14443b4470780b60acc50d85770a46045c3178a27011a157c2dd89c1105a06bc512860f16111aee1038619857e06f2159c11700b615dca7b82b3022e016c00486bb016650a428b8619044e2bd49078fbb035e0ea471d46bb80b605842dc46199f0a06bc5c48e3a8567148c08b808d041e186435d828b111206240c58a7d004e15ec2c788fd15b6100c257827511fa0acc27c87070cce221498a811b0e522a544ee885f8b6a0702383c70311fa0acc27c8009044e184c55294290a2e143c54a8ac300ae3dfc448844d099e3e0235dc05b01591866046820f00b61aec2bd86188d770234107805b0c3202341078523022e016c2c785910e0e29e442f86bb1146229c3af889b02c22a4244dc72f0566158427c808700ae23e43a8801b004e24bc37ec27301c51aee15984f900121bf442586bb15421a1411394290a2e143c5488abf0d1629745b982bf0b7e2e245b4485f8a460acc08b808d0ac213e425184a909622ac4550892f1132145c1458abf1522062401388f900ae20e442586bb0d0a1a2c1138a5d16d2212615f8b729073015c73d4707856613e442485db114e12bc25984ab0e5e248c535828b0a2e0624533802702362372291c08d00b613e44a08523022e255c383857b0b1e16444aa8947095e176a383c08d0a46016c107861983160a2c05645db84ea21243088e508a47023400481170bb616e42dd8511040e148c0de45db80b6250408b8957056a254404684f9001202cca1485170a1e252430c894f07fa0c4c18f831d031615ec2ed8865276a1ae435d868b044e25145c482bf16d1176e2ed88390b86078c49f461980b6250408b8957056a254404684f9015a02cc229828b0a1e253c30c8b73128a1a2c8e8822724b118664a483fd12ae15dc34286ab0d4a1ae417788a5072e03fc49e8201035e24fc42f8f70811b016c04685190165056616685b3041606fa08bc5190c31023602d84f90012) (q (ReplayFast.packedGroup 6 0xa3c1448d62875f016c1d78673898610240a643af85120a0c3398a0f051e24741d7805b051a0c741928035122a0534206840b0b32340a339c3af0466016c146828905060a3c684814d07f21034204840b0ce636242cc8d271b3e235c5118da30b02284a6d1c1f91dc22b640b189e69b3f343c02d87c9049202c46ab8455091603526a7c91b125a248c2c08aee9a4f349c6a788c49b3b356c6874d91806a028a14acd91052a3aea6ccc1fb03e627622a7c0090a9d358e02d8d629b23356c1298ef89887310c48e4d8b8b9e078a56cc325062a4dcc0f180650b862b626c4c02f082e00d26bcc5eb0b3135ce8c2817b21ad35c60e989e89adb28fca2688d88f933b5c77382271d7d0ebe6b683af05120a344c7823305060a3c33987c89adb35b4144828d131e08cc141828f0972130c01a8d708ce7159c204840b0b3219ea1d7cd6d05120a344c7828f04660a0c18e83250ce61f24206840b080e00bc1d74d71921e035467f8ea51d52089c75c4d6d851a0a3c48789311a120a24146898f051e0a0c11987c89ac3092c6aed07908ca41f23e4c05b029a15dc0c895390f913426144891499770d841b2908c8f93243c4c9805b029a06442a08539136e034467e89a90c7619de842905d044e4312119c05b0aee0a34141828f063a0c5433c866d0f921b4c1198993121e19dc498814d0a6a150429c89ab086e03444ad8cfd135218ec84290b317ce10744cb89a5054a18843524931881a10244678765803e266a33bc28d051e08cc3e48cbb0cda19e402d82830eca053420686768ecb243c4c985410a72034467e89a90c763aea33bc233051a32ec18e83250816101c1d7c1bd071326844d688cf131216f402c85a51d1908ce3e486d3197619b433b86790c1a15dc146828905060a3c133831d064a0c541d7838907f2156420684090816101c4988d2704661d946ab80d1016202b431085b9037e03ec07c86a51a11340e6938a31147e16047658151037a270a3b2cd0f016e356c24d8a31147e0d442c08764846710342048d271a1e102c2ac8e4f01aa340c6ab822519fa04f403e8d5b147628fc4f484a70b8a08ca6adc24d04923ba21c4c05b029a150429c80d10712247448589291ab302fc6aa438980b6053429c854119fa35546ab801d1a0a23641c483e70141355e6ab8eb29aab35545b08d579d4a05d47534d559aa62c8c8248d3782f641aa591c1731aa90ebe02d8a0f123634dc0a685410a7203445918a1f0c7641cc82e83af1d7534de20684090816349c5098d5714451f2665d866d0cee19e4146828905060a3c13383151a6e35642068409081624c43e48d271426288c6ab8a0e9ab3016c2bb814d032214d42a0853912662924068843719fa2adc6ac8389196629fc0118d0f04963aea6acc541130a0c9418a83e507ce078c0508a0b1206058c034801d1d291f2618a8267051e0a0c144828d0cf219dc3368cbb1a6e15642068409081624c469387c911361bec53f8ad51492355e2c08b608f9319dc65d831504ce0a3c1418289051a19e43368d37081a10244988d271a1e340c11287c914fe29246998b609a073b4c75f8d2d049628c2498c407081a0a3c49889248f9319b418a85590df6170c65584090816103465d86770c1a0a0c1338233081219b433c84a7096212b4537844f0ee508ce69380e30eba1d849a188690466340c51887c9147d340e6938b611a6605d446e89ed1a060b747324d3780b6264c487898f136e05140c8853f19561bec206840907a6102c4c588cf133626b416e81ef0962007c696870516c234dc11293c29aab05dc12591329aa7521c0b9817b2291353e010892292630a3c146890f0512246c4988621016124c6462831d064a24c46a381bd1225351e1cf81a502a201642d385bf1eb52e364e58b8d1529351651e8a21042a29626a1c1751d8d34fe0ba8ec09a7b007c4674d379dda0d7c7774d3382ea3b641af8eda9a5b3b14a448ec29a1f343c7604d27803a008c46e4d238a761a92256c4ad096229aa689c29d1dd5344665a8eed1dde0d7c77a4cb5996a0d941b391949a1334244e28a2f149e05440118ec11da6092c75f4d099a1234140118215138e0544a434d099a1205444e182151a1f3b5c0ba8ef49a133b547604d059326008c5184cff932602f44d44ccb893233f46688cca99fb33f451d80b912f533f605d80bd12d13346843909906ce3ab2665c49915fe266c5378cb3209e05cc7564cbb8cee19e4146828f005e00d420b8cbb0701331e03d93729977016c01a802f082e053419283e726cd32ce832907308ca41a2621c90f02c6245a5f6c0d109312f565ea8503179d2f9e14c8531053a2efe09694fb0db92ea62978531156d212630982750cc51e9602283390a8214e43d28bbf07d62ea406b905d2182074c4244ba98a6a150429c8ba8977f14d42a08539177e2ea406b4bbf8f4a011419c8fd520ba07444244ba980120984069828104ba0ba40884ba185d250223d2c5390a8214d405b826117521e945df8ba1202246c45d183e5052607943a189f7017e27a25dfc1d103a6409c1f290468f4b2ea405b82610aee14e429a84370a821e941248ba11476074423390348f4b2ea42bb85390a6a10dc2a0804520222e8c8e481d105261e949f74ba98aee14e429a84370a8201141f58ba9177e2e8c8e491d305264fbc0e987a4977f) (ReplayFast.packedGroup 6 0xc741678b250d0502d62b492cb0d9a146429080b4845b3ea40d88f5482cb059433e861d0af105963578659064a0c74133828f05120a3414185ff0bfa16c42d985c30af21874ab5867b0abe127c25c84bf0d9a4b7c34286950c161a6c37e81650a9608b462b8bb518b6317c6338c4f18c2319415582d503e60fec27e83430a4e107470a879e845b15441168c83190a3234643851b191515465e98be317b22f2c5f0851b87f60d0c28d422d83e605441168ca11936329c6528c9f083a0d0c87b422d842a364c116454b828a2d345a28b2f16a2054410a8d8e82cb2cc40b2854b0aa22ca431d8db31ce92ca60a28b29168e2d2c0a8841d1b411546158852d0dfe15440f98893165a31d46378c7107f60d0c9a94b2d8dfe0b6c70f95748aa31bfc2a886df116a22dc93c81eb165a2cde59b84fd0a062f5a59bcbd109f62f32596c6ff106e0fec55d8bac8aa30b6c1708bb68a9714b437f8b370dbe22d42a58b2d17662ec427e83fb106d152e0a2854b0aa22ce459f8b410686300a596c1f30a5a2cdc36f88b70dfe49e41558b3b00462cb259bc2db05c23122596c52d0dfe1b7c45888b70ebe49e407082ab017a31220b2c6ff165a07cc0b28c6318ba2d0c629852909fa0fec0a282db05561e7a596c6ff17762f3c5ea8b2d17b60b841fd81451c01059615881f302a205946398c8916920b6c29481451cf5059637f82e102ca328c64e8b4f0a5213f41fd81450f3d059610a90df21da439421f842102ca185a598c6ff166231ec62c8b55192e2f1c0a281f302a208b2598c6ff0a5a2cc46258c51175e2cf417082ab03e605149ea4b3196622f0c5dc8bc5180a2f22598c2b103e605445ab8b3118f22cdc5a94b5798fa2d5c59bc14511252cc6296841d2256368431d8c6d05b639ea37ec6fd16612cd601180e2966330245ff8c37186a30946078c19185e085420e834323311bf637e8c0118262fc460a8c0b180a305a37ec6ff16622cdc6138bab183a30c45fb81450046140c1fd8529255e1bf2598c6ff0a5a2fcc1fd8b3507f61bfc1a1850318062cc4603814526a5300e29686ff05c218ec712938697e7306c60f8c03181a2fcc602c41d0c7608548e44b35980a2cd461482e10c76051427e9386a7cf140ca5c53cd8dfe14b431d938699eb1a7c67a46238512188c11c53c385ce1b723b3c76701114f062748672a77312dc25c9532a76f15642b38494a51700fc94553b3882205329d8c35f13354e863019516a733180ca9e4b0589221824582870ca717194c32882ef2a014a9e02484ee8e231c44953472983ea1ca232fc6af258e4a5c30386e312721a9c26582930cbe4b42582cd65160a33ea287c50f02994e0e21c8430a6f70394068537187ca2212926c05b06b6393c2b6814c9a2b103492647e788ca1f9c1ab92910c263452063cbbd018e1d663ac8880a6d319a422a536780324ec29b1c4f1086d4d46000829d04c94d2e9e78c8e80df159c9a5403b8076020c037871280a7014c0385341890e10dc2198e4f0a6a143c6b2814ca6030aa410a870b0f7e0a7a972c1f305620c42971c26d017a037a448c50700aa0adc44852dd83ea143439452d985d60e5a349c2bd0d254b5e34b935ca57f14d494ac40702994a4e261867ea4bf12fca96525d86260c7c0f052598082543a33cc6030cf211449e0524d80f65112587c227002a06bc587524184024dc40c4523f83a6507a90ac27d04ba475e18982388137083404d51d1841a027a8e3c035005e105c1c051bfa8f202c28d0c3b70376210a8cec3a72a0945de08582ed021d04160829572a2b70c7c192823881ef039405780b1023a03dc11c827d01a10d2e1b081730695452e14e81a2a27711f4a62415f82ea057a88cd1192152122490e5119890e122c84a508d889e118a823c4bb015d409e72781908ac314d41f7856109ed37ce2968df2970714b45c150118e9a0b6429780bb1fef50b43ad4cef841e09fc07f44eba5c613ac16780b28e531ca402a8cee9f571b8c2ea4f5f8e020b64a004f4588063772773c02926513b5603c8d6a9cf71bfc154868d27a915262bf8549166539c614581889ccf007c13684b101c139962b384b906b60fd2722c5b91c8a16f2731c341067e395e29b84f696fb36dc5be8b1a9ca7005c01f92d89ca316642ca82011c9b0a3407f4aff9bca21b49e880df01c6007c57f4c3f8c0a30fa725c6ff0b8a0ff49c34e4982861434a27884a9c8f12a41a193509c5f163441e4e2984ea199a710c6210d05386e0fe857d2625384e02b88909c1719bc0a64df58d0a37d2700c52925b937fe33a814c9beb209426a4df38c6a1b726f6c6210cfd379e28e85b10795358e18e8d629bbb01a40f78090909302e413680e0895712ac4244dd3883a149c7314dc1851e131c993477d9b2a1fbc3be42ed85da04f22e9c5d303c90c0e18182ff1b81373628b840f0299372e2098e52970b131c147867e970718ec36e4b1d963a2e0c59680bf16512e0e05c80bb17752c765c28b1d017a2e0a2efc3fd0bbd372632293109637101458d4d7d9b9235f48854dc9836206bc7cf4dc59056368a6dcc5bb1b7136ee25d814c9b73101c9b14da3817603822e0c39f0b4e0d0c2e08f929b3f101c1944d63863e0622684d17f1fed340e268928a8d171a2c0d04751881a1d421d7c227143d08ce1d78557046615dc29c8535086e)))) (q (q (ReplayFast.packedGroup 6 0x28766ff85fc943300843944a15897227f49cc86450ee527f62888533029917a635e95370b7617a44fe8411067e2fe24fecdb12731279619386a68703130c1c045f388d2094c51d45e9aa6e1af42dd84110c0618a49d082890af2016c4f293991c7e0bbc15e80ff0be617a44fe814d0cd653c24fec55714a12796301857900b654dc35e85bb082218a44f286a713e313b4080814d098e02ba4f2c6032a6e1af42dd84110c524e841448537029a19d433589e50dd617a411b80fe93cb54842fe49d189da05322f1c1f70802178a4e4c02311e72cec78081751db11f7673e84b30fb9052e00b814a89bf137c2268430882727f44798413282526ee79381b71fc9186e113861b2541269e3238cdc934710449f2499fa4b20764abd879c9333205c964834c932b182421b4991a0c6259e00b8f3c91e31604a4248e784020bc40f148e18cd253cc58186e704b519562488b03195e1952466d45324ce48fa416c4d11aed1fc61a093ca8e6b1cd49428063069e044c71e443b8a0610ea37ed30b0eb51bbe3778bfd05563152377c2b9056a0abc5f746d98aae157ca1f46c988061f4234dc4030b6510ee1fd843a8cdb18543b745b38a5a1bca290c5210b6614142838b788b6714845bb850d1999148628185090a162dea21dc34307710a3e15086a685070c6c48a80b585060b0c05a831b06820cf41c086fd0a320a3c21d8521006602c44028dc1091e02cc07c80d704b20a92290c283058610ec2908681062a0a92290c2112af20a3c2aa8283058610ec36680b50aea19b437786c905d254e221dc28f0a4a02d41a085190dfa0cf41c08283067e1fc418d85b30d0a294434f843b0d7a333c2ff85f90a8207a419282110b8614e434080330c66148434d899514d91a6e0198575119a1b644e487f5133e27c44708a8314e20ac4138814707fe128434d46d9895220b436c83fb0806239a466c50309f62a2a416c33d13762d044f246d98dfe1b6471688b5119a1f260a388368a43285450e8a19145a259c25483fb0a0638b221dc0b5068223c2147c0b5029a14841a08519063602ca141c0b500162444141899902990a0e4e889110dfa02d419e8381050600cc108828f16850a0e488828f0d02274430680b5067e1fc41a0851905061bf421d8575067a0ccc3e4882d0476191c51989a3132234b24d1c5250aea0ccc4d1841f14e63c224d1c33d02f60d944d389a31c06381434a4a339e0243e48f68011008a4bd43d793bd14e6482a147c0b50682244428c831b051e02c24e8c0b506822444478c519063615a405845198c42146422a47f18a3a1fc2141c9110dfa10ec05a833d07020c6c2d98a3313a20a0c3418b47042200cc59e4283851e0a0c4784b47922217fc363814d016a2d0e00586c9105a0bcc29a81108b67082c2d985fe93a328cc4e88151143a0d0c50c49d193a20d0c4e64a33934e0d0c4d14991867a0d941b390f291e30cf48e38b3d11e22642416c9111466053405a800b105a2c962a08110905b02d44888a33029a0c6c5928e6310592c962ba8a5114e714d43564a518dca1ba434083250bf928ce05a800b1333144c290810e905b20b44028b25016120b62ba800b0cae14f45a347c9867a344221dc0b5067a24441c0831b14a228544cc8a33042a10ec2b4882d238e267c6a98aef1a7e1f2221dc0b5067a24441c0831b142a29444cc8a33042a0aa43108a6d0dfa183419e8381142a28cc13483410aea0cfc4cf8d5314e617fc2d885b30d8e1fd44e4814d02a2149486f8d8f045e43948718d9308764ce46c64a73933e081410889f10066058c76b4999816a0cf448883810636285452882a905065054341864715060b6c4cc820b040a27240c989f0933302d418d8a150dfa267c138864914e2191c541852d0c1a18cc2ff85fd0b66170c4e486e102a24e0445746fd841e1bf2488c31b122923c619e8b3d1a5a23c44884995867a27445a089a691e30cf465a8023133208544ca46f38dfe4e1a05ac0b506370b2431140b5816a08cc02d8577122a1a04710814d016202cc379831b0a7a195c06482f304b50c6e11989150d02016c0a68e2101661bcc29286830c1a2d0c1f283810636286c5148a1312ca1bfc0a08695142e16c41ef83c08637016c0a682330d020f943798e210a4a0e0455d85390a6a0f7c18d87f18b620f0218dc5770cae170c167863304662cfc0ac805b063617fc3678211265a1a1401980b716922d344008b4f1696275454488f10fe229ca5a7ca6b1682273a5a6c8af0eea1b644c28a0b1b5a240a5a5c4fb1002209c26a841d13a62a1c53788ed0fe3054402c8b8f0fe12d264db89a513522cdc4d5895b13160b9420e84cc863708cc00485e9063604425a3c53302212d1637f81410d292d0e05982cf001217f42fc83170d7a0a9419481108de70b3c00486e50a6e150c37993a29683054459e4b3f841e062a364c5ff0d9203fa59ecb3b1a5a0d9c1b0910896773b0c87c817721952ce619b833521e52cc61a1850325592cbe73f8e8b02ea3a02595c6ff27a92ca625484b116552c963109422900b131c14786808dfb0a340c5469b8dfe0b94296879e8d2b0fec2818e468cfb140c2548831100a1fc230ed0cb21a60d7c866455186be3aaa2a5cfdb02e63a6228dc1651ae63b920b2c17302ea3c6205ac0b5266e059205ac165259615e43008569016a) (q (ReplayFast.packedGroup 6 0xba435685350256102c705828282574d7402d85770cae08cc05a80b704b60ba435685350ce60d6c169932d02da030459b8ba902820c6c31986850b3204ac2b38407081a1a0c71080330d7a10f45a181bf0dfe4f0c54f93450b8a2c0a095d35d00b615dc356853506362d2205ac0090b1a4d740608b37016a01fc2068065063608cc2bb86570c66016c3428b470256390c29a8b49922a0532095cba902820ba407f820915a604ac5148a0b15aa27843bd827105c61c149724b47881a0a0c108866f01fe053417485351c852cde02d8fab08160a0c33485e50da116365d4935d046615dc32b863300b60024342835106b619cc29a86ad05d2096c08580d315a62adc50582e3025a1ddc411847309420b160538aa6816b4d74060858d02da2ea40a0831b046618cc02d80090d0a079c59b839d058a1a7c9e08567081a166401986831c422d0c37f82e7278602d445a93450ef62c0c6d685c511e92d0e54b8a7f154e2d061a18890966f2ea40a0935d01820c6c319868515a628a45058ad504e20b8c382812d0ef64b944f08b1d8b6e07022c6c05b08160a0c334858d0da20d6c2d882c49607279c4c58b0303f607cc4ff815913792c0e4f5957513152bfe4f088b38326282a060d35d046615dc32b805b0d4e1a94174825b01a6131c95f85770cae4d7411986a705d2096c05b86a50c661a14060810115e622cc56989e112b21c245714af392e62a5c569cba905ce2efa2d3c5a50b4e2b3a535ca6b13e52a7e4d68a7513b22d045114a8b881a00ca3c5c5eb0f1529ae4c589e7137a234c6a38a069433410c79a83b7203922ce4ae89830e1224da450c4550165207625484a315351e2e02d8fab03c214d4379c3d70299188e284850b12ad17a61db8b99165e0ece01088d0816b18cc21e86e30de621f433582330bd20d6c01b86850d82188c45080b51f560804019878b0d3e207444883b3150a25cc4718a97151212a420184fb1c5920764d089a5145a2cdc4d489b707f622ca3c5c87d016a3eac10081e90dc618cc342881d0f1622441fd89a5145a26a44db8503116712a42d948a181fe0bc49fb8faa903b1b8c43e86330d0a07a405a8fab076608043c540b58bde02d23c5c973150e2a5c52989a1142e05042978b2c887b18cc2f4823b0c0610cc01b86850f1610f4323862925ae1a6e34c8ba2887b0d6c379881d087a2a1468e83b2887b0d0c254843d12e62a1c4718a9702821a6a40ed24906be48821d9c3fb06862a6c4748977153e2a9c25181470a5e4f0c2d988b3076621a46f2478ba3fa481c87e915d067649a2379ca6714d623744b78a6f14fe140c0a383ff0a5e128437945e986b6180c02d803701ae17a498d86570ca61b94373866b029a0fe4205881d14ce29ac46e8a3112de29bc53a8503028e02fc29784a10e0a423c85c90b520de41643ca80190b4a1e2a40ec00914e222840ff881c9143002430188a1143200c4052862f15071a5c34c811094e3006c0c68dc11a4e24c44874a19831a34b428d8388914302bc00482331b8200cc0c58201103b01fc35fd4d703cd1ad654a89cb25ba25222f4c60d0bd2063400d80310516201459f818b0c5a07a410380a50d7e1ad454289cb11c6252420185070e511ad61fd86b5139e23a44a5881b8a161ca235ac3fb0686140c2548445103a206c66c86b506e22284049880900b224f2450c8f50afa23e2376c7050e062b2a35fca67138e29ac46e896f128e29bc53a85070a5e12842d288a08bd3035c1ad80330bd220143168287014a4c9c24f81c10dda29c435f8a3112de356453746bf91221afc28583fb0686273c50c88e894e3035c4b98a871ab228d2448cb3d112205ec0b99158912329cc78046ed933626844d2895b119e26a44d8893b13120fec2978703112117a601980d70bd2266c4d089a5119e2c744878343003e3aaa2f4c0d714e10b1600483f51c4e079a144c2f905d61a9a01bc6030d7a18a49d082890bd20b14376803694e734cc696438185ba0b8462240378d7a16e43018629006e19d41c08a6d0c06016c2bc4a6d880e4afc0c89398945b05040a38af292a70ba412e40378d7a254c9d086030c520a2434085b9006e1aac1cc8900806f28b430186bd0c524e8414489530d02127c2ab956929de20141c085e9058a167c177814f01fe1bec10485c30af200dc057825d2ab203e45368a719a4e29446ce8cfd123929b64c988cf135a243c1368afe94a3349c6ab4a33849a324a516c6bd0c064e6431493a10512254c34085670abe16e427a83c2943b01a481d49538c061af4314866b0b720e044a986e50af2016c94a4a158246115c67e80bf1239254e30186bd0c5219ac2dc939909c64afa480c55f0ace0f0a3b7c6ff0d9314c434a4555828e128c3644381867a0cfc9d085e9058a180c35e86290512167c30686850dda16e450e8a2d267a0e04984857b29da19d42cc80ff07060f0c5cd81e9003613e42aa851f0df6170c6d2806512021acc3b788a512a621a42ee490195a62df448043818c061af431493a1051217a416286ed0b722874516833d07020d0450a800b067e0f0c2af84e30a3e042c5cd8033015e28cc3408dc101924c6a519c33d067e5012516c33f17f24e6250ec6bd0c0618a49d082890bd20b1437684070b711bb635e860304160c9c07f86ab0d4e1bac37686e709c628742b385f10d01) (ReplayFast.packedGroup 6 0x88411383a30b5e00dcaaf81c11f7a1f240d7922b13c21dfc56945af828239dc7e181af283e523c2d5c1cb26da56021d1c04503624ae4a7385af0b5649ac0e583a326252d2605a857701821ab426586a70d5e436c7bb8b0f232200dc8c6871f075a51a44294b1396262d1e7b0801722012c4e00a80191f312bce2bb8433246e0114265883490470cec19c92368a0f15dca6a40c1810e03042838823149228ec5178be7142a2b8e00488b7814e0422457c2270cc5208e2bb85070d5a132c35380c10872021c05a868504c202dc43580d30502130412e8ded05a62ea40a08ad3025a2adc5058a6315be1ddc70c8703094a4d5c411847125a2204c3d88219055209d46c386630396089c86d4507816a141c222c44501ad141e14980c1010e2ea40a080b50d0a09845248a3b0dfe0b9c9e188b5116e1dec0868a150152283c6f492b50a0d186e053810a8a0f019486d8221044a0a8c93c81e9039a07844f443b184420894595410d84c22b4c52440c1810e02d411d82df01ae030455b80bf20e608f41d88293156e10e45d4812d0c7a1dd43bb90b3276a4d5c283860d0c3618840868ade8c3715dc34286a515c604040c789588a0f41742bb90c50cee378c30d84cb29010ec60048a63042a359c51440c197521a149e188af262a0304569410d894a198a060c439017202fc124892921b602a450f8227044a464422780a7297e45844a694670a16022a043c0b50d0a25ec4c280c104c225a41708b8311621d7c043890b094e4b8a043c0b5130a021c4bb80c10a0e2bcc4bd868504c225a41708b83116e18ec37f8577098202a44b28269162609241d890db1bc245c411382250f92043493c86a5273207a40d382c325d12c4e130896904d2360c839905d044a49e40e581a702de258c4ae895b05164b621d8c97b04c225a431d824908ce436c1d88227089e0432579c97b04c225a431d908519fa242c2608a4d2362119c31e83b0949b454402d8e4f029a1e941ec91bc8a0f25ec3428985016a0304130896905c22e0c45b863b010e25dc37f857700121a9c4b6850719fa242c0548965055209a410a8dfd22a243bc93c81e9034e05bc4ae895b02b239c4013897f03fa232a3e4c05b1625141e004896d04c225a484282151ace2592060c08712ee261437f897b0a5a02d42bb80090d0a02dc43580d701a6258c11d828109820b944a986a70d5a25b46f684cb130218d42528df3116222dc9ab882308e203048a881d30326474c4ae84d582b21752060d2d110261ec410c82750552198c6d9822724f2072c86d4087930a25ec05a8577087210cc06080870d5a25f420e83b104c211169798952876325ec06b89690c764724162d181049242ca060c98512f602d42bb86850d4e260c060823312a6035c4b482e10c762e0c45788b1276a1d7c162860d0c2a51cc4b242c592a625a44c184a1087215dc086862f031e24dc05292e3121503064c1843912f615dc31489810c1e18d4060810d1742035a086d1d523220984862824912d10306069890b04c233f4862408792f612844c286ff0a5a02d400486850d3e25b416d80c1130218d46f988af116222d498a934f26ae1d7c2558965010e034c485826119fa09ec06f40878592016c14380a5047224dc30686bd02860ab42838837010e11141fc83b1079625ca060c98500121a7c4b6897b016a08cc086863b018225a2086c31b12ca002434f896d0aee10e4219897b016a043406b8969042a42148e48cfd08ce242c8d8811b900a50846e0410d80121a7c4b68233016a0306130825d10d6034c189831712c62e1435e81bf0326257205ac57700121a14319865726ba08cc060831b016a25ec4c2852d0dfe04344bb84a102361a7c4b682db0dba22d448a853500b64afc0a6897307f2103428187c91195046e25089850a5a15dc34286ad12fa0ba427d841d04b6135405b8e611051043605a898512f614b4060935d046615dc32b86330012043435682e904b6042c05380d2821b12fc37f831b12ca016c00486850d3e14d495f896d029a25cc16d82a90816103436e897f119622bc45b81fd028e4c5493c811b04e624dc053890a816b03049ae82330aee195c319805b0d0a02d4178825b016e034c263810d15e60b1429a8673029a102c5268ad3154d293606984c7046638842cc957304020622162c6330aee195c9ae8233018202d4178825b01a6131c0868af3016e0024342810b15a60b12086c2f104b602dc02d85770d0a0fe40a685350d5a0b0c0868a4d15a62b54202890295e715dc32b935d046602d4178825b016e050406086330d0a2bcc35682c3149a2b4c55b8ac715aa2cde25084fb0e0a374a579c57726ba195c11980b505e2096c06984c7016e2ea40a080c10c66016c342869f0a6a4afc0a6840b15a62bcc55b8a6315aa140c25082d90e0a32b22c6c3cf07a2079205ad35d018208cc2bb865700b602d418986c10586096c35680d30a6a131c2b48673029a102c2cc80e51ac502d65d480c126ba08cc2bb86570c6600243428b37016a2d1c34f82e904b603fc08580b701a616345698ac7141626dc171820d025a01fc3ba81e7104e0e3426b84fb05892d1e9ae80c1166e016c2bb80090d5a14d4339835b12220534206807f168713d40f3443d89422074537412b8a0e140c4a440b581824d7411985770cae016c05a80b704b6))) (q (ReplayFast.packedGroup 6 0x1a8c21b906920921a64149805b016a087c317862b087212fc210902710161c5483240b584361ebc3d592c924e610845788439006e41b2043c577016a03041208217156e021c1308a3b0496093431b8ab104660b9c50f831b0d4e1a941499473099618942199069084a086a173c261147609341259049118615dc10a8a57044e41c461f906905ce1a94265871c85cf412400486af0d3e1af483681790362419c9c88c22810f021c10b8ab705ce2ea405a85770d0a02dc43580d701a627dc14089530d4e295c0c9812d13a61dec0ac88b5155a171436f4329941618d45014217848203040438ba9016a1354130871f0e360ca430f863b042e087c2f1860d08ba1a7c3108a3d146e128420e84fb1bea2054221445d84c21c7c38d861f0c76085c10f85e30c1a0a4c5d485770d0a1a943178a450b5e12fc22f860d187e117222fc775276a063c080894288bb10e4265863b05ce09843428779276a385c3ae845f08ba425a3bcc261031e250c0538a1519662bdc098475d8c761bfc0a0875d0ef21f442868943014e2474139874c8ef3016c1fc89d0842f18ec37f82930e3e1c6c1198ba90282016c2bb8685141e085ca39831b0c4a1eac30686a5148a28dc93985af0a0a12843bc87d107f227c23bcc4a10a0a4ed49a786b308862bc46c0461f84c21c7c38d82330aee2924125824d0c3e28a4a39831b0c4a1a9421985af1965187e8248577043e089c8388c3f122a32cc08d85af016214643524329818202d426a82610e3e1c6c12085770d4e0c6c1948a4914c608545144329818202d426a82610e3e1c6c2bb86ad0d4e0c6c0438ba902821bfc31d85e30c1a188451b89150166187c20483288c3f016c5188695257e28d22f1c233122a19fa26ac0c1010e2ea405a85770d0a02dc43580d701a60a044a9825d0d4e0b4c189831709aa1af40df861f100a1e9c3bc831b0bc628423bcc7a70282087c2f189eb138a07ac15887791c0e2cac45a82710ef6265c6d68189004e236a3bcc9eb0b8617149ba8a5a8bc71bfc2bd8141025a1de470c877b0e5621a445a86df0f7e2c0c4de81891112009c2c7801b13da234c4ff85e303ea100c0db80928f7f170c0c985c526ea27623d3caff14c5187e3df861f0c6a22cc531461f94ba064c50144d5816a035c069828104ba0c5c169895310d602dc0608087175205045c2921510a655cc0c4861f0dfe18d452e8a0309aa26c230fc14114c6282c56f89b70e0613560f6942d2ae9090606080871752050405a868504821354232861f10d6035c069823b0502254c12e8313062e1e9c3e492150c7a55cc4114853945218d45124823a28e43940c48ef3104605cc4db48238c6a297450189b1144a074c0e58b2c8f9302d404381411752030412084d50c3e21ac06980d704760a044a9825d06260c5c3d385770d4e119435e81bf0f7e1f2461f91c28f9306c461f90e48f7f278431a89da8f4f15dc3538465066e1a142638b85063637b435e8433238606fc8729147036227844e289bd1382074c0e58b2d19b5187e232846d0aee098483e871f08661c6c25f8233187e19fa26ac2410182021c05a805b0aee1354130861f06b61c7c38d82330b5e4a4c339811b0d4a1af41ec8a1520fe05e483d471f8c6a18e4524471b95be18ec520461f84c215dc83c861f08d2285452491a90c6a10cc52080a9100a55fc5c244d58482030405a857710d6035c069828112a6097435386ad06260c5c38f90e109aa282c31a8a03170a1af48d681bf036226f226ad14500b6074c0e891af200a0fac1eb8b088483030405a857704821c6c43580d701a627dc14089530d4e1ab452b871f228a064c0e989d309aa46ba38dcab70aee098451d86370c3e2ac41ad85af0466130c41e86a51bda508418d94408c3f41e412991448b5f0d6c26187c88b5706f44e943b18c1a188431280a71566287c4a68269056a187c0c742c581d2034a120c8c324f504361429472818302d40609151010e0b1408680d7210a02fc1208cfd12522ea43428ab7278622c49ab83b1149a46c431e8d4b23910ec624f84c5098e0d6c5378ab12362468c1af8664858b030405a810d01ae42140438a3b142a18f48e4846723620d6c2628a4c8447029c4a1410d816a0304043868504c2034c140825d05a6254c05b8ba900122b4c096810914c61dd405287bf14520aa414f40c1810e02d40608223058a1114149857708662ea43428261021a292451b8a3b142a4f0c45a877b1bd20ec4233841d147a1c7c95a917087634ad48c042c5810e2ea434280b50182088c149823b01ae16ac05f8ab7278622d43bd824921b615dc21982c505be05046f483b1002a3dda1d8c04106761c6c64a929703b207341d8821a8b5715dc21982c50d0a0e8c56984f5156e2a9c20e8ac68a0f1e948544223816a15dc04382230476035c3568009021213d42838a57017e0e8a283c215074602e405f8929014a287a1d1c7a72151088e28380b5044603042bb8433104615cc58994971f59088e05a80c10aee1ab42838af30866208c043804516262d2497a87930f461ebc4298219043a0e8c6da82d9055215dc35386af175216bc35e913f04463fa42d5471f86b613143e445ab808a0504a4785ab033d16be7b0871f22710e8e5d485770d5a132c02292f50f5e087416c82190552087c42987a30f261a9c35781410d0a) (q (ReplayFast.packedGroup 6 0x223c11292788a57258c05d891687630b1426a80bb1302258c1d8897e89ab24bc4968917076315fc89881d321a50b166ab904902ee415210bc95b121e02ec48789b10fba4de40464125810e0bd402d825b04ba034c3728b08816b021c02d80b501ae034c17a828104ba1b9409282c50299049604380b501ae0bd4069828104ba1b8c10b897b05ea0974319864715620ec44fb82e307f21c0c0a0812501fe062415389a904f20c1439192790e56223c14d84d5155a4bbc2048a6e89ab55e465b88ed14de00846ee429b8b3610542cb412593ee049414d89a908ba117c2fb859688bf10840e881d91ae51086210817702f63f5a22ec009012e01fa212c1d103b24612210cfe302e63fe214dc31f13ee25ec0048cef041a081c0c68aad11da01fc4e9829b00d22a1c2de85a500b23cca092c31f13ee393c11d897b001210840b68cef041a0634476807f0b2a01a41ae8e95024a3a6a210c9f7081626a45588aad0b2e15fc78c81d31dc10ec61fc823b0392079447381e3040608140328409135207a44768aad14de09e40c084af004231ac2a4426384c610847f7426383a207648a6421b8012117210bd5730169069e1d881e2818307944fb40b592f6021c02d8577001202d452b821701821b9437386e304b628ec32981a7017224a42638dc1029a086c0048263229a10940f189f703b23fbc22ec09500fd10968a6800901320ec403f89f703b23fba131c97b017224a4004842503c627dc0b181d103a626a4131900e884b002404c83b113ee01fc0e8842183a6403a1d8c09904020ebe2048032834f085c04380c10dce096c51d86e312f602d452b82d9034e412c830908103a627dc0f181ff0402080c10289d3135223b455681b1035a09ac0ba81c6834f02d452b85770182085c04386e704b6194c51d8215143e0c6c55986ab0b5e25ec0048685034e08f40848141058e08e407f80ab0c1a07a454d85051ebd069e26590650c7a4bac83440c1842e02d452b897b0282021c004868504c228ec0608ab117461a5c55983af0762085450f810909ea0b1c0528239125202ac306826d153600dc1d185050382092c7af89d3034e41221d8c685016a0304558808717461a5c1d78a5715660abc2d7897b20f2132c16c8685053e13d43e1907b0ef64a1c09443af94ae2acc1578261147625ec2bb80b912522e1430683af07622a6c3178505014a1adc6cd894c875f25ec1308a3b017224a452b80090437085450f80a50211030610b80b5010e002410d80c10d2e0442060c65904c228ec52b857715660ebc50f862b042a184406043af8cb20024173421b8cb2085c05a808700122e8c34b83af05ce2acc32c85770436287a1d7c2611476295c0048215143e0b9e08482418aee0b1c9dd8238842f25ec05a8a5705b205040438315064a0c7413382331562085c4948241143e09f41428cfd13520c1417382ab0b550c160f681fb13ee362c55642e789661c0c6f84241842e24a41198ab10e060c9418a897b016a295c16c808705520904130827f0c661b8c4d481e313ee07b4736857b0afe160c5568cb714dd090610f8217125208cc55880b514ae021c2bb8a3b19fa08545d186971566086e3158ce6842f08cc55880b514ae021c2bb8281050e28ec3298a1f042a2e8c34b8ab30c56184484180c1a29e094c8ea40b5810e1a6455980b5042e086c67e8929048208cc14380c0848302d404386991566085c10d8cfd12521834351800928e6287c30a861b1535085e05a897b010e0bbc3518aab0a561a6455984ff0d0a0904558823304b628ec67e82df1252095c50f82b504d2085a12bc009014a042a120c0b512f6021c17786a3155614ac34c8ab309fe1a141208a3b19fa0b7c137892904ae085c15a82bb143e02944a642178e02050435b889d1152386493c812f03d201940e6821684af1c040a082870516287c4d482b50d6e22744548e1924f204bc0f681f300ca27dc97089d284831a64559870105de0504130932d04b609fc31986e30d26078c13382811352287c4fb8929056a0b8c0f6938f1add086e130932d0c8e1a4c060cab10c22287a05ac97b010e1a8c55586991566030410d8a3b0c1a02d416f852b09fe1a1409687750eee4ed441387b90d6e1acc26b830502f2095a10dc08712f6030451d80b50d322acc35180092106086c50f947304662ac4085860f01562a6a10dd0830d46418434c8ab30526230c02d8009043e18445588915046619fc4ba86e320f64204022950681831a8c5558699156613fc17781410aee1a14130932d04b6191c371869303c6099c5588a1f0c5627dc30882b505c60b9c83840b585be08ec3518aab0d322acc27f8577086e0bbc0a088c30d0a030405a823d0436090450f8677056a1b8c17382270c2a1eec82942e78e021adc85f88a903a649e44fb81e903c509062bb947304660a1c1428653156224a44d4905d02ea1f7210dc52b156613fc149860d048204b410d87750f564ed441392730d6e135c15c8045034109063068ab30e0205042bb821f056a18ac35b8233113a22a470c9279026207a40e58065042f03fc92e89f6816b15dc35184370d320a4c839904920d2194c1198217016a087caa2862e842f41248389473075d03062bb86a3086e1a6455982930496412483480c120e2089c9508a1f0f5e51cc96482330842183c55840c18aee) (ReplayFast.packedGroup 6 0x2a5427e8dd308aa2a92120c08701ae0bd4069828104ba191c0988125016a002434286970d462b8c203824102260422120c2d901ae034c14083f904be260c552895715b62a540a0852f0a060904381882f144e4d5c255425f85b2035c0698281065a097c2978981126e25cc2058409048225fc4b789650b420b9e2be85da84bf035c0698281016e0fe400482e7065a097c0a08309130225dc4b286a90c1e376a16cc4a509422a8212fc701065a154c417883704be4d5c45382d913021aa44b242d9825a0bfc16c8b6d0d6d0cb62828509150904c604386330262035c45c80d2826318f4098423d880e102c2dc41318c6609840928e4f016a021c1a58349026208f42328261001232ac20689e900fe07447e5423d869609840048cab081a27a403f81d11f9d04c646081251c9e178c05a4125816a021c2bb812501ae04c411e835b065a131c3cb865306960e541a488c109ce178e2f9846d220e47741d891a889cf15dc3cb834b069228c426084c709ce425c845836101e23ac2273ca370aee119420e9087147a10fc34b8629213d0e562bb84c70ca61e5c1ad834b09820e5484290a1216642441d184e701e207c414a859b164614de1b0899a89cf28c451b8343083a28d41cc8a3c872b13042bb879709ce444491191e723620cec9768019049248745188a37008a0d0c20e839489cf15dc3cb833708ce44ac8e4920107630064a3f434b99660d2c8b8846723010cb61968086869711a423691668693092c1298d5c847b04c4043805b098a06420d5ccb31ac20e8a098c08700b608f4098835b06ee409a098c5e3010e049411e83b10af602d410b80d70356166c1a4834b094a04c21a5c3490bc608f40d58595010e04941d880b5042e035c29b834b09ce32ca29bc5e3047a06ac2ca8087024a0ec405a821701ae42146ae84e798721734a02434b849632ac2e68a0303a64302098c16d0c7209bc84290730cca09144418e190fba242c29781310d6601040e8878e8693049448e85e3148209ec05a84a712d214bc0d5823d0b36165410780870762085c1968557195617344f486fb07ea0b8c18a8065031204c400d929d0eed0cb602d81908357178c0438125047a0ec42bd80b5042e035c02d8685065a0d2c34b86a30a6e053424f84bd06fe06ac48e8a41146e2914517827b055e14143078e68835715dc3148cb30c360a5430f84e7154206ac552863902e6184485083492121139e30d84e7087e092c848461fa106092c862434b816a049410b8087047a0ec406b832d1966178c2bd805b0012187c4ba839d097a0dfc1cf834b0c361b7c20e892b0d3e2afa36fcaa1124e1a7e31c826f0fb90d2e6598a3d146e02c420e821f20a6425c845834b1d61187e02d8009032232ac29f94050b9a0fbc25e837f0b2e01fc0588285041a062230dd0b3049641f21a5c019069517de0e98fd28bc7021c11e805b032208cc2d5c4bf0cea46fa1d8c05b0aee1b947058652847b02d4092808700b615dc11e823307621b942c5c14d0cd6497c8df43b18466085c06b8577107a24341ad8cb32a32063416283b1133632d475443b1831a0b144c9890f13360a541258ccb06c2424211ec0b5024a085c06b85770ca616ac11e818d1326256c4d8890f05be129431c826f1d7641cc82e83b10eb6037a1d8c52f1c324c2c0988473008207442b5423d8aee049432980b5042e035c11e83b106b618f4659423d803616ac2bb81250ca602d410b80d70bee186c84290b7047a0d6c01a8031214208340c58267050a178c25380e127a2223430f858b148222bc507461f930222bc4b245e392460d7c848458b8a5e129c2f1423d8aee049432980d7016a085c30d90b7210a16ac2fb801b010e0cb430f90b321421164230858b1326256c487823d0bc71a7c6d1458b88c211641ae801b0056178c11e858b1302242c07093d1111a198c30682270dbe25922c5c46108b21c542c5945b10991c5611e869f1b462314359877726ae198c306822712361b7e142915b03151ace6d68cab122d1a7e1228ff68bc725a448e8a410bc609ec6e2461b803616ac2bb81250ca602d410b80d7010e186c196861f1aba092c4b4891d1482264c29784a704f6368c015882b0bc5187e02d8379204d0cb69c688ab0659186e09285ab0bee02d410b80d7010e0d6c01a8031041a062c142861b20f2119483e938d16b20cb230dc24b123a29045188a0f044e1f2c2be8a3f0b9a55e22fbc01b0aee194c05a821701ae021c82e904b20aa092c4b4891d1482264c29784a704f6368c32d875b20b638642f1820d0056062c1ad82851b0218ac82986972719178e4b488d91b5a16be65589e88b5715dc0928653016a085c06b808702da0b140178035076216ac82e904b20aa092c520857f147e08442e68d3a8b5705b406b8217058a00d42bb865302ea42dc2d78379115616ac84c45af858a05b402d9027238d16ae23290ac8763049406b80b5010e016c1d89027029a32cc29b938c87630de44558cb2858b355c2d582c4842f285467e890a824b02d4043805b05ea04941928267046609fc13e828101a6098431986e50dc605340f1821726f2166a10bc49f0bfa085c0eb93790069075e1d8851b03ae355c2d5c1731a6d075e68086ed0a5607b40e981d70b5602ec4c0896512fe15fc8a482251cd916ae376891b125e24b42bf8b332292)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80c50b418f93b227544e589cf0e0a13f41c540898ab2021ca8d81fb06d6183417d85df011104962f580b588121652044c5eb0b7a18f4206857b0b86393c1fc8685024a174c04480b51292232449e8b670b5d02d63b3818f101222948b588f4811317ac2bd85c30ace1a140f4830701fe0c9c05a82d10cfe189429086b7114a229c434872f0bc6022440481a911a1178e4a88db71191177e004830d0d2e043a1b5c5eb0ace10241b545d38b7a2b3c47e8a950ba627722d7cd7d00b216ba118c2d50462085487587b2882b289c50b89c10e122502101c70505aa4c020fdc40b010e0bec12e83051ad6035431e85670d021564a8d8e4f03f6105451f8acb0c7232ac2b38681159627fc2048a75040626b40b1858f8b06461a20ac40d0ace1a0412e85c30b1e290447c8cab1406101c20485db14f210544d88207031510560fe816304d610522edc9db11f22a442de85d380b216946be85af9f7a11947d8458f8ace1a042c7857f0812080c046458f8ace1a04376825d0b860fe42c788d9028e36dc433886926ae101c2048a35146216bc13c8203132516be252805b0cce19943068455146e140c1a1883108d6477a2c7c4a504de18e481f91870cca074444588691b6e178446981e903c107ee37680871ad6035451d8ab103f626a4101c0e5031907ee1378aad0b860fe42bf81fb0bc2080c4fb8409081a058c53788ed082b0084478420390ca4ed4437808705f60784970820313a623b420a8a570a1b0b549604415810e1a1434c80f9156625342d1884a860b021c2ac83d72a350a6e1228e5e853315fc8c3913302e62df20ebc0870c7a0bec12e8685063e0a9c150818b03ae230c51d8a57156226a413782d50e060c1414c8253049a1fda14cc24122e2461c2c1930e848309248778175239d075e05b834b02624d340d38249148228bc4c98703094a09e414c817502de19946bd938e834f46c423391c8826302dc2f9846d0692441c90f81751325049655688ed156636dc4a68865276a063a05ac5eb0b2e16541be81888133063c2868d9a810f021c05a81250ace393c0988241013208cc0d382610d0219fc20a82171b82006c0eb837d0b32009c0c28cab07f215dc342825f05361bac07f8407054e1b0411b85b90c5e029c0e0858f1196260c49b92dd12b9163e0a0852f017e28fc5188a35148a128c1d7455193d202fc4b14415a14232ac12f84ff081641cc82e8409281a1da42cc90910f02517a0d3c1251c9e021c37386e3034e105420cc20103c51056203825f0d7d0ebe28487050b42513c35c42f98bee3f1a0d3c1251c9e090404c81a708160be41d7840d02490be66e0840d08120be2180d06f20b205cc75b42f98b32294448788cf1336007c75985511d59095e11982f883af106411981d710322cfa0d3c0870132191c37186e7046609040928e4f016a085c6e0801b034e086c12b802d004e0a6c17cc58f167d0a6e14d8963119625fc0f783f900121a1420381e712e6390434b86a3130625b428485a1055e1ae4452872b10d202440ec85de85370fe400481410a5e02fc4f48a3f1462236438284a31e8a1cac418840703ce28d472085090d2e291212bc4091515075e20c8415006502661208131024a02d4043857704ae0c0404c86e70dc6194c0f2825b04fe099c13e82810536362417c80bb094e075c4ad42f99b120a6c487892f094a075e20581d681330c0412b8241026204942b380b5010e098410b809905164c9c01682f9017e102c5188a410b2a28fc0c5857d0402461c2a4d03f03a227a217cc969130225bc205859512fe15f42d791868133098414d84ab0bb6006c04c8969130209bc25282f912c6058c0f68549230e25fc2c1841512dd0be613782f903ca07842e781e912fe15fc2a485af8492473a04cc29b017e290425285d30b5e09e400d855903da178c15380990df60c5c69d8a3f0afe15240e8903e81331bac07f8099075d178e0f682e304f21c0c0a083f90e4649e4395888f1bba2ccc46c8419147d174e192831d050e4dcc2e945db84c212ac14d8567264e0c9418e828726e6154c05f85d393d2283c0de89c302a2436c0e88fea8aa725a44b18d9d02c6140686d817b230d0c0612081250ab20c0404344ab932602fc4ad4257848204942ac808704ae0c0612f82f90601095e04385d304ae090409881251c9e02d400484ab04c2421482e90a120e63f5427f804113d227ac4b18a0305be09bc10a852f094a15ac4f3812d02121ddc052875f01c2245a255c2570482049405a80870aee1b9c329825b04fe099c140829b1b120b144ad890f2022265a12bc4ab04ad13fe83981d11fa912ae092808705de09042ac825f06030f5c13ac5770df6078c996865284bf0024206807e84af049400480870d46390412081311c9e0e8c37181e6848304c409283f9016a021c2bb8685016e035c06982f5050209743238241086e1a6c12f82570e0212ac4be8abf1442050429784a50d5209d4308888d060220dc4a78505014e2a72255c3f909fe12ac280840905b114060a084ff0a4e1c042a9882f1ba61dc49ab85010d52286c05389410576022a280c4ff1542289415a80a701162552255c98112ca129415a86a90c22376a196c0590613008459742ff8a0213f44a442d9894a128c53c425f8ace0fe42bb8ac315b6095c38184a50c56101c4c1814100b6) (ReplayFast.packedGroup 6 0x54448d4519850209fc6c486470b2e0b3c319805b081a101c20485bd0da218342d78d270a32544c53c45199a4e06eca8988f888b308dc043800901f6390404286e31c9e079a11bc085012e191c20580b5046d080e0048202877726b42d28988846f102411b405f8352017c49e437da056406c1d48f32846f18f404b808705f6159c02d823708aa02cc13e825b019246fa11bc085012e191c2bb8009046e18ac101c697040508de206840b010a025c371808705f609f412d80c9006206341be823701fe084c1d2c07d03c90df60e086bd047908b6308876684071a64087409983623d5a04bc00901321a5c34c8097021d06a60d4805508b106a646480591291025e00480990d2e390404286e31c9e025c0f3418f91b2085446d4097881615dc042865301321a5c21b82cf0466021c17d80ff031e04cc18d856701624c9c04b860d0351063e2b38518812f1a142bb80850ca608cc04382fb01320b3c07f809708161a6418d8203026601940f4856707f24c9c053801b01221d24400818f03531a0c1be81850b31063e3428577010a194c04c831b0d32080c0a380090d2e39042058e4f07f200dc0e0840900660f146b4816d031e06a402c8b99045a3d1c7c28f711eb63e4c1d280450776207a34fc8e311ba2d04474469b950e29bc5a08a9a8b4f233c4d689a9133626844d289ab028e1c1429386948a1b0d840b991688133021c04c830d8aee0c32196d22506c23c5a04cc23d0382102c04c8407047a05b4204840d0b320cb4184880908b3017c471430982da00cc2cc840f05a22e9418488e285a3169c168440f9ee23d6c0b98e8c865b05b401988c9127a2524196894680bf202402f88d0813315dc04286530466102c04382fb0ace1a1428684590b7216ec20783970131116628686a3010a102c37180870d0a101c2bb84371c9e0fe40e0840d0d36238c5468a87152a25245448e3b0e0a168c40485271afa3ec422c8e488d3700242068e411c9e1a7c0f3806500fa168449e895703ea169c02c82b9011d1686404869b13b227740fe85a10576023a34dc1f50b4e0adc7dc8f71011e074c50345f3927626d44c48809057617ca286c4090a1917ce0fa85a7011d14360438e4f010a1b8c2bb86ab1686019411e840d080e0704329840b05f60fe434281330a1a17cc00d85f70d361a7e47e88c90e12234234dc623003608cc2b383f90d36062c34181e90c1a02443a493b5262a04545b586b712ad1a6e311801b0af6061407f82a70d361a7c02c8729289a254234fc9d90c3e24f234dc6230b4e2c544ec861f90121fb22fbc6b511c517ce2bb8653046606340c488e122b64caa2f5c8d1003e244a286c40d080e16640198a710711009e1068027031102661198599127626d434182bb0c1a02621c5c577138e1fd44a3870914f906ee0108891167a34cc597851b1e2e3b8478881bb076e2462182c1b11e2d07ee02c85a5264902161828087081a07ec042856700b635ac31e845501ce228c06a430d81f603e43554307851600c40c642d193b216844ee4299880e16f20fdc40b03f508c65cc8f3283f71834042823304ce0c741928559010e546c2e18e4f07f215dc00482310d2e1af421b8e41037e07ec47688f511f2234425281f7045e15fc467827f0516236406a88c5035702f40d5422f9a3e199a0fdc085063a0c9411886bd037e1a5c043830d04661bb430682670ab2546c2e181fb0af6165c13f828b050a0e2c14c8aad14ae274c51d822f143d0a6625286671116223443493d11b6e28fc971892c83f7021418e8325037e00247208577086e08cc2ac80872a36170c727829905a209f4143828501aa36246b5806503f50b462e1831d064a06fc14c814704661bb4133830707161294168850d147e296c4ec8a230c720aa416a81f52a05143614c826704660e2c25286ed07f207f42f586390cc6222c44788690bc237942be85f31382143450845f383fa051c2f989c505520b5493c45f3845e1694529840f149d17ae4c9828b031a178e204803087171bb45208acb14ba276c1178a2485a30b4451f8a5b13b2288c10a863902a243ba183c31d064a06fc0048e4104fe0a046c48307135a2764511892d02a200741c54307850209fc18e8325037e08cc13385c30bc60b445128a5d13b60aa40a8830685a312942bf82d10ccd178e6c485d3921e16be498840707110c1e13f82811b120024720823304ce170c183890f12620e2e7698ec702f23b32183c307125e129c00e8d0c860f12942bf8e2905a333546db4299828e08cc376826707f22ac45568a5713a607f41558299143e08bc51d827f050226a46c489290afe054400e8eca845f0aac0fe8147042a4b3c3858869268637940d8822e853308cc558826704fa0a1451d89a905aa15fc9894231810a08cc2bb82350c5507ee06a81311362264c4878639017a0e8a098c34b058a04c41208a41053228fa044c0d511da236446788c5017a0b12042c4070ab2021ca8d81fb06d60bec2f58085011203fc36085b90381022610384091af10216a6b863d0ab2021ca8d81fb06d61a1404480fb01f202142ac951b0bd616f41b5860d05f6103412e8e4f07f207a41eb8d6b01aa029465580a7042605b410181470352063c6be805917323ef47d88f331ee211940e88a688407236446b88db055208c20c7c18f13a506a651a8a8d14a6)) (q (ReplayFast.packedGroup 6 0xbec03b875d01fe07a407c80fb0c7a15dc099807900fa096c32986fb07c60fa42e6871b0dda153c3ba81ab13a6295c0c989f68eeb28ec4e18a2f13d228fc51e88d9146e0aac16b852709f6101473c47238e460d2a3b4c1470ed11dc604386a905f601dc3ae80ff061a03e407d808500b603cc0a6835b0ece04cc03c825b00621dc4264831b01611dc617d8577097e497c37d85cd0b2a06343b24769828a23123b3c0f300ee021404383f51ad62bb4aab80d48ecb01e403e82128cd719ac8df475d859e0c32397c57702b2082c4f2472386921c7e7a582491f0d1c264a68ab313a61c24543471d8492069a1e0c05b128629144e18709078228d238dca0314ba064c4ed470b898202ca35fc451006d177e27d8dd28ba712fc05744d58c66131c26a841881e71504043407780ee0214043805b0a8203cc0a645439a4e233c3b2890e82c332d46a9899a80ef01dc042808700b6058425e8541029905862ef827d01aa15dc119865300ee174c0b08315010e02bc35485430df635ac9aa83e9070b03541c28ed5005d177e03b85d304660214043805b05221afc9bc814c822f07444c54077863a0c940de823302c201dc06a827d0e1602140438137064a174c09980b70b360d6c08b85fd010a021c1f785cd29ae16c46e3411780b6053424f83251caa08cc2cd80350b3e099c38a8d271b32353c070876110d20fd42e18a9f022e177203bc2330ba6166c01a835b02c20c9404280770bbe08ec13e82610dc617f438580a30e2a349c08b8d0f1d163b2c5878f1a8e2b166c01a890f131e266c04688cf003e2bba385c5770be71af431545df810e01dc2a183150aee08cc32986fb0ba60a44042805b029a13240b0831d064a02ac2ef85cd1a3512761628d9d1aa60934a5f8249230e458486d9171260e1f8203bc5d302c20c540438dc70d521af403b82330aee193c13084190b3600d41ad80790be6127469381171e3917ce0ac85b100be3d2c7db8f611f0e3f0c9588f768ba7021c14285d3050a0214043805b0a8605349bc80870a860c542bb823304fe194c37d80d51ad60584a998079060d05862f9831d010e016c0b086d1061905862f980870d520214043805b0a860582380c0d51ad601941f485c30aee194c2cb8ed5005e04c404446e5956215fc55641618cf2053208bc59702c234cc08b43bb877626822f9c5f30dbf09f405645a3938225044c78a23144e235c02a85a3081d1afe2bb8543026e193c13045f3a66608cc18e808700b60a442f985431b8e08d436845f381aa0c54043813d00ca021402d814d26660c7419281bf04661a1403c802f0cf202bc36884bd0b360f2c2ff808900be0c242f989a08d73287c50786b786920d2a042c40b01091ad66938b2e8ba71aa40564085881a02121c0c51b02ca435c0bb9130835315dc2db8daa812f0c4ca6f4085880e021c042809703f608cc2b385770d0a174c32b867f2a4e0704354805f03520e04359cf5d03623ee21c0c1c100be06a42bb865707f20e9420486b30d6a2b5455688f514ea2a3451f838112a21bfc296814709462e0c28587c08d6b169454b85c513e51ace7de8f711f0a092c6b841a98aee195c4f089d3138618ec7e083a50b5d017e0d4805f13951aae18d80ac8d5315dc07d80f90d59176e16780ac8ba7021c042809703f6393c35f8087012e08cc17988108a33102401885bd031a0ca46938519046d07ee1198e4f0ace156409185770b8617541eb83cf03920bdc2038409081a0784970813d0b7a08042cc80330d02195c06483291a4e08dc0fd85199d963a2c0908f1683f7349c2de81fb14e629d2194c409081a00cc2e941fb8aee349c2c0823711ba1fd44e380451afa4c8c0fd4097810a393c04385770c9e025c26a84190a3217541eb83cf05ee101c204840d03c24b842ca82010c7a00cc354808d06522b2c2ed8ab08d5344cc78e8fb7247a40fc9cf92088a33021404380970d0a14622f1c1af119914662bb864f09aa106428c8e4f080e10241d28595083215dc32785e3230e45848b8835f0d4729fc53a85c513d9178e20c85770c9e1a8c2f1910122220d7c0e989ec8d47165420c85770c9e473c0e98a0b13ee280c4ff89e913da14b41378245151e4bba2f1c59502ea0234145818b040e16f42d78d7d2b0648440db8f988b5f27844ec85c513791466727922d0812165490b958324a9135617994088833106438d8ab0812f103404b40b58a3602d224ec0d50b2a15dc32789b1121e023420c8cff216d02d60b09130812f025c2f180b50319106638f8ab70c6e28ea16cc2f70831025e2048d89010a0b6404b845986522b2c2c08a78865315fc2c18a74812f02146c482d91a4e165c2bb864f1e3a025c49489330c6a24ba04bcecb1dc205bc7278f0b0aee02143278f1d16c20fe4043845915962ac447c8a4108da0bcc12e809715b2074419444599e3a021422c89030c6a23b222ccee11e3a2d841fc808708b22ab451d82f304c2097405b8ad9093a07444fb44599c9e3c2c232863d1e290b662cb85770c9e26dc4d888cf1352243c046899b0c6a007c78e427584f61f7211bcf111a863b720b2cecf02ca3b9204bc27703f2024424e874b15621d7c16c80e0810b08dc04280970c8e102c371808705f6393c2ac800901f60c3472084590266096c13a932d04fe09f41408597032e1464487891309aa) (q (ReplayFast.packedGroup 6 0x14f417d86550c8a126a0acc15904ea02ac176829a861b1164312429b82b21aa42318385006209d4330818d0a86087c03b853d00b60c340a6829b0816116427346558a7a016c0a6889b07aa546c248813c89cf3b2c72e94ab1d150a6e03b853d00b60534273818d019e266c594840b0535139e0c68d0f1dea102c046430d870a00c413a8661031a150c10f857709ce0c3431486af0caa3bdc7768d0f1d8206c400c899b134a0d0c4214661aa8e557232ac49f0ace09d410f83850062033c31286550b9a17e232ac459053518967658f011e2e00648d08e8a8537063448789931362023413d829b1dc10c360ac827500b6370c18644e7870a056413a82c70062033c03b84570b3e00dc8ad82392a8e0c3435784e709ae349c22c8d0f1e363b2c7808f15087e46aa273c5670b9a17f213ac27501610aee2ca830684eb056435482fb09ce0b3c1c280cf00ee14f402d87410c4a1b4413a82331b9109d62cf80310576165426b8d2708b22bbc13a8a24857717d42f882bb01fd09d6018859509ae349c6878d4f15de3b8413a8a0e8c4b01dc004815901f6225c29e84e70e820e1435e862103820f142dac40b0b4f00c42ca818d0652116428c4509921e2c644d844e7861a0562221c1af1d950aee0c68290835308cc25c89210d05059603b805b0d7a00dca9b85bb096a4eca0acc15905da02b20acc3850062033c34281a902ca056499980f284eb09241258274856f3afc0d78e808537092412594b682b300c43b489b11326266c48788cf12761c0c13d801f08060a6c4c4815903810a6e15b81f500aa024c740829b1d0505662cf81590b6a26d44d08509057620e4425416583520e14018857702da349c2cd8b2f02ca110c2c1894711ba015c02a87f510be271a221c8f912aa015c02a8a9110be276a0ffca410b0628c20b2c385006205b42cd8d27165e06a42eb80cf1d9606bc0b288d91286270c02b885f146905961c2803102da166c6938ee11a1e033c03b84570aee2d8412481630ca21b8c52882fb02ca19543f28f0a83530e1401880cf00ee048c22b859508860f042cf84d71a4e11646878b2f1dc23b2c0b881af0b4e06a442084e710ce24bc48e935704964bba0d4cee1019e28c44e38b6102c606a437181ff13d9139e258884109ce21b446c93d1049203822d3cee1019e28fc4ec8b6102c606a437189ff03ff0bec0ff44e789622104436874f27a22c6c07081d115f1135e0188595031a264c4cd890f119e02344d6801f0fa63b8477a886d04924f4473343c1806216540c681c10782266c4878989119e023449d801f00aa3a2a1e0c1c10b2a00c46938d991a1e2cbc1e084591dc23c5c0db89db1176271c4ec89c30802092c6a481b7007a49aa221c0310b2a0634a6b84d70382110c02f86b5133634f41c444d78b72549c2de86c5037a456c05644d583823cd43598b5f1ee512767468e8f02f23a1a176c31b046601dc6e382ed1b9111c67da8f932b063e7a221c1c11226243c492823f11890e1603b805b06450bb6312831b061a02ba11fc0591732103a116ca91129208b454a420980ee14f42bb8d6b05da4fc20ebc2f703c5033e03b80cf04c2193435482f304b60a0436f41ab96b20532098cabf154213ec5588527083a11c4221934f104103ce0c4818d041e165204bc66104f64f4a043c4bf0cd502161b2899a80ef021402d80f3029a021c0d580970d520c3458e82fb29ae075c099807707da1bec1ad84c309ad01de0438097061a021402d80f3029a244404380970d520bec03b81d70266096c98d83e900ca06ac18680fb0c7a021407981310d7a0702098c15905f60b2c07f82070b2e170c12d8209163a016c0a69335047e00cc1c284c10dce1ae409889a51362184c2d3413180661a6c098869e870b00cc2cb80b10e2a10e4380849d147508fe262838483af021c04b830d03562c74a6b86a905f6021402d80f3029a01dc6b5806f07e64934371825c812f025c042805b01e605340eb80770356114499a80ac83e31cbc2ea41d7815e025e0d5808500b603cc0a680770aee131c26284c103ae4cd401b862901d208fc04b820309ae096c20c86e683af021402d80f30e1605320d5c08500b603cc0a681d701d206ac079808703ae04cc04281f107ea04d402d814d00ee035412e85d310f907c60d5808500b603cc0f8814c83af06ac042805b01e605340eb81f186b6359466941d7810a016c079814d03ae13140f841d783ae07c21e0c9071226015446241f1835618f4042805b01e6053403b80870aee002434280ad015e12fc22884d7047251ccaab83130592043c09e86a709ea20fc03c85cd0b7636e41e0870900be1c8a0ebc1ab010a016c079814d00ee021c2bb8685098e130426b9557016608fc0f8859b0dce135417d82031ad61bec31483e3047224040eb84e70e111b9e26381f10b360e545588a3b14de26a46aa85830482461a26bc0770aee4d74373825b0ca506ae042805b01e6053403b80870aee1aa43ae82fb01fe06ac2638b0904b604f432986fb0b9a1d94239c0f103e106ae04386a905f601dc07c80fb010a016c079814d093e1a143b884bd035635ac3b380b701aa0d44a188b6504ba18cc37183a507e60e3426b819314ae29542398a5889af27dc4fd89f508e7149c27d847309ae209c41041ab810a016c079814d0ee212f426180870d52) (ReplayFast.packedGroup 6 0x168c0a6432d865a0c740f8805b0782146436843c1865a01dc0ac82811aa20f02196c07702b2354416481f100b6110c18b831f265a097424780cd08fe05342e086d1065917062fa8298888705640f8807700b615dc22180ff05d214cc35386d109ce1466203840b0b79110e0ac82c900ee0c4c12d80cd0bb60564189807704b603341e0c2c9065b14f405642c980ee15dc8ad827d242a1a4c11c864d05921a9a105c07b03c9056602d807706460564105915b0d3e078caa391d6841701dc105805b019e002405680b30976383c22a41598416016c03b84430a7207c4067815900361c9c1fc840d0816097c02f85bd09aa0be44de893f11a6206c4f942f983b2074c79441598416110c03b853900b607c406782f902b21c6c0a6840d0816084a0acc53900b60c8c0ac840b1a9a053425c859a82b3016c19185390b7a16640d483c1011a103412f805f065a3d647c88f6f1e62056419a8041036249aa1e0c05b029a028c25d83c085f3082c17c8e712666062217cc0cf0012082c02d807706460c948ad80f30972383c450420b8886016c03b832303e2033c004851904161d440c6823100fe0be407981891b92095c18f853d0b7a1b4217cc0770a72016c19182330b2a535c20583f2846308040c4831503c5082e28c844303e201dc02d85770caa102c2de820b030a08c42e081e2846301dc28c805b064607c42218655081a00c4145840b041616546e485670ece006c067800900fe039405382f906a208c435c42f980ee14e400481e709de1252118c40d001201fc20585bd0462135417c8425035e11760e890d6884b257403488d085f313543ae8a19035e272a118c40d001201fc131840b0b7a16bc0ec86f30e161d741e6822711ae285c02c82308417146402d8077064607c42218655081a00c41458767081616f42b383f9003614e4067868303160c5c18f82010da21174a6b80e5014e14f40f384630df60d44319820b084a1aa413181d90de61d7417c8227256222fca558f288d5327b4501857d13fd109626a86a9084a26f4469805913e5109621282628d5313543ae902d0242410a212c1d122fe463c86b833b15d5082e105842513d227b44fa8a03095209bc1b746558a720c8c0a684b5097600c4106865501dd146603b853900b60c8c28c85a780660f1c2068dba8a3301dc29c805b06461aa428c84b90d06053420585988a33016c03b86a90eea110c19181f1019e00242cd85190d3e01fc2d382c7059e29ac2df9375011a0cb40ec820a8b4f110c03b853900b60c8c0f880cf29ae169a34fc44303e2016c2bb8abb03c616f42e0c3130da20a2228cc05b00ee0c8c2cd86a90eea110c29c81f1019e0c7ca6b85a703ca2aec2de808d0da214f4655877907aa146405385c106121a7c0dd8a6700b2271a2e0c99b1312269446789a1136a01642e047798a72053423d83ec8eeb14e42068771829a105625a84148d53110c03b853900b60c8c0f880cf062a0c9418e823303c6535c67985a78b36016c004807f07e6102c2d385bd011a0cb43b386d104160764535444380ee14e402d8323019e0024203814d096a12e425d83c307960e642cf8111054646fc0588325050a551c0f185fd078e0234051854300fe135c35484431d151d9e16395408ecb074c80e475d9fae3f643808b9d1f891c063808fe68cab061c8df453380ee15dc299954c8417082c32a89e68e8333e40a6472f8a66042a393c14d0e3712d48234715831a2dd411985948e17074c7f9445983a23a7a046c45901191c264f68a030b06262a380c1d31fad1bce00481c903b201fc0e98ffe8d73258c4ff88d3141627b44f989f50a621c1435ac4a90ef918fe022863e8d530e147658ee11e020cd400c948e8d4b0fac379469b9c0e1b6c4c0863712d119567fc81d3207516de750903906ce406a105d00b1fc6089c81e41f180b607040f885b70a36082c0e08077096a12ec01b85a3015e456c0cb45a399f201da2d0c47b029914f62bb8dd90d49146e03b85770a66348a105c23d029907c60f8820b0c32065c0678b9083e301dc29c81c10b720b340de83252a4e01dc02d81f109cf05343a08415897646fa116c96b11b601a44f541f18ace0704a9385b9059a06f48ad8207064a033c722822d00ee016c17681f106460e2e004807f00661664341832d28aa11641c281d913ce27b4469802115dd0e162108e9e865b1664019832d08b2146c898432d8b32002403f895b119e262c0468a1c85db033c0048a82840712d425d80fb015d033e02d80770a7a033c101840d04eb053425d809f013a08341e3422d859a2e6a104c6610161080e03c80ce83af165422c832d112105662ca818d081e02347da40cf819e01dc29e805b0aee1a141c28159019612ec0a683f904ea0bb4104806507aa125424d86510dc6118c054840b03ae101c116828b031a062c053908d0036081c10185f70b7a017c20a82d105b33d6c7c282271f7508b6054807709761a140199327014e0c9418e8203037a16fc53585a300be0e2c393822d0612168446741d783ae0b641928033264d082613a807702b212ec06580cf0a7a15dc1048d6b0ca2125a176c27500ee14f402d8159097605341c2840b0b290a6e46b944d144509d603b815901960e1425d82751b8e0c6c6e080330466016c2bb86a9016618847108185064e1ab4279845484eb)))) (q (q (ReplayFast.packedGroup 6 0x29ca077c0ef0392019c05681f1019e01dc02d8539029a059412f84070242535c0fb412180b601dc191840708161664206803303e2033c12f80ad0a7205942bb83d3079e3eac123812106fa16dc3fa412183e206c409089891d3a05cc7fa42479fb626ec7ee8e9306c2271a090c1f1036204844c48f2902e61272077c1c900ce01dc02d80ef0a720534191840d081635e42ea8fab019e07c42128033039202b42bb81d103260adc11685430d322014aa940ef80ee14e40e880ef03b202b40f880cf00b605340b2918903621034212406780ee14e403b805b0012019c27a895e81df076422e4067819e019c0e4805b029a097c05681f102ca03bc206840703ee10940ec86b3035e06dc89a41f783921c040fb82f9035e272c1be83ad076e40520fbd043205a048426a41598392097c206840b12fe276447a8a8d00d2016417c8a1880cf02b40f8807700b600240ac806709de257c274814d02ca07dc20589fe83ef016c0a6800912be26f42eb8323257e10341e689f311a6124c2d280591cde11c2033c0770a7207c40ac80ef015a033c02d814d02ca103412f89630792234c45e89bd02da27cc02c86b300b22e647998f5b1ee23e4c03394590032338a0acc0ef015a01dc02d857703ca080411881e3062a0bac144818b0a661af40a6840907aa025401881b519bd03be03b805b01de14e40a683d7081a102c2ea820126e649040c58323015a01dc44d80311cde337a077c05b00ee14ec0a686e307a603bc3b9412f81ca39c2077d08d0159037e0a08145121502b60fb80df090a02b40ac807701de091c29c82b881df01dc25b84bb01be02b40ac805b025e1b449dc818d01de54640188cc70ba903be056807702b2016c09786d12772063425a820f01dd04be03b84bb096a037c05685770d4e043405840df815a0564067807700b614ec37586e3025e0c94145828501bd04be03b81590dc602b429d8415025d05fe0bf82b30c1e2892097c05b025e0532164c2332621037e06f82c79866053215cc05b029a0f5c28d82eb26f907de0fb805b00ee1c6c14c82b9084e115215cc0cf0012042a14cc0af01660a1ca3941f780ee07dc38d824684cf09d401842478aee1ab429980ad02b2033c03b805b029a0a64189831f063a037c3c5818a83ef033c29980ad02b201dc02d86eb0dc61c9c02d856701be0c94097c36b031a0c8c1e98cdf2a31037e2b3951d00b6037c14580d10646226c24d40df86d6062a056c0cf015a037c11c9473058e2e4206fc0ad048e0b240ac81f1019e01dc02d826704660a1c2d180d1078e04bc19195470766037c46089c3132607fc48e8d05058a3bd47708ecb02a651fa06fc14103e20b7c1e0899b131226c448784af0e0602e406f93d103ee0c4415c82ab136a139e34c899683ef07dc0f589ad0b9e262a1e0c2c51b3a02e46a9892f12460934124858e87670a1c068895b12d20a1c485954712de0b140118d9c825f02b4123805b00ee0a1c1e380cf059203440ac82330b46099c2e18685025e151c1d9895b130226144b4890b0c6e0b8436d88b106461d7c59a896e87670a1c02d8531136e292449983230172551c6aa412f815a091c02d8077050e0f1c06782c901a2056411985a304ce0c548ad85c303e21a141e083b3025e01940f085d5070e0c8c20585432a8e05342ff84b50e3614f42d894d7172e0fbc5b282b718860a544c98a31146e0d0c4e4412f8d0a05642e180ad0592099c1198287025e0f06056824700b601dc14383c7019e0b240ac82330b46099c2e181f10d0a25744ad8981130a25a448581f30c6e0b840a284b316561b8415c88b113064d5c3af8dc31666037c9aa897f0ba2154a097c3b3025e37a416f8a4887671ddc3bd875f116a381c56f8a49126602e425980de848f14e403b40ad80ee016c19180ac84270b4416c8b8916de2bd411383a9241d05fe30a82b2815b02b4123832500ee016c29c8770815b091c19280ad02b2170c0f880cf00ee115c1fc85671af22a2c2f7889b0d06023420685a3042607240bf83c10766283c50988d700422d821d9c2b115de0ecc4e343c1931e0ac44c4417f953e05fc4c9898f1336256c4d888cf145a09a416f8e1a82ff0234376817e848f091c1e0851900ee12ec0ac805b09ce053444d80ad1af215a42d18493019e13cc5d142478a320c74193417f82fe09ac13c8a4082ff2a7c6cc85e110de16d4989817f091e2d840b08245048e461a247c9c302a2283a0bfd0e702fe123a2dacd011b4d146603b83c10976016c28c80ff0b6a170629c814c8b6b0564375829905d6146e20585d48a3302b41e080e70a310a660ac81f100b615dc35386d10bce0a6228cc15900ee12ec44d85190466168c24d84990a36029c3b645a38aee50f228dc0cf00ee002439745198a3201da1e0c0ad019e01dc06883c1237e12d428cc53902b201dc02d85771136053424d8d790dc632c2273c51b058614ca242c2cf0a790f061198290815b056403b805b0aee02b418a86eb05e20ba435385d50a66102c27340ad80ee0f045ca80ad01610f0601a92c5197d02b603b84b50fe607c402d8009279202b422a84ef084e0f04130848508860532247cb3d22121e848694443881a101c2da43c1801213bc0ac81f100ee016c2418939029a0b3c36885e70207040c2de432d8a72124a0acc05b065a056403b82c90a72) (q (ReplayFast.packedGroup 6 0x16c42ca461588fa05320aece4f02ba0d6a308c01900263a922f6c8f3167617b40bd91588bff192c66e4195a60a32440ca8ce889cb0064692445da15e492c818917d0bf2470a1dfc4e508b90ef61df83bd029917e614e939c8beb094c9fc93df0c85136e0d784da8bdf17bc00a800f1d8517be7188f508bdb05cc59d45e9a00607448a145e79d2e074476b4377836e06c47a8415d86ee0532030c671030e4d52010c045035e0ea418280150f461e6c39c8817254a018469a802102b90ff613d80e0875f0ff41d7417d840e3932045c4b301160c2c3b5817d2965055e0ab929a8bc30cec19c91ea8bbf458c26891568bb73cfc8ce8f428b9f10bc0a645b782ea2c022dac43f1abd16be0e98fb88b4b0ce402192f48b47010caa1458f84960a7457b44ef809613ba2a9c019066a1e243d88007296a4b522a3c067266d12be11384ae8a7b01141d4947d1cb514ce25193cc8a3726344c5800c8a3312c42538bc68a2b0a7480645138ec6156a195c04103a20caa286c1d928a113ae71c81090222145472b43e187c20532274c6130c81139e996934889b7136c2738c2b0c2a30f2273c6130c2230b226dcbfd17f6183c5fa44d5800a211a257c1b126a24f6a24ed52b0b29121623887651fe111c60e881d922b9117626d814c888719a4159865305ea4b3221ec067067a4dba20ac5ed0b2d023e0fa8059011d0f2628984ea878f00f438342af8942177a0c1c2af03050f0619b940e87671024221432988160ca2120c25304810e2619b927a86d7130c732403b801e00ea186c4111bcd0606201818082ff10e40bf4305807e1e0a181c4a71b450be619f872c85db011497e42e3887210f215bc6d903ad0ace30094f2851301043aa4205840a2c7a0f8c2e1170507ae1618cf483af144495f4165897a373208cc01925f1033e1818118816b180ca78402b882e00aca9240ad908e1c943aa407783a2059c990933e80cf02d4056857700ee019c25c84b50c521abc31681f10aae059425b8567097619e40778d1501e6150c06740ef8062546410585d10b29033e10f866101e603ba05ac0ad00ce07c42ab81650ace016c05a80cf079627ca067c07700ce12d405a89f50a0612dc4f683430976245c25c8a0304f602b43068679255a006c01180f3131502d6056857700ee019c25c84b50c521b0406784bb01be18b40f8855702ca12dc2b3849f0c1a016c34280b5050a03cc00d80312a3208342bd859526ea03fc2e185cd05a60f2c11781d705d20a244e5897315222a5c52981eb1c0e1c0c15b4289851229fc56f82b3154d0a2637f828912de271c53c8a4f1c0e07ac15bc27b05564d1a144c289130225dc159c27b16610a2637f85311c0e1a544588aa126ae09ec333422f81be242c491892716b624cc364892483af06ec071875b27a24d14446869b0cce2b7a0ddc26d04f6290205ac0cf00ee019c25d80df096e12e424f8557015a18340f8805b0b360f1c05a847b08fa2d9413081eb03ae1bb4046822f0376256c4d8890f13260b8c13d86670172223c82a81ad24f106ee05681f100ce155c0b2824703d601dc25b84bb0972033c1c0823f004606ea123c3051d9508fe130890b07822472117c1d700ce01dc23d847d0976155c02d83c7097215dc05684b50c5a087c31481f102ca12dc24f860d019e170c2ea86990a9e08bc357823e845f02344cd89b1135a09ec200822e847f09842cd830d004634140fbc3c112dd075e033807708f611f413081f1097212dc2cd8b650976155c02d83c70aee02b425a862d043e18a435781650ace17fc1088543056e189414a81ff132502d603b8067097212dc2cd80ad03e2155c0b284bb0ace033c00480b503ae17fc108807f00de13bc0fb85a317d907de192831700ee019c25c932d291609720ebc07700ce12e42bb80ad096a18b431484bb019e17547d586eb0d2e55bc24c80d104fa097205ac07700ce12e425b859b019e12ec06f80ad0aee12d431481f10aae059424f85670c1a17e4376808d016a256c4c4899b1362243c4d682e303d609ec3338401111e08bc93c94550556139a05ac0670ace155c03b84b9096e166c05681f102ca17e425d805b078e15dc25a8629016a075c17685ae83af07b403b8067097212dc04684bb0aae016c1e3859b015a07c40b281bb03ae06c459e41bb80ee019c25c86ed019e12ec06f80ad0aee12d431484b7093e18344b78a7514f2248c17185c504f6199c53f888f0d3249e41558a4e824322442868b3c81df333c046862480cf048403280ef00ce02b40f8807708ae016c1918539029a0594206840b080e00cc0dd81e5131626f44f989ff11a6169402c840e8377101c2058599081a00cc1e983cf037626244e388d113b2272c44880210b0217a478b41bb8b3200cc6be81bb0b3200cc4cd88cf071229a404183651edd06ee6be81bb14ce08fc46e41bb91222cf41b0835f035e3a2a090c0ef00ce02b40f8807700b60c8c29c814d02ca103420580330b3206ec1e983d7024106ee2058599081a00cc0dd81e5131627fc4f68581070906ee203840b0b321034019805b07a215740fb8989138e06ec46841f78b3200cc6be824703ee26b44cd88cf13420e241b28059289907de2078b7103ed091e2cc8033077607dc11f85a511e907de2bb87f50376238a090c247024206bc0d88f32824326244e383850842) (ReplayFast.packedGroup 6 0x1b54225842f202d112e1f883dd0135110606d83f1085a026c1ed8417024e0cd424384892a46424436a83dd066a3f24217c1d903ca2832216c127066a0cec90184892125105e19a833b23fa122484743f1866e0cd409391e902da01d41f840db8136049c19a833701b647a40e2d153066e0cd48ca8335066e17e4a60901307c6478a06dc07501360cec06d8335090e05b48ab833506763e3c1ed91fd038a47ea06dc09b066a036c03a9211066a0cdc8f383db242e105c7cc833502da38dc3cd92a51c3a440220bc1d907ba408206dc09b024e0cd419b80db23d20f6c90c841703b20f748114417866a049c0b6807524263e6c71b879b254a387488140db82da0cd419d845701b6105c8fe86d50bea455a20bc417090211d405b809b07ba0f340a683bf00963264214c51f22ed105e06d816d066a0cdc22b91e30daa17d48a943f196720cdc19a91e1000a000c0d8871907730a748ca40db80ea026c1ed80b7093214e41e7849b0abe0f2c64c409b86ea026c06d8d6906d311d42ae40db80b64fca04dc37502da01d419c833508ae35a48f78f8d0912121c84491f50136036426980c306d21d4a04dc09b23a20dd46b4848108ea026c0a683350672121c8fa848921123e3403a83c5202a049c8fb835909a60ee436b80db00623bf206dc4f906720cd47048e0d0676020c46388e511be036c1fd87d1089a4d3c22088ea87730cd419c83751ad2121c8fa8f8d00ea47bc0b684570c8621dc1b4d2a51c3a43d204dc33506720dd46b484871f1a40541dc8efd0136020c1e98335067247d409391f72a460da21dccd69081a51821bac3350bc107160db88cc824f0cd409385e1003b071423a8481003a137444240c7818e2b3453d85811365031e063899d0afa26ba063c5830afe29da00ec60b085e071423a8481029a121c244812706720cd484483350672049c8fa81c5018e115c26983b906ea007477e43b9824e031c03a840b262e34ac19c833523da47c48f991f507e247ba1b9c48d0b41049e0e2833b00ea0cd4093860b0c0e48048cc833506763e3c1ee901707b647f48fd81b705121e74932951522ad0cce199800c838b071412ac33706760cd48ee41c5866e0ce4277833523b5049e03383330af1031e199808180ce4dba03ac075038a15940e2807506720cd42f0848104aa0dcc2f8814d00b6020409391ec8103115c0e28335067217842449089090e47d4063825523e6196c269808086e70cd42f0828d80ce38d212ac1c5087a0cd42f086050672071424391f50912422422b919709b2112c3638a32818f0cd419c81c50bc2121c8fa84892112115c27a80c70c0a112c3638a33232d031e27a805b066a0ce40e285e1018e47b471a812784aa0ce419a91f723e60dcc0e285e1090e47d424490890902465c12681270fe64c4418a828d0dee547c20b4127866a0ce40e285e10912422424391f5232e093421491f706e6115ca9991f12a461b54a5e8ae1155222043098dd4818f0cd419c91f309ea13e41b981c50bc2121c8fa8489211201d419d84570af6196c33d8a7b0962171c2d883e9202a0ee4214842d232e2a8c560824d018e11040938ce110290ee619a833906e607141f490150bc2121c8fa865b14f612c427a84f9091242247048e0d0b3e115c2b184d31526031c1fd812729720ee22e3c4f5066a178426ec60b085f137421744f586e60cd419c81c50bc2121c8fa84892112120403a8457029a13d48f985c723da19ec32d8a7b0aba102c20684d3202a2b3447d80c71486160403489b310e628122f8c339066a07142f0848706e6171c8f683d30b630ce419a91f723e607142f0848723ea01d48f895230daa16c22e3c5f1262d16c62bd865b0cf62b8227ac3350bc2113c01b84d986720cd48fb9197066a178403a81c50902053419c848723ea15741e9901523e20a744cf4417a3e21b54525437386b2071200ec335067247cc1ae91f506e6105c8f6956b0cb62ef404088fb10ee0074a4944d3866a0ce4129915486d3241436a91f0838b0cd419d833723ba35a403a81c50a720ef20e2cc991ad102d62c38e3901a1020606187590c8101d603a833b066a16c423a847d067247ac23d920107ba0cec19a9017067247ac1ed908b000a455c24282531a1501d619d83350b6211d419c91eb07b647f425d84b707ba405c040807511be07140ec89ee80eb16c423a833506760ce48f5847d07b613d484583dd202e012c25b84bb0aae0204209812723fa384470a847b240212d425c849f066e134c34280b523fe171c26c807510522a8c3f7865b06d1104e19a833b067247ac1ce83dd202e47f40ec841280eb13ec03a4081866a0cec7c78081010600c472e45c786760cd419c91eb07ba405c00284010806076472c94cd00e1134e19d833523fa384470a9201097612d424f833908ae480ca9186d515522b2449a84fb0172134c739882510f61f3c67684010b8d13d619d83350b6211d423e833923d60f6c8fe908b1c22385423d9201096a12dc24f859f07ba0e6480b812709ea480ca9186d515322aa454083fb27ce10ea2d8c335066e0cec8ee847723ce11e48438d69096a12e425b845708c6326427891e92ade46548f2824d0b62161c30791df0cb62ef45708ac111021a343d893f48c1f0cd419b80030b3605b457d90f28b630cd419b8a431472196c30791df148e))) (q (ReplayFast.packedGroup 6 0x280c48b807f11a609ec09c8403003e096c1b7827f0e110eae99682610c92025431980670b0e0194041803500624e9c439827f0316103444c8a03122e282c4b1857b095a09ec6f48dd70cc9025629c805b09762e54140814d012a102c211803280430a4c216853900ce016c2bb80210976053424a849b0816101c20683ab13d228c451f8a3511b253ac03e87050ca229249d389691b8214c4213801b0d6a28da1d5c003089209241d58dc1264e10bc2ca828b02c10086149842d089214e402d846f029a05941eb840b081a00c42388249085e43848ca91a700423df2238c03113d228c448e88d90462007c4c9859914e63c2a237c293085a112425c84b5089627a4518891d00f6082c01888d91576063400f844d811a3c2a225c44100f601e448b80b912c511260339079053a428a220c031085e150c104c209031910be77782491d5910b629c806700b60f742ae83d508ea0dcc27b84bb04c24e9c03e8079010627b448b89e911a6007c14a44298516222220bd3970161104e2bb864f0ca211fc43944118a7e1bd2200d0db03a644f21f8c703044e0894a8143e1a4c21dda1dfc05b04be17021dcc1d3248503f61a18a548177002405d80fc873710042be8d48873308cc04343758aee497c32982330cd50db667e821712510dae29c861507dd02ee52b80bb12d9036e07e8a4f003e236a03ac0db00e90d662bb8c46867700244e989c3017e258219cc52b13ed0cde2ca8031031a02342a18ef484c70f441e78262866b24240a643338c6e4542105c5950b361744118820b006109564f989f5068627b20e2c4c7237d031e10f8734803b0d946fc8c20800b5374001c3350672000c8cb833500060ce48aa80c7000a0cd40018339003a36a419b91db038a092c12491f52112446412a9288803b0cd40018339038a0a748fb801d0c7909560e28339066a000c19b91db160a1c3477f8e4f06f214d428741c586ea000e001825507ba0f6c0f280c7117a30ea0e1c2ef0df1000e0018c98836b132c348416587a20f82093c1d903a63fd206dc5c301b5031e06385c3066a12140938003066a0cec19b804907ba0e7427891dc824f0cd419c80c703a64552063c339066a031c8f88127202a07448aa4127866a0ce419b83e923b5031e19a8337018e478c09383dd2039049e063833508e1031e001833506760cdc1ed8c9923b9026e1ce83cf077d01d68bf90328007000c19c8335067647ac04d800300e9026e20383c30a22145c218407580ea0f12038d033206e1b5481a400380e2150429f83df0a4a000c1cd839901360cd419b91e3066a0cdc19d91dd132a479c0638c390daa47a2063c335066e0cec8ee84311572261c085833b066e02ac0538a2b126a09cc05d84a70e9a1bf4237407180060e6404d833506760cdc8ee80c700e20ef2063c003066a0cdc8f0833b23ba0e64203809b1872265421b843123d2479c302851723ca1b2c0a686b1097e2ad456e86390c6a291c2ff8ae4810701e40184071889210c2001c3990006026c1ec835b02ca10c2001c0c707ba0f6419d833507b60e6404d839f06b647f480b81d9036a373c0018379077a049c8fd400387b2026c1ad81b51b9e0cec19a83db23fa0f7480b81d906ba101c002800319f639741b58f8f013a020c46a807111f62aec39d88f70e6215fc01241b586760cd41ed83d9013647f41cd83dd202e076406386850732101ca10815d1cba14747c7809d0106104c46a88ff28861a1c48241278d0a15ec9b285d91a3a215c55e8a01109e510c2d4868715ad031e1cc809b018e049c6b28430824f0cec19a920300ce50e2063c3d9080e053402d839b0665026e19a833b024e026c20383d907320e6c1ee80c7085a0ee490140c786da026c19d833507b6101c1ec839907360f74208835903860fc403a86d5038a480423d8373018e147420b86870d622af48ff85d9036a47e220bc9df15a22b142e2868d14121ff453041c588ea12240e24411866a0cec20b91fd077302dc23a81c58852053204dc1c3024e0cd419d833723d2477404d91e30daa479c241860908ee101c19a8337067647744fe85ce818f10444d189fd029a275c28e868713bd026e19a833706da0fc41cf809b0bae16b442a83e30e4a404c68b915281370f3c19a8337013627f41f19013024e47a40e186d30baa14e41cd81c9029a147c8ca810b053a048c3a1409b81360cd419b84b7097207142eb80c6838b0fc419b8335024e47a41b6839f000a16b442a872507720682063c0c70b3a477a0e1c42f0386110419a83370676477409391e90a760fc422586f709160714843444b866a0cdc00286f123ce465414e878d0496454a220c335066e0cec8ee812723d2478ca91848b210e4654a609152838714ec09383f100ea0cd419d83db2a02510ca918313062e121c8fe91570386074c4df442f87e2278c03a81c086db0cd403a812724260cec19b91e107b648348fd848724221b54a9183f113c6268c56b809b137210bc00d836d06b22a021b6c335066e1604420840110da1f1c1b6442f87e20cec19a8075066e47841ed812723f6121ca919213241a484436a89e31f263c0c6e5890501060f7480d43f1866a0ddc19a80751f2606bc87d40db83a6342204cc0991f6206bc8924099836e026204dc09b024e0cd419d80db07e20f6c20b842d0882422c24895232402) (q (ReplayFast.packedGroup 6 0x2e44b741298b36248c4978c43121e160c8ac836122d1038e048802100ca14e402d824f029a127c25c84bb01c603cc2cd817f030207fc16e8129047e243a094c0f303fe166c0dd81f712b602e41f0812883ef008c0fb41ff9a0a24720c0c0030b36019c051899303fe343c20f8f1e82ff024402d8539049e053425c80e301e612ec010806500f2150c0bf83510146264c0f6818081470a540518ed6830328c45208993030223620bfc4b50aee1264101843481c7016c29c824f029a12ec25c8091004207240339519010616540bf80e305fa08c62e686f481c7016c0a684b9097654642ca80350af6006c25a849f00ca15dc1778231021a1834314830d045e06ec071875b27a23864446866715be37a44c0423180b61d020bfc05b0a72093c0a684bb006a0244a8c81850af6020c00d84b50972127c032806700121bdc07f82a704f60af416182c1021608c420d84f107861484123892702fe08ba123c1bb048e0c2c070894284f7024402d8539049e053425d80352a32061407f857b0106006c25a84b9093e00840e4806500124e9c084856f059e08c420d854f0376091c0708a41146e21c45224247801226044bc8871130508c6033805b09320f7427b40918a72016c18a823305fe0244118824f029a12ec25a8ca9006908c629c806700b615dc3288caf07ae0f8c0a684bb08ee020ca25409183c608cc18e83250042072429c806700b615dc00480910522166c118824f029a12d438d82351b2206f403f854301f610d424c83e91a9a2d940468b11048d093e29c856707aa126a118c2330b36078c17f83150a72115c033805b0aee194465783a107ae0f8c046814d08ee13dc9d380790a863c4478f94471e29028e14a8d5b1d4d02460f182330a72016c0c682850b2a102c163402180ce15dc05189ed004202440f18917049e27a4118818d04f60c54119828505fe280c2ca89e713d60e8410a8a0b0ca20cca118c9ed0a72016c004851b0462008c25c814d081627fc2cc85811dc109ee0338189062e0c7c10682a511a627ac00f8d131dad093e130932d0c92552c118c9ed0012146c2cd870900463b820fcc2ff1701024605189ed00ca006c0488083006a245c4b184b101c227a41d582e90fa9038616f80b9160e2122048c01b0146019429c805b09760bac0a689eb0756102c203840d13d227fc4f988d30e0a07f458d81470e921cac98a92cf022a279c052893e8043008429c845700b629a40b685a708ae0084534816d18d6028c4f6853900b6078c48b8091081a01e40a68963097202e42cd82c48123008c258814504d60194033800900fe234c09c840303f202443a5874f0ebe0384124824f1df6341c18882a7052e0a944f540a3804214e422b806700b615dca75807b014631ac534823b02da00cc0f18d27052a194425c814d0816166468782490589028e1b784cb00f600841a8845700ce028c0f1820b0a863b5c68994511dba13c49758ede84170634100820b046606220f1cb950765028e1b7807b00fa019ca75853900b600240f1803100660a4c25d828b040204240a681650936075c0c5811d014a029c205819729f239143668b8d05a255945c583a9170d0086033802104f60dbc1b483dd228a45cc14e81e3004209ec1b7836907c60f7403d80a307663b6c118854286d3132c29c806700b613dc1b4914522e654248b2436f80fa104c9d3427b804214e402d89ed06de028c4f483b3122e108c2ae83d504f5108e8328edb0172007c4b1807911a50ece29c806700b615dc25d8dc1264e05342ae849b062a0f5ca65436f8042019c02d836f09760bac2ae89eb2a7e45121b7c0210a72019c041891704be0efc4b1827b228a41948b990cd1ed202e40d7943a84f712d4033805b07ba11d41e184f704aa27ec2ef9154804314e4033805b06de00841ee855d07aa0fa423a8373085a359425c84bb038613dc1308083082627a44b183c31406245c50580b90c6e0954848402186de006c01080650a72019c0f189eb13da0bac48b8083006a00c425883bf12c6083430c84b9137a280c6be827b05fe54649dc81c3141637a4a12877685ff019c21142eb80ca14e4033805b097605341df840b080e103409c810701f227fc01988d3054a27ec49f82ff05160e5c153861e83c714e4033805b001201f403d8031006612ec1458201031605340b2849b0d4a078c205840706260bac7378a53021208e436681971c8a084c508436f804214e4033857701460dbc2b383d708160f54206849b076653ac11886511b8211c42a1842e8767019c2bb89eb13da27a4469938b085e370400f891686df028c29c806700b6053425d836f07660f7423a842d09ee104c4f6891713d20a54011801f1316234c106818908470c5418e82a48827019c03e8b9e8767016c29c814d096a12ec25c80a300420ecc4f58a2f00f611021d9c57700b614e40a684b506de126421a81010e350dbe02d8539029a12d425d84b901460084033857706e61944a7589eb13da27a49c5844b0b9a165466840a380ce016c1308b950c920dbc1b980a305d20a9418e825a86df0f4420583d506dd0086149842d004209849968649012a0eac05183d108160dbe20683b30b2a1c542a1844c81470eac99682610c92025403385870a72016c0a6849f01460dbc20982f10416150c102844c86df0984319800913da) (ReplayFast.packedGroup 6 0x129c6c290a1210a4174230824502e6266c4ad83630a8a1e52011c9a91252008c53741b380b615dc1ac8334821b0db47568ea7021a310a08bc05b0aee195c3378190821b3a9c0518ebb132627a451d896908d609dc0e795490605022605d80350042019c2bb80090a8602242cd8599021a01fc1b681c929d60dbc2e88ea91d7a195c2658eb7053a172c75d410d881608cc02d813b039502262a180bb00ca00d4010806700b615dc0048089021a01fc09c813b022e194c32b8233195e0f5c2c541178a8600d4051899313d228c448e81ed04ee12c4201927c821b02ec01a802100ce15dca75807d1576195c1b680a303ee3aca05dc0350042019c2bb82130a8602ec0f294eb09ce174432b8599014607dc08640bb800600d410985430042019c05d840b0366045c2cd822106da3aa475e8ea71d220a745ef42218466016c2a081cb8b56053208bc1b3006a084c2a1802106b6043408b82370146264c5398a30822f150c01a8a511d4e045c74841b38176102c010835b00b615dc13081f9017205341fa85cd0732193a05dc0350426150c010835b00ce16640d9810d0466089411085670d0208b411b81f904b60bcc19c80bb0bce072c68942378aee195c6b5836c845b150c01a8a511d5a4ec47554225846615dc2ab853f01721a040fc8656844300d410985430b3204340d9802106b6019c02d814d07ea17544d38375014607da109c02106b6019c02d840d1a2a02841c38317063e4cb415280b9029a0fd42ea83750ded02e600485351649023e033857707ea0c3c2ea402180b614e401080b904ea0084047805b0a7202e40a684bb006a12e42cd854303662aec086870903963a5475f946d1db1072e00185e703a23a4474983b11d3104360338e9f1dc2043477a41b38a8600d42cd8067066e023474f8ee1021b3c7c2fc8eb28173023c010853900ce00242b3840b080e10341168599006602e42a181b3021a070411e82cd037a0c5c62641b3811e103429c80210ace102c203822d0172150c019859900ce016c004810d0382065c165859f047a391418b932d027a0a9408884f7084e02c418d84d7011a17b40948254821b000c19485ed046e2cbc9b381b2817300cc2cc806700b615dc00493271b8251d418a8325063a0bfc046813d0212029c0de862d0b7a1b340f1814f1e2e40e491d912f273e4812047c0210a72019c02d85770012023c05c84bb051605342058407021a08b4062859503160c5c18f8207027a0a942de81090e8e029431881e3029e06143fa8a17150a2a545488a8d09521414173418596e2084c4e040c585164c9c00d84070816072c052811d018a0a2c01380670aee16f43a3862f0ad215ec0c280ff05a6078c0a7820316e22e245b789d9138223441128221038d08b602d8539029a00241e6895f09e21252101ca35142e38ec54688e304d20ac40e341e38b7a0b44ab0414f80ce053a0e5c40708160fe4145802700ce02cc18d933d047a17dc02f82d1029f3efc7c28f331ee217e47a3410d80b614e425d814d00ce00240539177084e1254071c3cd09ed02e6010853900ce016c00480b9029a102c203840d006249040c687150b2a16f41198189062e0c7c09e82a50d9e0444071842726d21c82071c13d001204442ca82330b7a019c8df8669092e1bdc2788b8d05a20df41168b8717162dc421282548173008429c805b0ace12e425a80b104ea0a1401880f2812b27b448b801f11a5023e010853900b60984996864904fe06240c585950816053425d82668043019c01081c9011e098499685870c9207e43198095017209fc0c4801b00da020c1df93a7093e12d423b82b7237e1834117887915be260453c8aa10ede2a4205cc08f04c2192499680950042072429c805b001202440a68c3304fa096c09c8d9100fd02462cd803507ae102c206808d0a86072a047c53900b6023c2d3808f0036038c319809100ca14e4033805b0aee02e4205825729762cfc0a686510af6127c25d84b508ee17340418779271617ec1c693a70b3e0adc8df860d021a248c48e892f124e09bc332888d124a201c21d410d90f226040708a408173023c048853900b602e40a684b909761654a8c40b9811e006c071809100420724032806700b615dc1fc856707ae0f4420383d5081a4edc12f8139195e194405c868303160cbc18f820701f616f402f86cf0bee0b442d78f70817315dc328840d080e0fe400d857b030a19a407f811d01720e5c08682c30b7a017c2fb821305a20a6a05cc40d080e019c004810f084e0f24059823d029e2e3402f82d11f0a176c7b882491ad9023e071809100420724032853900ce016c0f180b9097219140a681650aba0efc1eb840b080e103409c8203031a06245ba8669063e16f411c86cd054a2e3410988d70dde289c1688a1114522704344808e840716642a181cb03ee080c75f8ed91dba3b6c983804516c5080e2cc81cb0392058c217899b28aa0d7c78241f79462264c2c08a3e8397019c7708ef51e3e3acca608f188173078c0718633012200840e480670aee1944079859b017205fc0468ee11dea3c7c75981cb18860924a608a3114820e6c51f417f80ce102c2e685fd062e0e82094c0031a1e019c77093c71e3d02e604880f30b36078c07180210392016c2a181ff081a01e41b9812902fe266c4ad80b9197633420bfc023058a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e402e4077811e020c03b408f8042007c011805100ce016c14380a5264e00cc206814d0a6a138405c4083804615dc0108657003e01441ad806700b600246e08805170a00cc2cc860d187e1034a5d814d0a4a14d42a080b9173e042c04f8619014e05941f58b930106023c1a583491462292451b8a35168a25a2047ca6f156e2a6c4bd8b45150d020e06d833b01063ddc0d790da81071e948de83b9173901de00180230aee008432b801f00a20d6c02d859b083201dc99382ff017205342058181011a05849049133230e0ec485b40778b36008400f802300a2019c02d8577001200cc206814d0a6a150405c810b05820a9405383170c5a027c30c86cd02ca0fac5c98d3b03c616f4046925280a315dc263864f04c2106407886e68047007c01080090a7e008c0288313062e0bd417d82ef0212029403b84c7098214fc03380090222016c2bb879709ee0adc2b394eb0b36194c11886f5011a18b41f186cd0b7206fc07880a103c629ac8c181d1207101de010801f0a7e008c028831500b601760a68a8b264d0146033857700a232fc187405180b6131c6e08a8b0299008e29f801f0042019c02d85770516008c0c884c700a2096c18740518a7e019c2bb831705ea062c32982310b29008e011801f0516009c0b6806729d600841ad85770012159c2058407264e01dc169831705ea0bec0c5821b022204242bd84cb014e02940cb84330b7a1d1c0f1845d029e080c02890bd20fe452c82b4051867635f402e80510efd01de00f828b0ace008c033853f004215dc004825b061e1be41eb83cf027a22dc0624023803e0a2c01380670a7e008402d857703f20bbc0e18397061e0e8415284c705820b0c0a685bb080e0f5c02f81e3029d007e0108023003e023c206820d0316024403b853f05de02ea03bc09103f2008c047807700420d6c033805b0aee002432b80830aae14d42a0810b06da037c0b286bb01b6106412b8b930b7a1d1c0f1909b217a42bc1fb90a681bf023ca4e802281b7141c83940838046023c206805b029a5274001809103f215dc01086570526007c011808f041a062c0c4808306da16ac20c905d1e9600f4a4c4091803e008c047820d0316062420680770042019c02d80090172053406d80e101be03fca4e80830222042415b856f059e16ac04885bf093903862bb93c481bf036c047801f004608340c5818904c2037c077859505fa04e471940df80b6023c20680b9029a007c011820d0b56062a06dc05b011e103405c814d003e008c106818b0042019c05d82f506ea08c42d585948177019c2bb825b061e045c37b408f803e01dc011802106b6019c2bb8009006206340c480f3062e0c7c99682a50172023c32b81170df20f5c1e7813d0ac20442047c01f004600c40c4831700ce0c7c15280b9265a083c0f4818d0af603cc5ba820b00420d6c02d86f7011e037c8ad831b0c1a19d42dd814d080e078c5c680bb01463c8475a8f0d08da28ea05dc35b00ce025405d8b8717160ed406d8a7f14de29f451882dd0c76060a06dc5eb06c235f205dc00901b5023e0188009011e028c04a80db0062028c3b482a90176064c2f540bb94fe29bc53a85c51125023e3b489e9146224745178a4911b228fc201827305ae0aa42e29312803f008c01080670aee0c54119827f05fe0a1432980b90dee10640478205017600c4183857b01be007c0518ef91e460a74517401f812a0384518891d003e2362070c76901c224a4462892f123e07bc08640e18aee194c070801f03de29bc53c8a4f021b0aa49c940e191da063c05e908481bf00c45078a131236235c00f80a28177008c05d81870ea102ee04782ff004602241928077031a17f471980918172019c02d800901060f8c27b8110811f000c010823300b60bfc05c802301120534264827f00ce0c542bb86530dee10641ad8595031a0c1c663808f01060db4228867720ba52ac7a54089846602ea03bc02300ee022404880bb8816103415d409180420d6402d81aa811301dc0108577086e13c4219835900460d6c033805b01e654640188595081a0fbc0a683ed0106111c2f285cd0c9e09841b68419218a4214863905d095e42ea03bc00300ee008c0b6802100ce016c11982570366101c206803103122dd418f85bd0d9e078c77b8ee31e063ad4746803d26ce207a03bc0210aee10dc278843306b2008c0b6806700b6006c0c680890466095c0d9818916ea101c18b831f265a16f436781e30122195c33486f904720f5c0a78237030a3f44853807720d9024625f8233089e19fa044c02300360634010835900b6165420581aa8047022401180bb0042037c04882330366096c178825e81230084044802303f202e405d805b012206aa06fc0210aee022421b8023017604e407d86df04b5022601181f901724cb413080bb006a00841ad805b0aee022406f93a70272096c119859b0122193c0a6817f0992023421c8f0b1d66348478a40df804202ec011826103f202e4033805b0aee13dc0b283e307324e52044c03519e6150a011c0bb00ca00d4010805b0aee0224206807906da008c162890f1326256c28c80e101be195c1ba819081bf00844d4899b06b6037c31c89b103661ada06fd0b706ca4282011c0210176022403c836d01be01ec2068065006a0d6c2cd8117021a07fc0d980230696310c30d834904da) (ReplayFast.packedGroup 6 0x150471c814d00ae015402ec02700b9015645584c500b602f4487805102ba0de40c640518e3a0d2a027c02100b6007c191806700a20154a75805700ba0db402784aa80bb41cc02cc0032609015600180090a3615440268a030c724c1483940518042016c00f832300ce002402885350a7e02e408582c1054a0c5c02a802700af106431d804d136d01561b6842909550146010801f0812016c19180670ce605342628217004e106431c86f7004626c2013d07309fe0e8c0e983e32181008e18a8317004d008600f840900b60c8c03385771476008455b853f29d6064433989f7098a194c1878929046238e418a831719fa008c4d4802783120dfc0c5402382da058c372859720d5008602d801f064628ec03385770da6195c01080231352009c20c82330ce638bc2a080b9155a2e7c4fb85d502c61714837824d2299009e02d801f0646008c4d480210aee1b4c32b8a3b0812019c0048051004e13140a680b90a820bfc5cf897b1dce27dc476807f02c601a480040519556019c004810f09c22dcc50f82bf0586274c55981510d0e4502011c0210aee016c00f83230da6195c011804d0832009c027c4c5005a5442026c2330b25009e55585770da6195c51d8067004e295c34691d9232609248634027955614a42bb86d30cae28ec170806701f20db45cf897b20e604b44fb81d316d1008e204806700b600240878b7302160bfc18f85410312062c1bf814c8043016c00f83230da6102429a8673029a106426284bd015e15dc3698657020203ec52b836d12f62f9c842401f8042007c01180510516009c02e804d0d76013c02a8a6f11da2adc54389d307fe1bfc02c80570a6a041c080897b129a2ea42858cd7019e127c03280690572030202bc28b004e23b454380590dfe0ffc0a38009073a2aac5cc852909fa19f454d932f014e006c394894c80ab1aec2bb86570516009c1ad805514922a5c53f890313c20fec251805900ae10dc3914057820e04044c289590a5e02fc6948cd680ab1aec2bb86570516009c1ad80550c760e5402b810100be1c7c7bb40578c7605b42bb8009086e0e741a5806d05721c7406d40558a5a1bfc0048a3111b228d44e184a307f6051c02c8cd71286023c080867d073a2e62027c051009a1aec01185770042017432b801f0516009c0b6835b00ce016c0048407009e05340eb854106b2042c5cf82c1014a029c03f82a5062e0f2c0c58ffd00aa015c03688d9147a25a44f48a3700d21074038406d869618ec38f871d20ba178c8604057869629244c28a0b069202fc27f405594de23b451d8ab71536287c55589d312f6100c40e826909f607d4428404f803e013c028404d809a02e400f805100b6101c0a6804f898e11ca026c0230aee008402e8657003e0144145802706b601b4026843905c610cc1a580550a0601dc02788dd11b20fec1a1863b05c2389402b40778696292453f83490686468c1249090809f15dc32b835b087210cc1a582e3009e28bc52782e100ed013e0a382e307fe140c37f852d106e22d42bb865706b610e4219834b05b601dc51881f1053a013a03bc52d0dfe36543f783ff028e140c2bb8657068601dc20c805780ae468a03bcdc1100a006c2bd837080af1bfc2968837116a16cc36e94c12121015601185770042017432b835b087210cc1a582e30172007c028828b004e019c02d87f5146a238c5298a97080618ec0a38887072a2a240a684f702ca16344f984ff0492098a026c00300da02e401185770042017432b801f00a20a2c013835b00b6015c3fa8a3511c6294c5428a97080618ec1708147098202a4053814d142e2524205821504d20aa454691a31f0e46c48a881fd002e0d7c02680551c464c4a02bc06d003e014414580270046015c46e890311b623a425183fb0dfe14b405480a711ae232415481430a1639aa02bc0b900ba007c011805b028e020c5248aa714c6130405480a705aa053451489590816085413482a900ae142c56a8d3900ed020e03680230aee008402e8657003e0d6c03380830a16023c04889450c46252c0278627042a2502048c0a5014e295450d8215009d023e1118a36810701b429686ff00ba007c0418a31146e15540539315022a250a041c06d0a5a0ffc0a380b9004615dc010805d0cae007c028835b00b6002431d82e1072a05342058083149e296c52a84a30a66029c72585c302120e944f54083809e085404180a5014e286a041c28b264e006c1ff808301524cf44e787291295020e29686ff07fe284c4a084a3055a384a027c0030c76468c7c391b1002e013ca08406d8172008c2bb802100ba195c00f80510516009c02d88ed14762adc5438a57028e1bfc170806d15361304054814d143e029c205826905522534556850b00ef07f46bf406d91da29bc2018a8705c6140c1a1806d13a6081c0e0933d037a065c166859f143e25343368ab280db1bfc0a3806700b207d41558f991ece3e6c36b824280bb007c028828b004e008c010835b00ce016c2bb800904c24cb443981f904b618cc3278189031602e4169831305e6131c12b801b00da15ec737814d0212086c2ea86cd07f2101c053819703ce08f40f1838d171a053c04182e300ee0174537408391d201644e740778942140c02e89ed14fe29d42e285b280bb10ec1a1880280a3008c00f802100b6014403b81f90502)) (q (ReplayFast.packedGroup 6 0x2c340698123005900ae001802300560134019808d0b2a00a400f8067097611fc19b85431e3e2d8420f404d8052007c033804d00a212ec23f80b480a301340148557003e019c0288cdd1c72035a028c02300ce00ac0148567003e15dc329939504b201440748035013901462ab801f00ce016c2bb800900f22c341f1879709ee2c2c088404d8052007c2bb804d08fe193a026c003004600ac04685950052007c033804d00f2377c03d8a5f01d200d458680d108ae08ec02794550d46048478f94fd1e39013e1c08f19240e14dc913404d8052155c2b38023003e013425d80eb06b634542ea83f4809b007c0118029005601342ca85570ace546472a8d15062e175412e83f508fa0352026c567064a03b472a402b8046165401485570ace007c033818d01d644ec0189519198e09fc06880d5026611fc1fa8e390ba900a6011801f00ce016c2bb8029024604d40998137029a102c206802d019603241ad830f0ca61064026828b003e008c02d8029026e05342058595024604cc206802d01960d6c2bb80c90ca604d4033830f083200ac026c595011a00cc8999187241248a478e81730a6d00b62ca806700620cdc0c6808d0a863b8478f8e9f08b20a743a140298046007c02d800900520bfc05c8109022205346cf840b081a0224073804c8053008c00f805b001200a405c8109022205346cf840b081a1654015804d023a00b2026c033011a165400481110996019c06980d1066e150c22b823b1e3e3c049d4829d1e2a293c529842701f900b6011805b005202e40a680090212102c2ca802b011a04446cf80670aee0294053862d0d9a08f41c781e324a23ed426d912e8057008c00f80f301ca5462014c023003e019c02d80290a7205342058407081a165401580d1005a062c18b831f054900b62ca80670aee0234019802d0582029408080a7054a2e7c31682ef0baa0e2a016c067005a0afc017c619062e0a92016c05f0b7a3a2c7b78f591f6a05cc1dd402b8b2a019c06682e900620a940c682c1057e02342a1805f1d1500a6011801f00ce016c2bb80d705d2254c15280270c9e4e5418f82c1057e0b0c0c883a1047a18ac203840d024a017c0c581e306120b644c74023803e016c2bb83230812008c0c8814d0c9e04dc22280b88047016c191801f016e019c2bb849f098a12f42b68b0d01a604d4011827f2a3a00ac319864f07421bb43b480af237e03ec306802d162e24a4496892b124e00a4462402d8dda2ac45508acb157e23e4014c405055d008e00f805b0646131406981350ada12f424f80b700ce15dc011827d04ba18cc32793950742170ca3b80ff047207a4057860d277e03ec28487470b3e04c413c8663162e222c49688690afe1772013c067057a0a92011c4c526f10086033857729d64dcc327825c803f016c01082610aee007c19181f9017219cc32782f504b610240a684bd04fa1314058402180b6007c19185770042195c329853f0ce5008600f805b0646019c004802302da009c0108557098a22ac26184190dee08c437a8e39062e0bbc2cb836d09d60b141f1949a8043009c010801f0812016c1918067001206440a684190a6a15041ac80b9046638bc5cf85d5005a11a410b8551265200a403f8074805b016c00f840903220c8c0138419046638bc0a680b90a82019c29a8b9f0baa20f41ac8023004200b451f8a4913d2171418090b12842119484e402d817215040338535173e0d6431d8a0b158e058c1a5907520d241bc1ec83e709a2049a013c0230042007c204805b06460d74033802d046619cc71781b30a6a150429f80b9173e1754017802720ba42cc4fd841d28f64242017c0670012042c16082a5062e2e7c10b8551014a046c20080510c32123a016c0230042016c00f8323005a00bc2ab88ab009a01440ae837904821404051404da0e64174027817506fe42da017c0030046007c204805b0646019c0a685350a8202e45cf8293005e0db40139073210a417448b8a0302ea12cc9518173012d00be02d801f0812053405c80670012150429a810b05820a9418b8b9f005a00842bb80a5014e18b430c802f0aa219dc4f3402f8046008402d801f0646009c0b180bf0676436c0a88964805b008400f840900ce016c004802d005e053429a854106b202e40268a3d02162e7c4b48029022627a403f88d9011e01a420e9034805f008c0b68021003e0d742ab84c511560dfc1bc802f069601540138cf121410156010834b0046016c00f8323042e4d3403c817528ae1522016c023148209e43818021003e102402d832300ce00b448e8145009a053425e88ab146e013c10b8e391492015451782db00ae28f415b80fb0256250c156808b1afd015e346841d249d015607c80ae809f41cc82e81731d75013602d801f0646019c29a854101720db45cf802713d100b600f840900b61314994814d05fe02e2011c01f0812016c191804f1326013402a841900ba008c0a6854101720db417f802d2651008e02d801f0646013c4c9804d00aa106402e8a49004229042528557098a22ac011891d042e05140dd813d00ca01e403e88d913d207bc172805700360dfc1bc834b269a069c1f88a0f04320a143d48b3f24ca28fc95c8be480af07bc0c685910af628fc2e284051a910156204806700b614fc0c880230ded013e010801f0812016c1918067009e) (q (ReplayFast.packedGroup 6 0xfc0a5405b887e505a02bc39f034a156a02ac6af0d1d0146001947e809f000c423404d88d2094c9fc8c770f261e44964887f09d24ffa016c659005900ee0018cda806700242bc403180060ec2017c227005500b693b926506aa37ec0b4402b80063462014c0032575009e001841e804718249a04021800649aa00fc003255100760e9801c8013009c011800900421aac004805d004e008c010805b003e070411e8028803f00ac11e801e8057002402e80270046008402d80298ba6053200fc009004e008c0108233003e019c2058407081a00c402f81e306122e1c7b8832900aa062406980d1062e1924a8e4009804e008c0108233003e019c02d8009005614e425c814d0816101c2068031005e00cc1e6855d251212241e984f70fd610440f2859903122dd418b85bd054a1d1c08881e3171a048c01d8095005200b201dce8d1e060ea4789402f804e008c02d802b0a72008425c814d081a00c4203840b04660c7c16582cf031216f40f18599005d00ce02d802b0a72008425c814d080e102c00f8067006602ac01d87470382078c017804d0592122c22a404d889e37dc2494033804e008c02d802b0a72008425c814d081a00c4203840b0466007c2bb91bf01620c6c1c7823d03c600bc2cc8e6f0312124c18b843504ba03ec068402f804e008c2068031031a150c1948ee31d9a05d478b402b804e008c0108233003e016c00480d301aa04dc07d955700563904043814c8057008411980270046007c06980d52aae191c09b8b0d06b60fbc0f3840b03f5009e010805b0646013433940238042131c00f806700b60024011853901960534205840700560424013823d0b7a0b0c01740278012007c01180cb0056042c084805b0042131c29c814d080e1034205823300ce07040f5805f03c60c240728027084e038c02b402781660a64013860d062e0624593402b823a019c0198747004208cc052801f0046032c034805b098e14e40a68407081615dc0e081e301ca029c3178569035237242cc82010baa2e34015825f02b21e9c01485c5231100ce010805b098e008c29c814d080e102c00f80cb0b7a00ec72281bd01ca097c18b82070b32201432292890baa014401981d103a6013a034c05b0042131c0118539029a102c00f80cb0466019c00482c102020a944af8b9f062e0bbc2ea825f03ce4a243f5812f0b31013605c804d05820172011c01f01ca000c1ad8021098e016c02b80230636029402e814d0816101c206823d0382017c0f18e8d1eb6103c7b88011284d017600f800900b9015e01084c7003e016c00480a700ae053402ec1370a6a042a02bc4390042019c02d840b080e103401d81c100be015c0f186210d95015e7468f5b1f263e7c0088a6480ab048c0998ae91e6500ee203840b0042019c11e86212acd008e01084c7003e019c02d8577001202cc08e80230c5e1b3c026814d0816101c206803b1c8a4732026c01f00ce04dc05c80d705d20a9201dc05b004202cc08e80670aee008c31786cf0466102c20385bd1c8a2dd40de8599062e2014152835b080e102c2cc80510c6610342ac83f90aee10cc010801f016e019c02d803b03a6074402783cf0baa13dc323804d02c607dc1c2404d809a26aa027c4850702013c7518367133500ee1ad840708161664028803b0065014600489ed0a360954448403b8c661034205855907f215dc219802100ce016c1e785d509ee191c01d8ed71dd63b7c76e84d11a8900ee00180090222048c2cc835b003e02dc0b08d45009a108401d8f6f02f63d32026c9a5119e26b44d48147166d00ce2cc8067195e00cc1c0918522da02147724033a8aa076422f8e9480470084059811d0aee10cc263801f00ce016c0048b850d9a008c06b82590c8e0a9405c8111029a132c15b84f7081608f41c783d10b1a0f3c5c681e30056121403a802925a6462a014c1d303a22862011c0210ad215ec02d80b3023a019c3668b850aee131c00f8009024604cc09b80c901f203ec0a6865712ea102c203840d047a53ac0e081e3004600ac014802d80063fec01d8f708057019c4f58255171500a60e781d106fa080a011cf031dc63a840e88254804300b401080290aae159c011801f00b600cc01a802b04fe034406a813304e900ae00f8033004600d4010802b02665272015c02b0042084400f8023006600d40c5857b0052006c24f80b700ce002406980d1096a11fc23c85872a3a254c1698111056e02c490a860d045e03743e5875b15be50bc4c04033804215c401540218052008c01084bb096a00c41048003003e00a4010847f00ce00ac2ab8231004612ec018847d096a115c24f80b70b36150c55d80b128ee00cc2f68051009a517476240519dc23c2c5b0812918d501360018d0f00ce29cc0ba8a7914fe3bac7748637083d00ce2a1859b0062266c4d8890f119e262c4db93591a5a0ff420181ef05ca1d84931872b012606e43c28988804300ac014849f0aae159c011801f016e15dc1ad802d00622c3406980d5099201bc1fa8135004210e42e6864f2b0e555c2a182ff04fa4d8c2cd85770c9e0d6c03380331dc23c7c77a8f0b1e3a3c5414e92aa80671c242f380331d26074475f40338b360d6c033803314e605d46898a4e806726a44d8890f131e26dc1138635162d00b601480e9003d00ae014801f01d200ac0268023003e) (ReplayFast.packedGroup 6 0xa401d80b4805302bc0808021005203049d6809f245d02be08c80c102024eb40578fa482330d0408c410182aa02d40108100807705d4000803a820300040808b5c82ab4eb40aa813f02bb05d4001415581ce055205ac0b5275a00840609197236a00647bf80af807a02ba0adc015007a2174a514155804203047d34119813a00a204ac33d013901b6124802a804300a404f8020805b06bc1d481188043025400a80191f1e030404a815502b6057400a80190002008401680e1011e3e547cc82930ff601b20aec01500323e320adc029012a011c0428157802a00647c54155816a0256060809502ae055403b415782ae039c7424157a7c6055a0acc0e71d11055e787813f007a3a1a0aac173000502569d680948293115c11d813b83a631aa092c13301ca105c9bd410b88ae02c60728b0c812b00a4023800d012a039c98f40a5808e13b409d810a812b0554060812501623e940d7803d014a02540448227076e1e8c91a9231247e052491940b18052030401880e7027e053c10f800302da3d0c09980e5258a55cc058835d08ae4a7a092d1b31efe06bc01e92e701121f7c3c387a3024a48fc8dc41558052011c04280c101ce3e720a9c4cb2731053e2a984d48293179401b86bd087205242dc4143a38a3e040e983a9035e0e4a003c0070ffe0ea41c893fd299104960d7809515ce0edc0b691b72a3e17941ae80631a5e46ea07fc1dd01fd00860108124820305d401dc0e100b2024401d821503264a940ad4029820200a4093c01500323cb2080c029018f074406340fd82025242016c4650496022c01680fc805303040148107275a049c812949f1e5d049e797833d007a06bc0408127205d04a61a885c303cd04861bd93d7293a4b1206bc043282e001c2d193850ffe0d0c5bf4029805202d600a80191ef501b63e28aec805300a4036900b02ea03a479540a3aa6e54c41cf85d710c101b6014812102463e0a02bc0430bca0744a06879d0ff2067c02b933e80d71af415993991cde0cc42dc4063806e1af43e685b8809b175c72c4029a75a0a340609007009a03048d98041005204a48db8cbd20f607442f2806304762fac3c98817232e01ac7d5825926fe4b84036406b84762fac3c987e9280e46f2031c06300d615d405186e315da195c27184570646547c0b68a68814746f423280b501460bdc6d780d68147179497081e12a62028a05acdaf13f101ae1a88547010246f4232806b0146078417b937b02863bc2051c201064a1054949951e80d73ff405186e9080e0fba031c5e505460a840318033232e02d42ad85bb00d61a6436191bd0cae101c1b540b5a5c202d47fe86e91b4901ae2f295310b7646ec34c85b51ffa0d7472840638bca1a8434e8ffd25c216ea014c029237101360609007018246cc060814f234e46e419e8547010246f48dd806320f601ac1298469009a2204320816d02e61964a9d8ef080c7469c19e80812376151c8de8def1bd650c41e9804103a204a48db85e507ca05348cb84f90d8610fc2dc85bb073e06941a781191efe1f643ed82290456499439b816b02ce018c128816f1afd053e06081db01963dfa0a5c60b164104b6244957281bf19a41598cf70ca1031e0968058816f08ec0b581c91f56102c14183ef0a6a24e203cc07910f902d6a8f817d2a6502560638094814f0054053409382e600440018076805302dc0d881d3008202dc04980a101be025c05a8029035a0b7c43181710e7a39640e38cc4828f00f4098402b8056055401d414584961f9a024c0490019050e0b98a68827b09242338c6a821f00f408740a7807a06bc06281d10f261e8c0b5819b042a029a049c04103a2523404941399fb6005c7934135801e01da098c01700ed04be0e980ca804b162429180248043054c01040c7818e029a096c153023904ae7c88123203104a60d8811c824f089c053412583a60162057c1af015d048e00a81af016d03760e980dc824305d406f411d81de345a08dc2270149045e04687e906ca0d4a08ac44f006d044e2328388800b092c00240bd808a074c05e4111853a0382075c227087203aa087c01500ed04361d4928a81c3013c03b872501c20682083c0a1009d034614e80d0820300e400640fd915a022a07dd26524ee05a411d93cf263503e642d87fb012503d60d880f399d6013a078c011275903be392804e80eb074c03a808a81db130c43e400380060652075c0030e2103a6001941c81cf000ca5440e3800616da070c00302ad002600487b681bf000c19540dd80064bfa06dc0032585035600194da815b000c05640d380121fc2068c00324e9033e0018e52819b000c44a40cb80060f1a064c00905f1031600180f48183002461d40bd8006339205dc009283501ae001806a8173000c3cc40b78006523a05ac00329c502ce00192f6815f000c94040a7800649fa052c0032955028e004911a8143000c5ee409f80124fca04ec0092735025e0018712812b000c387409380061c5a048c0031921023e001926e811b000c2b9408b80064c0a044c00325e9001e0018006810f0024396408580124d7a041c003253101fe00192b680fb132c49c407b83a601d203cc6590c2d01de0018cc880eb21642e44071aa3e49c4a99406f800606c43458c2280db547ca72855a801b00240064069853a019e00192a280bf0114a48405d8752)))) (q (q (ReplayFast.packedGroup 6 0x560c89941598c160562035c5e500d50566021838926d620d207ac29d01e9054e19f803281470304028404d83b2010405181a505121f5c3ce839f10b20134a93414b802e3d4a00ac019002a3e6a084c1330211052600e9104828708d42f9413b8c8621fc00f41358d8a0a3a098c4650cb903ce14e80ef81de03ca095d3ad23ed04a600790e4824b00748834121826e3b1a08fc01d221900ee01e803a81e700f407940eb808a03aa078c037221d025e43a911c801f003c88a401d86a2025c1c6801d03cd03160628076803b027c00e407583a64aca024c3410091007600e90fd29423d7200ec01d21ee1394a4f8f56803b007409080f1275a352c08f807512cd03c609080f1024a01dc99d80c120a1049601e8f3b1eaa4bb47a64121a09a437c8658467049204ea08fcd4b2b06415200ec01d1eae00f40bf90f6803b007404b8121071a04a40728045263a04cc08f8b0d26f6435422b8d5118d24ebc60890dd02a64362090c38d219604a408fc0e502662c340a4937a818b010401e8f26812f01ec04b801701823d5204bc0c101d6519203dc0c121e9007600e8ecf174e43f200ec0c5003a01140a5401d818a3b0c865801d020243e4022807b012d031606090f5222a3b1c0098361018a3f7c08f905101d61f8a08fc0c121ea3b1c1b081211d8e0d84009811e8243115c64790cf0476074c678411f81d61eb2081c43f0f6903de245899481e3352c82540eb807a3d52073c03d2959038e01e8134819f013c14e842a818b0104aa1409b877a026a05cc0c1220902d606090e2815f0304867403b835e0992007c023015e01141c6803b1d923d5c00793a4815f03c41c6803b015e008c0ac40af80460054744405180a20284871810f1efd028602880a1015e011405a942108ae02e41908f4f004231a47c440b9a1be3dec01081af234a134431f85e903a60fa48cf40b5808a02bc05a81311e9e3e0c07180951e5502d68cd90df02b63dea057c023233243947c0803f075206bc9ad87a30286345c1f490088143025402280a100a2450c6df8dbd1fde43247b281af0a7a0ea49ad87870f464b5418281a104e207340ea82a91b0e4c64681829e814f51b479540a180a20266011914680a300ec05390f500a202bc09c8099067a028405988130fbe4484040834d2239029e01d8051016a0064053833d013a039c79740a78042029c0598fae816b014401d802123ee0cf409c809d01664052057c02323d6445400c802124723e9414e81a3025e00f40ba9233017248bc1f490a5284240a42488005246d026604a8fde80a3014401d9155016a433c19e8f6b035e2bf404c9179010203ac8bd409993324af2028c03b004645d2015c02b00ed00ee04c80af0076047c07b801727c60ea402280cf011a013c0288d03087203143d8905f024a3fb207bc11f007602bc04c804501ee040c19e81212842115c634809d1e71048604e8f30820707449f1950b1ec503de08f803b008a03dc0818111012a3ce207bc04f01c603da08fc03b015e0c840108103809e03dc04a8f2681ef4bc40028beb1ec208ec1248f3b0922227a066c1d101a1026602280af0076026419080231eae04447d940998046139402280211eae0ea499f87ff0e4a02847f083e9224e074c91f8861034a02642eb8102815f00ec05780cd01ee011419e809d023e060c090812b21f1060e8268f3f014e3f2208fc29d0bf2049c05c40f78306440a066c0950046011406680f7053a03847ed81d12a1503de88180e32045033687b8111240502be01d833d0a8e00848808005012a3f6a01dc0af019a0c8407b803b1ef20cf402280871eea10fc65c40cd81ee047c1908f771ef2134414e80cc823f047c190833d1ede508422b8081275e3dd208fc321008a3ddc21e811f29ea3dd208fc08b1076007c422808d1a621a1419e80811eea10fc4cc93af0cb64b4c71583450a4e116c30b8585056a0eba07bc02306423db2057c0af067a151c19e809d1fe2531c01191570bbe458c14e850d22ba4dc408f8d75101902be05790ca81e706bc0d040af808a0cf47b381af015e02048b180eb853a03ca057c33d013a02148b0915f015e048407b80eb22b1060e0878f9a819b007c96380830a9a03320c0c017198105fe272807682fb0e9c0e882ec82f707b45964007802e001a0b0c10100ed008e04f802282974d9c03b403982c2432a011c0c1067a003401c802300ee04e6a588f8d002a43d2096d0510042419a05ad0cf00324552011c12d004605bc09c848928420e340a580b482df04049d64155a60e05ba09cc155275a049e093813882ef184479f800f1d5505569d6815502ee412c00c907682ef26440bb905f0b1e4172015c24b005505de00c80052121036e06d94c282e3440c00b8f6282df1ef48654155a75a059c0aa816f018e437a0b7c5f9000a486a0aac167275a006400b8f4f003200140aa416782ce4eb40b4d3312195059e9d681658032058600b8f4c82bb0a7403f4155a0ba17e48a0414b89be0d6c1bc9370826f4a0c046412d8296021208cc00102b904069b385ee80130d0400440cf8752033a056c041015902d62448e4f07e6155c09b812d19f502be8b0906322be3d9c1268b0e80df023c9398045074e01bc946402582ee0d9c6e88025184100ee19e85468053008487b84e52759008601d8029002a00640108f908077) (q (ReplayFast.packedGroup 6 0x5ac02e8f64806b009401480390042007406090f5008a43e46cb85c30d0a007c045813b022e01dc3ab81211d8603ec0b68547006a0364072904d08ce09240614035a38e00d40ac80ec80530304014809a8073560c01080c1222e0c847ac40078c16001a005c057001605a47b3400b82d600e4005811b02e9002e02b804d0096045401b84390d7a00fc0209157101e418c03e854700d637dc005821f0156056c089803a80fb010401b8439022a455ca199160809b00dc21c803f0082012c8ac807d22ba01341e081471db2028c00491568147203c9c4810b20c501f601b84390d7a010408a91572866385c03e9160809700dc21c817a807305ac01f8038808300b4051804b07ba051c020815500ed012e01680a302d6055404680950b4a051a016d0cd22a6012c8b384ef08c605ac21c802d044e04540ba404ba2a61a14053816b0096036c9d540a7a2a61a140bc80a708723da40bdc3a926ed05e68a98227087e00b60168f6882eb43640878f7482e703040b54171817600120b5d155219e00640b4cafd28c90596083814682b70cf419f81e682b30cf4a3591c68297227cac39572828f3fc479480c106423fd20a2cf37203e0c84060902e806300c401241438042001204dd1750042445202ac04b09e2026c9dc805480d71b8c0354071aa3e54cc0388187097e071209dc01f252e022c932824b18fe119403f93fb27da05ac267817b027505062bd85e501ce2abc5be88ee824344040108120826f43cc01091e8826305740124129a8de01da090d21b02330464088802481d303a408ec0c120cd03a64c893ac81b710e421f80a7a2de00dc8b9406f86ba0602012c06f004a047405380f6804b035c1ee802480df043c08e4025823a03dc012802101ae04840288efb1de2011468183a91d05009608e80d7004600948d983db238a04bc7c04025823a03dc0488833009e4bc43c4808d251e205c399802101ae008c8e5835101b601bc0b980dd1986470c07491c5034a009428991c0824305cc0018136823b437c0a38f4e8207040c88e40d781ae03fe7be810f01fd044e149810881ff438406bc0f7022603fc05d80d681ff006408380fe81af035ca57411381ee013c0628f4e820b027c00240ff821e3caa07bd0df021e3dea073d3b906590396072810081bf08ec9a540dba352010c77940d7808a534a06ac1df01fd01e6245860500f210da068c341001a03dc2458104804b004c01240cd808200f479240c9808200f479640c5807a005c97340b7a81a022a05ac3ad26c102be01e80451e85028602080c700ed023e02280412055020e301814280f31804221400f8046003a039c0230251005600a817080af05940b44043871a0282001c0010005001606280050086015c0a590f280af030406a91048087030402190f50082014409040438182014408080d4800b001403c807321a202bc86890e5003a43dc041911500864c74ac1912500ae448a041d12d0192163c895407380e6039a01cc03900ed01ce03c8073011e020c05a803708724a44232801d2202560c02b9132816b010c0899101263a44e2041c07900e6023c00e8083016a1b8c265939915da0a4c86f817d21d1020e039808f003a01e405a84cb15da0a4c1c493dd010502d63718043071a0d4442d92870ff2115c932887d26360acc05b408f819a023a039c0c121c601cc06080790c0602d488f824b2a6a4ad43c9879105264b2443f8130816b01cc060807903a2180c00e86e3016a037c88b40b58182560c87a407381a201cc05a40d180f2033406490e2817f02343f48346816b044c8774079800a02d403c90d1015f0304014911480f301e405790cb0072035a03cc0b501a201e405f80db023a007206dc04302b2044c98e9100817f007402180bf00ae036a03cc0d10086007403c8141263a051408ec057023901e606880b50086007441a808d00ee0e245e0841d0fd201e41a9834521fd056689c90fb2a5e44da0a2d139028a44da0a0d0ff028a440208ec11302b6440206dc01d06a2023404583890fd203ec22b835302da21f41ae8b3d0ad200d2068c0c121c602d4060911d21ea10fc068911f2a524b6ca9a40d18182447421f801d00f3007c9c488450cbe115c03c40b5800a02d406880db01cf432c020803928c9036e05a80cd808203340b8813e81a3434402c912c816b02d400290e4816b02d4047c82d21e1016602080cc80ab10c41bf84bf2a650016011841b00aa007488690cd00b2444c002911121c213cc07b80db024d001600e80230009016601181d100820344870405581a6008c02a90cd2222001600290e080ab015404780e70182056402c90e281cf436c86a817909de433a047c055011e01cc874811d036e3d3a05fd0df263a43a2047c05521ba432486a829d011e49cc0738f4c80ab0d0402a860b00650166002911e80ab01642f28041011601540e8940c80ab023c98692730bca4374864829d01a206840e481a51ffa16ec369805480b3016401180b5011a1fa4039861d06a501ce02081d1000a03448a040598082016402b90dd21920a74a4a808f251e49cc9ec851280b30104011841b07122f04047804f011a20d429384fd0e7e49cc97887e906a618741fd84a303a2016408e92fb02d601cc13581f305560b540a080bf0f3e13346da858f1b25049e8298023209d031609380c482b7) (ReplayFast.packedGroup 6 0x134408690f2803302e4006c009007a0034a688136801b0034004c00901823e72004cf5302ae4eb2000c01f0002041404f802503620064004802317d200b2004c009003e041404f80a10289000604f8001003e050c0828023201a411428a8067028a18140a9808f01c1008e08280a1003f015c04f8164803306c4012829d01ea009c02780030e4a00460b1819c801b03cc012400181a60004011803f000e0034866911302ba4442006c023000e000401f800d22e603cc7b4400d800200fc0038023021e3e8c0ae8fa080030044000800d000e030400f808d252e1fa401a8019005e440a00cc0eb009e0314000949102023d8c068829d00fe3d82008c02301ad003600c8025002200640068029005600c602794d125e2154c0cc89708057001c00a810720460124095402980fe019c0068007068200cc069860524b500361a0829d001a019c069802900660f8c302807f01c20114922402980120512008c0190022046400c8011000e027c6a080a120450046008809f000e00a4905946d208100a6003809f002200a40e980cb1e620036063800c805340ec0149256803300ac8a180190062017c0b540318056450c00c803a8057001c01b829d00ce05d4302802b003d00be00280df277900ae22781b5065d00461a08011003a006407e4011803a00ac01780311db2004402081750c0a00e4024816a8073011401c40418022089c9d680cf00a900c600e8021005e00ac01892191e12074c2b58045009247da018c00100560074010829d00ce03bc01880791f2d00c614e80931e0a01d4783402f8056007401780311d3212142a580030ad500c600e80a1005d00ae04f802b005f007424280cb1ecd00ae04f801d019200ac00080d12042048c7cc40018182000401a8031020a09240178021004e491c03693ac806b059c0b540018002010401a8eaf01c63d0a01ac035000a010c01a804a808700040bb8043006b0f8c953804d006a0004029801d174e3af40348eb880a7418c9538035000200740298ebd01ba430a029c04d053a019c0778f48809b18140a94035804601040609094800300240268023210e427c0009099009a106c0278789024e089c0af80e880030134011909f0002426c011804d08360a3485184af024d000600080230082013484e803521290136020811d009a00140a1804b212600a47e4404d8082013c05d80af02724b9a000c0e90002106c0938023025e3d02000c0c1008201340008341009e1d1404e8fcd1e86076402980ac80ab05ac9538036809b027c2e1801d0086012e06694d08087041c7e44041808a01049f18077002e3cea020d063008a41340108111212500c60188045020a4eb400c805701ee00840888014806305ac01280410492009c021908d00624482021d0f5004247da020c16b068204b48558131010e42a201fc02301fd00ee0459277193213c41cf8357286a115c9c1403981f24dac6404037a1ba043c7bc403587be0152016c143204500a602c80248027001c0e0400d81660092005d4d122a5001e003803b0016001c8a18f65002e003419f94d7073e50dc040914e801b001c8a18f65002e0c640b5400b800e0034009800b09de015ca4f8f6c8027001c1469146801b001c01680410131001e0608021028600340398013028600a401080c1001a001c14685e5006a026c87b8039225200dca938517120229b201cc60d01224a147ab806f00e100a601080c1001a0a3404d90f727c23b22009c09f0249003601080c100260034014833d00a2151c7694029801a004c010800700523b14769801d0bca3eac0e480b6805300a40a18039001a008400b8b471ea600d400e4029804200a401c80c1007e44147a9910f075250da01fc029001a00e40a180210182007401a911f00b644fa014c029001a00e40108007002e2d1c7a9806b003900a601b8439007e004c01080c10052010a01fc1430072003401080c1003a00d4a0b911e80531af401b800d0286011c01080c1000e4414888806b0cd237dc08f8083015202ac05e84530d7e0294827814d021255f4193400d8072004c0a1804700420304319803f0052010c125804b220a3b147a9811f008a005c1d481d3017a0034a1b8da9209e15d4887829302661af4936937a809703040108013007210f4028810110ea3b42021d0e31d82010c8704029800e17942e1803f0c6600e4009841b0286011c0328021018200a48828ec501ce3d4c00b83a9001a50dc88780372a4e018c28b8b932a3e05040a58d80807f00e401080c101d604a201cc0130286008406086851b2e43d486f8ec3008604dc00e85c3006a04ec8804035800e179430386e31f56018409a80d48027050c01080070d0a006c00990df005204dc00e85e5006a440430386e31f5604d40e481df07ae394409e83830986522c82640358042004c34290df005204dc00e85c3018243d46cb813a805302540a14013804203049f08013000e00a4882814906c2040c01b806b087250cc88f40298042030421e8096800f00a404a80068053050c00383510082450c0a3946d0009001e01484ef006a05ac0059143008a001c7b240358052027c0a140298d0a00d401680c1004204dc014910501224a147a9801707520d3c21c843f01e100b60169144806b00d401c803b8182002a01cd143229200e4a6b839f28323d9201cd1432292))) (q (ReplayFast.packedGroup 3 0x52840044005800a001c03d400582e200140238007001a0214004400d809e03147aa4007800e01140028047001a04fc04280bf00110036003800d000a115c1f4800908ce004c00b810101623cea009c005001a0fa402f8008800f4eb41c680191d86014400480051ea2009404e801b0026413412480068027001404e8f51071a04cc9bd823b000f310400a8007002643ec1e283ad06ee273200dc00508ae119c82680e516190066022801b02c100361c6801d001201440b7400b82e6043c02294d11ecd0026004800d219a00f4005400d801a0064004801f016a442a00fc00d003e001c889401f800200340048019220e) (q (ReplayFast.packedGroup 2 0x1e0038001000a043c02787250f6200340838077001e00c40a7800b0439003e98f809d1e59003606081388017054400840098002001c004800b008a4f8c006829d1f35003600380e10001002e0878000801300140108000800f0094002c00b000300040b880348003000400290f7000203047ab8025001e) (ReplayFast.packedGroup 0 0x240008005000e0234001800d0111)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39635 : (runProg 6 (evenMask 217) (s39635,get4 s39635 0) p39635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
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
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h70 h74 h77 h82 h83 h85 h89 h98 h103 h114 h115 h117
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
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u39 := (R u103 Z1977 103)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s39635 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R Z7105 u83 83),(R u1 Z4 1)⟩,⟨(R u96 Z1232 96),Z4407,(R Z7752 u98 98),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),Z5444,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2921 113),(R Z6532 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z353,Z3857,(R Z7349 u89 89),Z353⟩,⟨(R u96 Z1445 96),Z4587,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2226,Z5669,Z2226,Z2226⟩,⟨Z3103,(R (R Z6718 u70 70) u83 83),Z3103,Z3103⟩⟩,⟨⟨(R u77 Z654 77),Z4044,(R (R Z7529 u82 82) u98 98),(R u77 Z654 77)⟩,⟨(R u32 Z1628 32),Z4779,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2352 48),(R Z5977 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6842 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1014,Z4242,(R Z7616 u83 83),Z1014⟩,⟨(R Z1865 u98 98),Z5193,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2647,Z6284,Z2647,Z2647⟩,⟨Z3489,(R (R Z6985 u70 70) u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z160,Z3718,(R Z7135 u98 98),Z160⟩,⟨Z1309,Z4450,Z7778,Z1309⟩,⟨(R (R Z2107 u9 9) u57 57),Z5477,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2984,(R Z6558 u98 98),Z2984,Z2984⟩⟩,⟨⟨Z404,Z3875,Z7368,Z404⟩,⟨(R u77 Z1502 77),Z4662,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2243 48),Z5737,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3144,Z6743,Z3144,Z3144⟩⟩,⟨⟨(R u74 Z716 74),Z4080,(R Z7545 u82 82),(R u74 Z716 74)⟩,⟨(R u96 Z1650 96),Z4923,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),Z6028,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3326,Z6876,Z3326,Z3326⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4278,(R (R Z7694 u89 89) u98 98),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1925,Z5262,Z1925,Z1925⟩,⟨Z2748,(R Z6373 u82 82),Z2748,Z2748⟩,⟨Z3522,(R Z7007 u70 70),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3769,Z7162,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1368,Z4502,Z7811,Z1368⟩,⟨(R Z2158 u10 10),Z5531,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6608,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3927,Z7393,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z4699,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),Z5777,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3191,(R (R Z6795 u82 82) u89 89),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4138,(R Z7566 u82 82),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4984,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 (R u103 Z2436 103) 112),(R (R Z6064 u70 70) u98 98),(R u112 (R u103 Z2436 103) 112),(R u112 (R u103 Z2436 103) 112)⟩,⟨Z3386,(R Z6923 u70 70),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z4318,(R Z7712 u89 89),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R Z1971 u98 98),Z5362,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2786 u114 114),(R (R Z6408 u83 83) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3593,(R Z7032 u70 70),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z270,Z3824,(R (R Z7321 u83 83) u89 89),Z270⟩,⟨(R (R Z1410 u83 83) u89 89),Z4547,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2200,Z5637,Z2200,Z2200⟩,⟨Z3073,Z6664,Z3073,Z3073⟩⟩,⟨⟨Z590,Z4012,(R (R Z7513 u82 82) u89 89),Z590⟩,⟨(R u32 Z1579 32),Z4727,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u77 Z2330 77),Z5858,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3236,(R Z6812 u83 83),Z3236,Z3236⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4196,(R (R Z7595 u83 83) u98 98),(R (R Z908 u17 17) u50 50)⟩,⟨Z1822,Z5058,Z1822,Z1822⟩,⟨(R u112 Z2478 112),Z6138,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3436,(R (R Z6957 u70 70) u82 82),Z3436,Z3436⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4366,(R Z7736 u98 98),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u103 Z2018 103),Z5407,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2865,(R Z6441 u83 83),Z2865,Z2865⟩,⟨Z3642,(R Z7088 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3697,(R Z7121 u89 89),(R u65 Z29 65)⟩,⟨(R u96 Z1241 96),Z4415,(R Z7757 u98 98),(R u96 Z1241 96)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z5453,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u113 Z2933 113),(R Z6537 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z359,Z3861,(R Z7354 u98 98),Z359⟩,⟨(R u96 Z1452 96),Z4602,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2230,Z5693,Z2230,Z2230⟩,⟨Z3109,(R Z6724 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4052,(R Z7533 u82 82),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u32 Z1634 32),Z4848,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2362 48),(R Z5990 u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6847 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4254,(R Z7623 u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1869,Z5213,Z1869,Z1869⟩,⟨(R (R Z2651 u50 50) u51 51),Z6292,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3496,(R (R Z6991 u70 70) u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z185,Z3737,Z7145,Z185⟩,⟨Z1322,Z4466,Z7785,Z1322⟩,⟨Z2112,Z5489,Z2112,Z2112⟩,⟨(R Z2993 u114 114),(R Z6566 u98 98),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u74 Z501 74),Z3879,Z7375,(R u74 Z501 74)⟩,⟨(R u32 Z1520 32),Z4671,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2253 48),Z5748,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3155 u117 117),(R Z6768 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z745 u13 13),Z4098,(R Z7549 u82 82),(R Z745 u13 13)⟩,⟨(R u96 Z1654 96),Z4940,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R Z6039 u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,(R (R Z6888 u70 70) u83 83),Z3333,Z3333⟩⟩,⟨⟨(R u21 Z1098 21),Z4290,(R Z7698 u89 89),(R u21 Z1098 21)⟩,⟨Z1931,Z5318,Z1931,Z1931⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6379 u82 82),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3555,(R Z7011 u70 70),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3793,(R (R Z7307 u82 82) u83 83),(R u65 Z233 65)⟩,⟨Z1374,Z4510,Z7819,Z1374⟩,⟨(R u74 Z2166 74),Z5587,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3035,Z6622,Z3035,Z3035⟩⟩,⟨⟨Z544,Z3978,(R (R (R Z7490 u82 82) u83 83) u89 89),Z544⟩,⟨(R u96 Z1558 96),Z4707,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2292,Z5787,Z2292,Z2292⟩,⟨Z3202,(R Z6799 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4154,(R (R Z7582 u83 83) u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1733 u50 50),Z4996,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2461 48),(R Z6084 u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3393,(R Z6929 u70 70),Z3393,Z3393⟩⟩,⟨⟨Z1148,Z4332,(R Z7716 u89 89),Z1148⟩,⟨(R (R Z1975 u70 70) u98 98),Z5377,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R (R (R Z2810 u39 39) u51 51) u53 53),(R Z6418 u83 83),(R (R (R Z2810 u39 39) u51 51) u53 53),(R (R (R Z2810 u39 39) u51 51) u53 53)⟩,⟨Z3614,(R Z7058 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z308,Z3829,(R Z7325 u83 83),Z308⟩,⟨(R u32 Z1414 32),Z4556,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2205,Z5649,Z2205,Z2205⟩,⟨Z3080,Z6680,Z3080,Z3080⟩⟩,⟨⟨(R u74 Z595 74),Z4022,(R (R Z7517 u82 82) u89 89),(R u74 Z595 74)⟩,⟨(R u96 Z1599 96),Z4733,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2335,Z5865,Z2335,Z2335⟩,⟨Z3251,(R Z6816 u83 83),Z3251,Z3251⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4206,(R Z7599 u83 83),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1839,Z5069,Z1839,Z1839⟩,⟨(R u112 Z2482 112),Z6160,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3452,(R (R Z6962 u70 70) u83 83),Z3452,Z3452⟩⟩,⟨⟨Z1201,Z4374,(R Z7740 u98 98),Z1201⟩,⟨(R u103 Z2022 103),Z5416,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2870,(R (R Z6496 u89 89) u98 98),Z2870,Z2870⟩,⟨Z3649,(R Z7092 u82 82),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3704,(R Z7126 u89 89),(R u1 Z38 1)⟩,⟨(R u96 Z1247 96),Z4426,(R Z7761 u98 98),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z5464,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,(R Z6541 u98 98),Z2959,Z2959⟩⟩,⟨⟨Z378,Z3866,(R Z7360 u98 98),Z378⟩,⟨Z1463,Z4610,Z1463,Z1463⟩,⟨Z2235,Z5704,Z2235,Z2235⟩,⟨(R (R Z3130 u53 53) u57 57),Z6732,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4060,(R Z7537 u82 82),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u32 Z1642 32),Z4903,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),Z6000,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3318,Z6857,Z3318,Z3318⟩⟩,⟨⟨(R Z1041 u82 82),Z4264,(R Z7630 u83 83),(R Z1041 u82 82)⟩,⟨(R Z1893 u39 39),Z5226,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2673,(R (R Z6358 u82 82) u89 89),Z2673,Z2673⟩,⟨Z3503,(R (R Z6995 u70 70) u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3759,Z7153,(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1330 u10 10),Z4474,Z7798,(R Z1330 u10 10)⟩,⟨(R Z2131 u73 73),Z5494,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z2998 u114 114),Z6576,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3883,Z7379,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1530 32),Z4682,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),Z5759,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3163,Z6772,Z3163,Z3163⟩⟩,⟨⟨Z749,Z4114,(R Z7553 u82 82),Z749⟩,⟨(R u96 Z1658 96),Z4954,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2411 48),(R (R Z6049 u70 70) u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3351,(R Z6895 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u21 Z1102 21),Z4302,(R Z7703 u89 89),(R u21 Z1102 21)⟩,⟨Z1937,Z5343,Z1937,Z1937⟩,⟨Z2774,(R Z6392 u82 82),Z2774,Z2774⟩,⟨Z3561,(R Z7017 u70 70),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z257,Z3813,(R Z7312 u82 82),Z257⟩,⟨Z1378,Z4516,Z7834,Z1378⟩,⟨(R u74 Z2178 74),Z5598,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3047 u115 115),Z6629,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3990,(R (R Z7494 u82 82) u83 83),(R (R Z559 u67 67) u73 73)⟩,⟨Z1570,Z4715,Z1570,Z1570⟩,⟨Z2312,Z5807,Z2312,Z2312⟩,⟨Z3210,(R Z6803 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z894,Z4174,(R (R Z7586 u83 83) u89 89),Z894⟩,⟨Z1765,Z5011,Z1765,Z1765⟩,⟨(R u48 Z2469 48),(R Z6100 u70 70),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3399,(R (R (R Z6949 u70 70) u82 82) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u21 Z1160 21),Z4344,(R Z7726 u89 89),(R u21 Z1160 21)⟩,⟨(R u103 Z2007 103),Z5385,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2823 103),(R Z6427 u83 83),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3618,Z7063,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u39 39),Z3842,(R Z7329 u83 83),(R (R Z323 u3 3) u39 39)⟩,⟨(R u32 Z1424 32),Z4568,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2212,Z5656,Z2212,Z2212⟩,⟨Z3087,Z6696,Z3087,Z3087⟩⟩,⟨⟨(R u74 Z606 74),Z4030,(R (R Z7521 u82 82) u89 89),(R u74 Z606 74)⟩,⟨(R u96 Z1603 96),Z4767,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2339 77),Z5870,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3255,(R Z6831 u89 89),Z3255,Z3255⟩⟩,⟨⟨Z991,Z4216,(R Z7603 u83 83),Z991⟩,⟨Z1844,Z5137,Z1844,Z1844⟩,⟨(R u112 Z2487 112),(R Z6237 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3458,(R (R Z6966 u70 70) u83 83),Z3458,Z3458⟩⟩,⟨⟨(R u32 Z1210 32),Z4384,(R Z7744 u98 98),(R u32 Z1210 32)⟩,⟨(R u103 Z2026 103),Z5433,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2878,(R Z6508 u89 89),Z2878,Z2878⟩,⟨Z3656,(R (R Z7097 u83 83) u98 98),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3710,(R Z7131 u98 98),(R u1 Z45 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4436,(R Z7765 u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z5472,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6548 u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z398,Z3871,Z7364,Z398⟩,⟨(R u21 Z1477 21),Z4619,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2239,Z5714,Z2239,Z2239⟩,⟨Z3135,(R Z6738 u98 98),Z3135,Z3135⟩⟩,⟨⟨(R Z695 u13 13),Z4068,(R Z7541 u82 82),(R Z695 u13 13)⟩,⟨(R u96 Z1646 96),Z4910,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),Z6008,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3322,Z6870,Z3322,Z3322⟩⟩,⟨⟨(R u21 Z1056 21),Z4272,(R (R Z7690 u89 89) u98 98),(R u21 Z1056 21)⟩,⟨(R u103 Z1899 103),Z5248,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z6362 u82 82) u98 98),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3515,(R (R Z6999 u70 70) u98 98),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z194,Z3763,Z7158,Z194⟩,⟨(R (R Z1355 u82 82) u89 89),Z4487,Z7802,(R (R Z1355 u82 82) u89 89)⟩,⟨Z2136,Z5503,Z2136,Z2136⟩,⟨Z3009,Z6592,Z3009,Z3009⟩⟩,⟨⟨Z518,Z3903,Z7388,Z518⟩,⟨(R u32 Z1534 32),Z4691,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),Z5773,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3182,Z6776,Z3182,Z3182⟩⟩,⟨⟨(R u77 Z764 77),Z4124,(R Z7559 u82 82),(R u77 Z764 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4979,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 (R u103 Z2432 103) 112),(R (R Z6059 u70 70) u89 89),(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨Z3378,(R Z6900 u70 70),Z3378,Z3378⟩⟩,⟨⟨Z1112,Z4311,(R Z7708 u89 89),Z1112⟩,⟨Z1945,Z5353,Z1945,Z1945⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6398 u82 82),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3575,(R Z7027 u70 70),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z263,Z3820,(R Z7316 u82 82),Z263⟩,⟨Z1405,Z4534,Z7847,Z1405⟩,⟨Z2191,Z5611,Z2191,Z2191⟩,⟨Z3052,Z6644,Z3052,Z3052⟩⟩,⟨⟨Z565,Z4002,(R (R Z7498 u82 82) u83 83),Z565⟩,⟨(R u32 Z1575 32),Z4720,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2321 u13 13),Z5816,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3232,(R (R Z6808 u83 83) u98 98),Z3232,Z3232⟩⟩,⟨⟨(R Z904 u17 17),Z4186,(R (R Z7591 u83 83) u98 98),(R Z904 u17 17)⟩,⟨(R u103 Z1796 103),Z5053,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u112 Z2474 112),(R Z6118 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3430,(R (R Z6953 u70 70) u82 82),Z3430,Z3430⟩⟩,⟨⟨(R u21 Z1164 21),Z4354,(R Z7732 u89 89),(R u21 Z1164 21)⟩,⟨(R u103 Z2014 103),Z5402,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2841,(R Z6432 u83 83),Z2841,Z2841⟩,⟨Z3633,(R (R Z7084 u82 82) u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u103 Z335 103),Z3852,(R Z7344 u89 89),(R u103 Z335 103)⟩,⟨(R u32 Z1431 32),Z4578,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2219,Z5665,Z2219,Z2219⟩,⟨Z3094,Z6704,Z3094,Z3094⟩⟩,⟨⟨(R u77 Z647 77),Z4038,(R (R Z7525 u82 82) u98 98),(R u77 Z647 77)⟩,⟨(R u96 Z1607 96),Z4771,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2348,Z5934,Z2348,Z2348⟩,⟨Z3261,(R Z6837 u89 89),Z3261,Z3261⟩⟩,⟨⟨Z1004,Z4228,(R Z7609 u83 83),Z1004⟩,⟨Z1853,Z5163,Z1853,Z1853⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),Z6262,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3464,(R (R Z6970 u70 70) u83 83),Z3464,Z3464⟩⟩,⟨⟨(R u32 Z1218 32),Z4400,(R Z7748 u98 98),(R u32 Z1218 32)⟩,⟨Z2030,Z5439,Z2030,Z2030⟩,⟨Z2887,(R Z6520 u89 89),Z2887,Z2887⟩,⟨Z3663,(R Z7101 u83 83),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3674,(R (R Z7118 u89 89) u98 98),(R u1 Z7 1)⟩,⟨(R u96 Z1235 96),Z4410,(R Z7753 u98 98),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),Z5445,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2924 113),(R Z6533 u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z354,Z3858,(R Z7350 u89 89),Z354⟩,⟨(R u96 Z1446 96),Z4588,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2227,Z5671,Z2227,Z2227⟩,⟨Z3104,(R (R Z6720 u70 70) u89 89),Z3104,Z3104⟩⟩,⟨⟨(R u77 Z658 77),Z4046,(R (R Z7530 u82 82) u98 98),(R u77 Z658 77)⟩,⟨(R u32 Z1629 32),Z4799,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2359 48),(R Z5979 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6843 u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1015,Z4246,(R Z7618 u83 83),Z1015⟩,⟨(R Z1866 u98 98),Z5196,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2648,Z6285,Z2648,Z2648⟩,⟨Z3491,(R (R Z6986 u70 70) u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z161,Z3719,(R Z7136 u98 98),Z161⟩,⟨Z1311,Z4454,Z7780,Z1311⟩,⟨(R (R Z2108 u9 9) u57 57),Z5478,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2985,(R Z6560 u98 98),Z2985,Z2985⟩⟩,⟨⟨(R Z405 u70 70),Z3876,Z7369,(R Z405 u70 70)⟩,⟨(R u77 Z1508 77),Z4663,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2247 48),Z5738,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3147,Z6744,Z3147,Z3147⟩⟩,⟨⟨Z724,Z4082,(R Z7546 u82 82),Z724⟩,⟨(R u96 Z1651 96),Z4924,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2399,(R Z6029 u70 70),Z2399,Z2399⟩,⟨Z3327,Z6883,Z3327,Z3327⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4280,(R (R Z7695 u89 89) u98 98),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1927,Z5271,Z1927,Z1927⟩,⟨Z2749,(R Z6374 u82 82),Z2749,Z2749⟩,⟨Z3524,(R Z7008 u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3771,Z7163,(R u1 Z207 1)⟩,⟨Z1369,Z4503,Z7813,Z1369⟩,⟨(R Z2159 u10 10),Z5536,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6612,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3951,Z7394,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z4702,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2285 112),Z5778,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3192,(R (R Z6796 u82 82) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4142,(R (R (R Z7578 u83 83) u89 89) u98 98),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z4985,Z1723,Z1723⟩,⟨(R u112 Z2437 112),(R Z6070 u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3388,(R Z6924 u70 70),Z3388,Z3388⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4322,(R Z7713 u89 89),(R (R Z1145 u70 70) u85 85)⟩,⟨(R (R Z1972 u70 70) u98 98),Z5363,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨Z2787,(R (R Z6409 u83 83) u98 98),Z2787,Z2787⟩,⟨Z3595,(R Z7034 u70 70),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z272,Z3825,(R (R Z7322 u83 83) u98 98),Z272⟩,⟨(R Z1411 u83 83),Z4550,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2201,Z5638,Z2201,Z2201⟩,⟨Z3075,Z6668,Z3075,Z3075⟩⟩,⟨⟨(R Z591 u10 10),Z4014,(R (R Z7514 u82 82) u89 89),(R Z591 u10 10)⟩,⟨(R u32 Z1580 32),Z4730,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2331 77),Z5859,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3248,(R Z6813 u83 83),Z3248,Z3248⟩⟩,⟨⟨Z941,Z4198,(R (R Z7596 u83 83) u98 98),Z941⟩,⟨Z1825,Z5059,Z1825,Z1825⟩,⟨(R u112 Z2479 112),Z6140,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3437,(R (R Z6958 u70 70) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4367,(R Z7737 u98 98),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u103 Z2019 103),Z5411,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2866,(R Z6444 u83 83),Z2866,Z2866⟩,⟨Z3644,(R Z7089 u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3699,(R Z7122 u89 89),(R u65 Z30 65)⟩,⟨(R u96 Z1242 96),Z4418,(R Z7758 u98 98),(R u96 Z1242 96)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z5454,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u113 Z2936 113),(R Z6538 u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z360,Z3862,(R Z7355 u98 98),Z360⟩,⟨(R u96 Z1456 96),Z4604,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2231,Z5697,Z2231,Z2231⟩,⟨Z3115,(R Z6725 u70 70),Z3115,Z3115⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4054,(R Z7534 u82 82),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u32 Z1636 32),Z4850,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),(R Z5992 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6850,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4258,(R Z7624 u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R Z1870 u98 98),Z5215,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6350 u82 82) u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3498,(R (R Z6992 u70 70) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z186,Z3741,Z7147,Z186⟩,⟨Z1325,Z4467,Z7789,Z1325⟩,⟨Z2115,Z5491,Z2115,Z2115⟩,⟨(R Z2994 u114 114),(R Z6568 u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u74 Z504 74),Z3880,Z7376,(R u74 Z504 74)⟩,⟨(R u32 Z1521 32),Z4674,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),Z5749,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3156 u117 117),(R Z6769 u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z746 u13 13),Z4102,(R Z7550 u82 82),(R Z746 u13 13)⟩,⟨(R u96 Z1655 96),Z4945,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R Z6040 u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,(R (R Z6890 u70 70) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u21 Z1099 21),Z4294,(R Z7699 u89 89),(R u21 Z1099 21)⟩,⟨Z1932,Z5321,Z1932,Z1932⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6380 u82 82),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3557,(R Z7013 u70 70),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3794,(R (R Z7309 u82 82) u89 89),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1375,Z4511,Z7826,Z1375⟩,⟨Z2168,Z5588,Z2168,Z2168⟩,⟨Z3038,Z6624,Z3038,Z3038⟩⟩,⟨⟨Z545,Z3982,(R (R (R Z7491 u82 82) u83 83) u98 98),Z545⟩,⟨(R u96 Z1559 96),Z4710,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,Z5788,Z2295,Z2295⟩,⟨Z3205,(R Z6800 u82 82),Z3205,Z3205⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4162,(R (R Z7583 u83 83) u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1735 u50 50),Z4997,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2464 48),(R Z6092 u70 70),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3394,(R Z6930 u70 70),Z3394,Z3394⟩⟩,⟨⟨(R u21 Z1149 21),Z4334,(R Z7717 u89 89),(R u21 Z1149 21)⟩,⟨(R (R Z1976 u70 70) u98 98),Z5381,(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨(R (R (R Z2813 u39 39) u51 51) u53 53),(R Z6420 u83 83),(R (R (R Z2813 u39 39) u51 51) u53 53),(R (R (R Z2813 u39 39) u51 51) u53 53)⟩,⟨Z3615,Z7059,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z314,Z3830,(R Z7326 u83 83),Z314⟩,⟨(R u32 Z1418 32),Z4562,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2206,Z5652,Z2206,Z2206⟩,⟨Z3081,Z6684,Z3081,Z3081⟩⟩,⟨⟨Z600,Z4023,(R (R Z7518 u82 82) u89 89),Z600⟩,⟨(R u96 Z1600 96),Z4734,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2336 77),Z5867,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3252,(R Z6817 u83 83),Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4210,(R Z7600 u83 83),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1840,Z5091,Z1840,Z1840⟩,⟨(R u112 Z2483 112),Z6164,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3454,(R (R Z6963 u70 70) u83 83),Z3454,Z3454⟩⟩,⟨⟨(R u32 Z1203 32),Z4378,(R Z7741 u98 98),(R u32 Z1203 32)⟩,⟨(R u103 Z2023 103),Z5417,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2872,(R Z6501 u89 89),Z2872,Z2872⟩,⟨Z3651,(R Z7093 u82 82),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3706,(R Z7128 u98 98),(R u1 Z39 1)⟩,⟨Z1250,Z4430,(R Z7762 u98 98),Z1250⟩,⟨(R u112 Z2071 112),Z5466,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,(R Z6542 u98 98),Z2962,Z2962⟩⟩,⟨⟨Z379,Z3868,(R Z7361 u98 98),Z379⟩,⟨Z1466,Z4611,Z1466,Z1466⟩,⟨Z2236,Z5706,Z2236,Z2236⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6734 u82 82),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z671,Z4062,(R Z7538 u82 82),Z671⟩,⟨(R u96 Z1643 96),Z4904,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),Z6002,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3319,Z6858,Z3319,Z3319⟩⟩,⟨⟨(R u21 Z1044 21),Z4266,(R Z7632 u83 83),(R u21 Z1044 21)⟩,⟨(R (R Z1894 u39 39) u53 53),Z5228,(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,⟨Z2674,(R (R Z6359 u82 82) u89 89),Z2674,Z2674⟩,⟨Z3505,(R (R Z6996 u70 70) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3760,Z7154,(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1333 u10 10),Z4476,Z7799,(R Z1333 u10 10)⟩,⟨(R Z2133 u73 73),Z5496,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2999,Z6577,Z2999,Z2999⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3884,Z7381,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1531 32),Z4686,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),Z5770,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3179,Z6773,Z3179,Z3179⟩⟩,⟨⟨(R u77 Z761 77),Z4118,(R Z7555 u82 82),(R u77 Z761 77)⟩,⟨Z1659,Z4957,Z1659,Z1659⟩,⟨(R u112 Z2428 112),(R (R Z6050 u70 70) u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3357,(R Z6896 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u21 Z1103 21),Z4303,(R Z7705 u89 89),(R u21 Z1103 21)⟩,⟨Z1941,Z5347,Z1941,Z1941⟩,⟨Z2775,(R Z6393 u82 82),Z2775,Z2775⟩,⟨Z3563,(R Z7021 u70 70),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z259,Z3816,(R Z7313 u82 82),Z259⟩,⟨Z1380,Z4518,Z7835,Z1380⟩,⟨(R u74 Z2181 74),Z5602,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3049 u115 115),Z6632,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3994,(R (R Z7495 u82 82) u83 83),(R (R Z560 u67 67) u73 73)⟩,⟨Z1572,Z4716,Z1572,Z1572⟩,⟨(R Z2317 u13 13),Z5811,(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3211,(R Z6804 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z895,Z4176,(R (R Z7588 u83 83) u98 98),Z895⟩,⟨(R (R (R Z1788 u3 3) u39 39) u51 51),Z5014,(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z1788 u3 3) u39 39) u51 51)⟩,⟨(R u48 Z2471 48),Z6106,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3422,(R (R Z6950 u70 70) u82 82),Z3422,Z3422⟩⟩,⟨⟨(R u21 Z1161 21),Z4346,(R Z7728 u89 89),(R u21 Z1161 21)⟩,⟨(R u103 Z2009 103),Z5389,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2833 103),(R Z6428 u83 83),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3619,Z7064,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u39 39),Z3847,(R Z7330 u83 83),(R (R Z326 u3 3) u39 39)⟩,⟨(R u32 Z1425 32),Z4570,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2214,Z5657,Z2214,Z2214⟩,⟨Z3088,Z6700,Z3088,Z3088⟩⟩,⟨⟨(R u74 Z607 74),Z4031,(R (R Z7522 u82 82) u98 98),(R u74 Z607 74)⟩,⟨(R u96 Z1604 96),Z4768,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2340 77),Z5871,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3256,(R Z6832 u89 89),Z3256,Z3256⟩⟩,⟨⟨Z992,Z4218,(R Z7604 u83 83),Z992⟩,⟨Z1850,Z5139,Z1850,Z1850⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z6238 u82 82),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3460,(R (R Z6967 u70 70) u83 83),Z3460,Z3460⟩⟩,⟨⟨(R u32 Z1212 32),Z4386,(R Z7745 u98 98),(R u32 Z1212 32)⟩,⟨(R u103 Z2027 103),Z5434,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2879,(R Z6512 u89 89),Z2879,Z2879⟩,⟨Z3658,(R Z7098 u83 83),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3712,(R Z7132 u98 98),Z141⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4442,(R Z7768 u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z5474,Z2083,Z2083⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6550 u98 98),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z400 u70 70),Z3872,Z7365,(R Z400 u70 70)⟩,⟨Z1479,Z4650,Z1479,Z1479⟩,⟨Z2240,Z5716,Z2240,Z2240⟩,⟨Z3137,Z6739,Z3137,Z3137⟩⟩,⟨⟨(R Z697 u10 10),Z4070,(R Z7542 u82 82),(R Z697 u10 10)⟩,⟨(R u96 Z1647 96),Z4912,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),Z6012,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3323,Z6871,Z3323,Z3323⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4274,(R (R Z7691 u89 89) u98 98),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u103 Z1901 103),Z5258,(R u103 Z1901 103),(R u103 Z1901 103)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6368 u82 82),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3517,(R (R Z7000 u70 70) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3764,Z7159,(R u1 Z195 1)⟩,⟨Z1360,Z4490,Z7803,Z1360⟩,⟨Z2138,Z5505,Z2138,Z2138⟩,⟨Z3018,Z6596,Z3018,Z3018⟩⟩,⟨⟨Z519,Z3915,Z7390,Z519⟩,⟨(R u32 Z1535 32),Z4692,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),Z5774,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3184,Z6777,Z3184,Z3184⟩⟩,⟨⟨(R u77 Z765 77),Z4126,(R Z7560 u82 82),(R u77 Z765 77)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4980,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2433 112),(R (R Z6060 u70 70) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3382,(R (R Z6918 u70 70) u82 82),Z3382,Z3382⟩⟩,⟨⟨Z1114,Z4312,(R Z7709 u89 89),Z1114⟩,⟨Z1950,Z5357,Z1950,Z1950⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6400 u82 82),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3578,(R Z7028 u70 70),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z265,Z3821,(R Z7317 u82 82),Z265⟩,⟨(R (R Z1407 u83 83) u89 89),Z4538,Z7852,(R (R Z1407 u83 83) u89 89)⟩,⟨Z2192,Z5616,Z2192,Z2192⟩,⟨Z3054,Z6648,Z3054,Z3054⟩⟩,⟨⟨Z574,Z4006,(R (R Z7499 u82 82) u83 83),Z574⟩,⟨(R u32 Z1576 32),Z4722,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,Z5849,Z2326,Z2326⟩,⟨Z3233,(R Z6809 u83 83),Z3233,Z3233⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4190,(R (R Z7592 u83 83) u98 98),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5055,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2475 112),(R Z6126 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3432,(R (R Z6954 u70 70) u82 82),Z3432,Z3432⟩⟩,⟨⟨Z1167,Z4358,(R Z7733 u98 98),Z1167⟩,⟨(R u103 Z2015 103),Z5403,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2861,(R Z6433 u83 83),Z2861,Z2861⟩,⟨Z3635,(R (R Z7085 u82 82) u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u103 Z336 103),Z3853,(R Z7345 u89 89),(R u103 Z336 103)⟩,⟨(R u32 Z1432 32),Z4579,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2223,Z5666,Z2223,Z2223⟩,⟨Z3099,Z6708,Z3099,Z3099⟩⟩,⟨⟨(R u77 Z648 77),Z4039,(R (R Z7526 u82 82) u98 98),(R u77 Z648 77)⟩,⟨(R u96 Z1608 96),Z4773,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),(R Z5956 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3262,(R Z6838 u89 89),Z3262,Z3262⟩⟩,⟨⟨Z1005,Z4230,(R Z7611 u83 83),Z1005⟩,⟨Z1854,Z5176,Z1854,Z1854⟩,⟨Z2628,Z6269,Z2628,Z2628⟩,⟨Z3465,(R (R (R Z6982 u70 70) u89 89) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u32 Z1219 32),Z4402,(R Z7749 u98 98),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),Z5440,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2890,(R Z6524 u89 89),Z2890,Z2890⟩,⟨Z3665,(R Z7102 u83 83),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R Z7119 u89 89),(R u1 Z14 1)⟩,⟨(R u96 Z1236 96),Z4411,(R Z7754 u98 98),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),Z5447,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),(R Z6535 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z356,Z3859,(R Z7351 u89 89),Z356⟩,⟨(R u96 Z1450 96),Z4594,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2228,Z5679,Z2228,Z2228⟩,⟨Z3105,(R (R Z6721 u70 70) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u77 Z659 77),Z4047,(R Z7531 u82 82),(R u77 Z659 77)⟩,⟨(R u32 Z1632 32),Z4804,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2360 48),(R Z5986 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6844 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1034,Z4250,(R Z7619 u83 83),Z1034⟩,⟨(R Z1867 u98 98),Z5202,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6287,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3493,(R (R Z6987 u70 70) u89 89),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3733,Z7137,(R Z164 u3 3)⟩,⟨Z1312,Z4458,Z7782,Z1312⟩,⟨(R (R Z2109 u9 9) u57 57),Z5480,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2988,(R Z6561 u98 98),Z2988,Z2988⟩⟩,⟨⟨(R u74 Z497 74),Z3877,Z7370,(R u74 Z497 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4666,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2248 48),Z5742,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3152 u117 117),(R Z6765 u82 82),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z741,Z4086,(R Z7547 u82 82),Z741⟩,⟨(R u96 Z1652 96),Z4926,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2401,(R Z6030 u70 70),Z2401,Z2401⟩,⟨Z3328,(R Z6885 u70 70),Z3328,Z3328⟩⟩,⟨⟨Z1095,Z4286,(R (R Z7696 u89 89) u98 98),Z1095⟩,⟨Z1929,Z5309,Z1929,Z1929⟩,⟨Z2750,(R Z6376 u82 82),Z2750,Z2750⟩,⟨Z3525,(R Z7009 u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3773,Z7166,(R u21 (R u1 Z213 1) 21)⟩,⟨Z1371,Z4506,Z7815,Z1371⟩,⟨(R Z2162 u10 10),Z5583,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3031,Z6616,Z3031,Z3031⟩⟩,⟨⟨(R Z537 u3 3),Z3974,Z7395,(R Z537 u3 3)⟩,⟨(R u96 Z1556 96),Z4703,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2286 112),Z5784,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3193,(R Z6797 u82 82),Z3193,Z3193⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4146,(R (R Z7579 u83 83) u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1725,Z4990,Z1725,Z1725⟩,⟨(R u48 Z2456 48),(R Z6072 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3390,(R Z6926 u70 70),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z4326,(R Z7714 u89 89),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R (R Z1973 u70 70) u98 98),Z5375,(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨Z2796,(R (R Z6410 u83 83) u98 98),Z2796,Z2796⟩,⟨Z3596,(R Z7054 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z300,Z3827,(R Z7323 u83 83),Z300⟩,⟨(R (R Z1412 u83 83) u89 89),Z4551,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2203,Z5642,Z2203,Z2203⟩,⟨Z3077,Z6672,Z3077,Z3077⟩⟩,⟨⟨(R u74 Z593 74),Z4015,(R (R Z7515 u82 82) u89 89),(R u74 Z593 74)⟩,⟨(R u32 Z1581 32),Z4731,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2332,Z5862,Z2332,Z2332⟩,⟨Z3249,(R Z6814 u83 83),Z3249,Z3249⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4202,(R Z7597 u83 83),(R (R Z958 u17 17) u51 51)⟩,⟨Z1828,Z5063,Z1828,Z1828⟩,⟨(R u112 Z2480 112),Z6144,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3439,(R (R (R Z6960 u70 70) u83 83) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4368,(R Z7738 u98 98),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u103 Z2020 103),Z5413,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2867,(R Z6448 u83 83),Z2867,Z2867⟩,⟨Z3645,(R Z7090 u82 82),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3701,(R Z7123 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u96 Z1244 96),Z4419,(R Z7759 u98 98),(R u96 Z1244 96)⟩,⟨(R u112 (R u103 Z2065 103) 112),Z5455,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨Z2946,(R Z6539 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z374,Z3863,(R Z7356 u98 98),Z374⟩,⟨(R u96 Z1457 96),Z4606,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2232,Z5701,Z2232,Z2232⟩,⟨Z3121,(R Z6726 u70 70),Z3121,Z3121⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4056,(R Z7535 u82 82),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1637 32),Z4853,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2364 48),Z5996,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6851,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4260,(R Z7625 u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1871,Z5218,Z1871,Z1871⟩,⟨Z2671,(R (R Z6352 u82 82) u83 83),Z2671,Z2671⟩,⟨Z3500,(R (R Z6993 u70 70) u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z187,Z3756,Z7148,Z187⟩,⟨(R Z1328 u10 10),Z4468,Z7792,(R Z1328 u10 10)⟩,⟨Z2121,Z5492,Z2121,Z2121⟩,⟨(R Z2996 u114 114),Z6572,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3881,Z7377,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1522 32),Z4678,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),Z5751,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3157 u117 117),Z6770,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z747 u13 13),Z4106,(R Z7551 u82 82),(R Z747 u13 13)⟩,⟨(R u96 Z1656 96),Z4946,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),(R (R Z6046 u70 70) u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,(R (R Z6891 u70 70) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u21 Z1100 21),Z4298,(R Z7700 u89 89),(R u21 Z1100 21)⟩,⟨Z1934,Z5331,Z1934,Z1934⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6384 u82 82),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3559,(R Z7014 u70 70),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z249,Z3799,(R (R Z7310 u82 82) u98 98),Z249⟩,⟨Z1376,Z4512,Z7828,Z1376⟩,⟨(R u74 Z2169 74),Z5592,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3044,Z6626,Z3044,Z3044⟩⟩,⟨⟨Z548,Z3984,(R (R Z7492 u82 82) u83 83),Z548⟩,⟨(R u96 Z1560 96),Z4711,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2300,Z5800,Z2300,Z2300⟩,⟨Z3207,(R Z6801 u82 82),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4166,(R (R Z7584 u83 83) u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1736 u50 50),Z5001,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2465 48),(R Z6096 u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3395,(R (R (R Z6946 u70 70) u82 82) u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u21 Z1151 21),Z4336,(R Z7718 u89 89),(R u21 Z1151 21)⟩,⟨(R u103 Z2004 103),Z5383,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2821 103),(R Z6422 u83 83),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3616,Z7060,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3831,(R Z7327 u83 83),(R Z321 u3 3)⟩,⟨(R u32 Z1419 32),Z4564,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,Z5653,Z2209,Z2209⟩,⟨Z3082,Z6688,Z3082,Z3082⟩⟩,⟨⟨Z601,Z4026,(R (R Z7519 u82 82) u89 89),Z601⟩,⟨(R u96 Z1601 96),Z4742,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2337 77),Z5868,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3253,(R (R Z6829 u89 89) u98 98),Z3253,Z3253⟩⟩,⟨⟨Z989,Z4212,(R Z7601 u83 83),Z989⟩,⟨Z1841,Z5098,Z1841,Z1841⟩,⟨(R u112 Z2484 112),Z6166,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3455,(R (R Z6964 u70 70) u83 83),Z3455,Z3455⟩⟩,⟨⟨(R u32 Z1206 32),Z4382,(R Z7742 u98 98),(R u32 Z1206 32)⟩,⟨(R u103 Z2024 103),Z5422,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2873,(R Z6502 u89 89),Z2873,Z2873⟩,⟨Z3652,(R Z7094 u82 82),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3707,(R Z7129 u98 98),(R u1 Z41 1)⟩,⟨Z1255,Z4432,(R Z7763 u98 98),Z1255⟩,⟨(R u112 Z2073 112),Z5467,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,(R Z6543 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z386,Z3869,Z7362,Z386⟩,⟨(R u21 Z1471 21),Z4614,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2237,Z5707,Z2237,Z2237⟩,⟨Z3132,(R Z6735 u83 83),Z3132,Z3132⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4064,(R Z7539 u82 82),(R (R Z693 u10 10) u13 13)⟩,⟨(R u96 Z1644 96),Z4906,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),Z6004,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3320,Z6863,Z3320,Z3320⟩⟩,⟨⟨(R u21 Z1045 21),Z4268,(R (R Z7688 u89 89) u98 98),(R u21 Z1045 21)⟩,⟨(R Z1896 u53 53),Z5235,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6360 u82 82) u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3506,(R (R Z6997 u70 70) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3761,Z7156,(R (R Z191 u66 66) u67 67)⟩,⟨(R u74 Z1349 74),Z4478,Z7800,(R u74 Z1349 74)⟩,⟨(R Z2134 u73 73),Z5498,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3005,Z6580,Z3005,Z3005⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3885,Z7384,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1532 32),Z4687,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),Z5771,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3180,Z6774,Z3180,Z3180⟩⟩,⟨⟨(R u77 Z762 77),Z4119,(R Z7557 u82 82),(R u77 Z762 77)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4959,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 (R u103 Z2429 103) 112),(R (R Z6052 u70 70) u83 83),(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨Z3372,(R Z6897 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u21 Z1104 21),Z4306,(R Z7706 u89 89),(R u21 Z1104 21)⟩,⟨Z1942,Z5351,Z1942,Z1942⟩,⟨Z2776,(R Z6395 u82 82),Z2776,Z2776⟩,⟨Z3564,(R Z7022 u70 70),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z261,Z3817,(R Z7314 u82 82),Z261⟩,⟨Z1381,Z4526,Z7838,Z1381⟩,⟨(R Z2183 u98 98),Z5606,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3050 u115 115),Z6636,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3995,(R (R Z7496 u82 82) u83 83),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),Z4718,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2318 u13 13),Z5813,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3222,(R Z6805 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z897,Z4178,(R (R Z7589 u83 83) u98 98),Z897⟩,⟨(R (R Z1789 u3 3) u51 51),Z5015,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2472 112),(R Z6113 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3424,(R (R Z6951 u70 70) u82 82),Z3424,Z3424⟩⟩,⟨⟨(R u21 Z1162 21),Z4350,(R Z7730 u89 89),(R u21 Z1162 21)⟩,⟨(R u103 Z2010 103),Z5397,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6429 u83 83),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3620,Z7066,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z328,Z3848,(R Z7331 u83 83),Z328⟩,⟨(R u32 Z1426 32),Z4574,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2217,Z5658,Z2217,Z2217⟩,⟨Z3092,Z6701,Z3092,Z3092⟩⟩,⟨⟨Z616,Z4034,(R (R Z7523 u82 82) u98 98),Z616⟩,⟨(R u96 Z1605 96),Z4769,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u77 Z2341 77),Z5872,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3258,(R Z6833 u89 89),Z3258,Z3258⟩⟩,⟨⟨Z993,Z4220,(R Z7605 u83 83),Z993⟩,⟨Z1851,Z5146,Z1851,Z1851⟩,⟨(R u113 Z2518 113),(R Z6244 u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,(R (R Z6968 u70 70) u83 83),Z3462,Z3462⟩⟩,⟨⟨(R u32 Z1215 32),Z4394,(R Z7746 u98 98),(R u32 Z1215 32)⟩,⟨(R u103 Z2028 103),Z5436,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2882,(R Z6514 u89 89),Z2882,Z2882⟩,⟨Z3660,(R Z7099 u83 83),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3715,(R Z7133 u98 98),Z158⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4444,Z7774,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2084,Z5475,Z2084,Z2084⟩,⟨Z2973,(R Z6552 u98 98),Z2973,Z2973⟩⟩,⟨⟨(R Z401 u70 70),Z3873,Z7366,(R Z401 u70 70)⟩,⟨(R u21 Z1484 21),Z4654,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2241,Z5719,Z2241,Z2241⟩,⟨Z3138,Z6740,Z3138,Z3138⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z4074,(R Z7543 u82 82),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u96 Z1648 96),Z4921,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),Z6020,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3324,Z6872,Z3324,Z3324⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4275,(R (R Z7692 u89 89) u98 98),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1922 u117 117),Z5259,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2679 u115 115),(R Z6370 u82 82),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3519,(R Z7001 u70 70),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3765,Z7160,(R u21 (R u1 Z200 1) 21)⟩,⟨Z1362,Z4494,Z7806,Z1362⟩,⟨Z2141,Z5506,Z2141,Z2141⟩,⟨(R (R Z3020 u51 51) u57 57),Z6600,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z522,Z3919,Z7391,Z522⟩,⟨(R u96 Z1546 96),Z4695,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),Z5775,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3189,Z6778,Z3189,Z3189⟩⟩,⟨⟨Z775,Z4130,(R Z7562 u82 82),Z775⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4981,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2434 112),(R (R Z6061 u70 70) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3384,(R (R Z6919 u70 70) u83 83),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4314,(R Z7710 u89 89),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z1953,Z5359,Z1953,Z1953⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6405 u83 83) u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3589,(R Z7029 u70 70),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z266,Z3822,(R Z7318 u82 82),Z266⟩,⟨(R (R Z1408 u83 83) u89 89),Z4542,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2197,Z5619,Z2197,Z2197⟩,⟨Z3060,Z6652,Z3060,Z3060⟩⟩,⟨⟨(R Z587 u10 10),Z4010,(R (R Z7500 u82 82) u83 83),(R Z587 u10 10)⟩,⟨(R u32 Z1577 32),Z4723,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,Z5852,Z2327,Z2327⟩,⟨Z3234,(R Z6810 u83 83),Z3234,Z3234⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4194,(R (R Z7593 u83 83) u98 98),(R (R Z906 u17 17) u50 50)⟩,⟨Z1818,Z5056,Z1818,Z1818⟩,⟨(R u112 Z2476 112),(R Z6130 u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3433,(R (R Z6955 u70 70) u82 82),Z3433,Z3433⟩⟩,⟨⟨Z1184,Z4362,(R Z7734 u98 98),Z1184⟩,⟨(R u103 Z2016 103),Z5404,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2862,(R Z6435 u83 83),Z2862,Z2862⟩,⟨Z3639,(R Z7086 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u103 Z346 103),Z3854,(R Z7346 u89 89),(R u103 Z346 103)⟩,⟨(R u96 Z1440 96),Z4582,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2224,Z5667,Z2224,Z2224⟩,⟨Z3100,Z6712,Z3100,Z3100⟩⟩,⟨⟨(R u77 Z652 77),Z4042,(R (R Z7527 u82 82) u98 98),(R u77 Z652 77)⟩,⟨Z1624,Z4775,Z1624,Z1624⟩,⟨(R u48 Z2350 48),Z5958,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,(R Z6840 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z1008,Z4234,(R Z7613 u83 83),Z1008⟩,⟨Z1863,Z5189,Z1863,Z1863⟩,⟨Z2645,Z6272,Z2645,Z2645⟩,⟨Z3467,(R (R Z6983 u70 70) u89 89),Z3467,Z3467⟩⟩,⟨⟨(R u32 Z1221 32),Z4403,(R Z7750 u98 98),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),Z5441,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2891,(R Z6525 u89 89),Z2891,Z2891⟩,⟨Z3668,(R Z7103 u83 83),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3677,(R Z7120 u89 89),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1238 96),Z4414,(R Z7755 u98 98),(R u96 Z1238 96)⟩,⟨(R u112 (R u103 Z2058 103) 112),Z5449,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u113 Z2930 113),(R Z6536 u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z357,Z3860,(R Z7353 u98 98),Z357⟩,⟨(R u96 Z1451 96),Z4598,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2229,Z5692,Z2229,Z2229⟩,⟨Z3108,(R Z6723 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R u77 Z660 77),Z4050,(R Z7532 u82 82),(R u77 Z660 77)⟩,⟨(R u32 Z1633 32),Z4817,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2361 48),(R Z5987 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6846 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1035,Z4251,(R Z7621 u83 83),Z1035⟩,⟨(R Z1868 u98 98),Z5212,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6288,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3495,(R (R Z6990 u70 70) u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z184,Z3735,Z7143,Z184⟩,⟨Z1316,Z4462,Z7783,Z1316⟩,⟨Z2110,Z5488,Z2110,Z2110⟩,⟨Z2991,(R Z6564 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R u74 Z498 74),Z3878,Z7372,(R u74 Z498 74)⟩,⟨Z1519,Z4670,Z1519,Z1519⟩,⟨(R u48 Z2249 48),Z5746,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3153 u117 117),(R Z6766 u83 83),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z742,Z4094,(R Z7548 u82 82),Z742⟩,⟨(R u96 Z1653 96),Z4927,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),(R Z6038 u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R (R Z6887 u70 70) u82 82),Z3331,Z3331⟩⟩,⟨⟨(R u21 Z1096 21),Z4288,(R Z7697 u89 89),(R u21 Z1096 21)⟩,⟨Z1930,Z5312,Z1930,Z1930⟩,⟨Z2754,(R Z6377 u82 82),Z2754,Z2754⟩,⟨Z3553,(R Z7010 u70 70),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3774,Z7168,(R u77 (R u65 Z231 65) 77)⟩,⟨Z1373,Z4507,Z7816,Z1373⟩,⟨Z2165,Z5586,Z2165,Z2165⟩,⟨Z3032,Z6620,Z3032,Z3032⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3975,Z7397,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z4706,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),Z5785,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3201,(R Z6798 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4150,(R (R Z7581 u83 83) u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1727,Z4995,Z1727,Z1727⟩,⟨(R u48 Z2457 48),(R Z6083 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3392,(R Z6927 u70 70),Z3392,Z3392⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z4330,(R Z7715 u89 89),(R (R Z1147 u70 70) u82 82)⟩,⟨(R Z1974 u70 70),Z5376,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R (R (R Z2808 u39 39) u51 51) u53 53),(R (R Z6412 u83 83) u98 98),(R (R (R Z2808 u39 39) u51 51) u53 53),(R (R (R Z2808 u39 39) u51 51) u53 53)⟩,⟨Z3613,(R Z7055 u83 83),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z302,Z3828,(R Z7324 u83 83),Z302⟩,⟨Z1413,Z4554,Z1413,Z1413⟩,⟨Z2204,Z5646,Z2204,Z2204⟩,⟨Z3078,Z6676,Z3078,Z3078⟩⟩,⟨⟨(R u74 Z594 74),Z4016,(R (R Z7516 u82 82) u89 89),(R u74 Z594 74)⟩,⟨(R u32 Z1582 32),Z4732,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2333,Z5864,Z2333,Z2333⟩,⟨Z3250,(R Z6815 u83 83),Z3250,Z3250⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4204,(R Z7598 u83 83),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z5064,Z1834,Z1834⟩,⟨(R u112 Z2481 112),Z6152,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3451,(R (R (R Z6961 u70 70) u83 83) u98 98),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4370,(R Z7739 u98 98),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u103 Z2021 103),Z5414,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2869,(R (R Z6494 u89 89) u98 98),Z2869,Z2869⟩,⟨Z3647,(R Z7091 u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3703,(R Z7124 u89 89),(R u1 Z36 1)⟩,⟨(R u96 Z1245 96),Z4422,(R Z7760 u98 98),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),Z5463,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,(R Z6540 u98 98),Z2958,Z2958⟩⟩,⟨⟨Z377,Z3864,(R Z7358 u98 98),Z377⟩,⟨(R u96 Z1458 96),Z4607,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2234,Z5702,Z2234,Z2234⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6729 u70 70),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4058,(R Z7536 u82 82),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1639 32),Z4900,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2375 112),Z5998,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3317,Z6856,Z3317,Z3317⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4262,(R Z7627 u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1880,Z5225,Z1880,Z1880⟩,⟨Z2672,(R (R Z6357 u82 82) u89 89),Z2672,Z2672⟩,⟨Z3501,(R (R Z6994 u70 70) u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3758,Z7149,(R (R Z188 u66 66) u67 67)⟩,⟨Z1329,Z4470,Z7797,Z1329⟩,⟨Z2130,Z5493,Z2130,Z2130⟩,⟨(R Z2997 u114 114),Z6574,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3882,Z7378,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1523 32),Z4680,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),Z5757,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3158,Z6771,Z3158,Z3158⟩⟩,⟨⟨(R Z748 u13 13),Z4110,(R Z7552 u82 82),(R Z748 u13 13)⟩,⟨(R u96 Z1657 96),Z4951,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),(R (R Z6048 u70 70) u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,(R Z6893 u70 70),Z3339,Z3339⟩⟩,⟨⟨(R u21 Z1101 21),Z4299,(R Z7701 u89 89),(R u21 Z1101 21)⟩,⟨Z1936,Z5342,Z1936,Z1936⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6388 u82 82),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3560,(R Z7015 u70 70),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z251,Z3810,(R Z7311 u82 82),Z251⟩,⟨Z1377,Z4514,Z7832,Z1377⟩,⟨(R u74 Z2172 74),Z5597,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3046 u115 115),Z6628,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z557,Z3986,(R (R Z7493 u82 82) u83 83),Z557⟩,⟨(R u96 Z1561 96),Z4714,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2306,Z5803,Z2306,Z2306⟩,⟨Z3208,(R Z6802 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4170,(R (R Z7585 u83 83) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1737 u50 50),Z5006,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2467 48),(R Z6098 u70 70),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3397,(R (R (R Z6948 u70 70) u82 82) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u21 Z1159 21),Z4342,(R Z7721 u89 89),(R u21 Z1159 21)⟩,⟨(R u103 Z2006 103),Z5384,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2822,(R Z6425 u83 83),Z2822,Z2822⟩,⟨Z3617,Z7061,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u39 39),Z3832,(R Z7328 u83 83),(R (R Z322 u3 3) u39 39)⟩,⟨(R u32 Z1420 32),Z4566,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2211,Z5654,Z2211,Z2211⟩,⟨Z3086,Z6692,Z3086,Z3086⟩⟩,⟨⟨(R u74 Z605 74),Z4028,(R (R Z7520 u82 82) u89 89),(R u74 Z605 74)⟩,⟨(R u96 Z1602 96),Z4751,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2338,Z5869,Z2338,Z2338⟩,⟨Z3254,(R Z6830 u89 89),Z3254,Z3254⟩⟩,⟨⟨Z990,Z4214,(R Z7602 u83 83),Z990⟩,⟨Z1843,Z5100,Z1843,Z1843⟩,⟨(R u112 Z2485 112),Z6168,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3456,(R (R Z6965 u70 70) u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u32 Z1209 32),Z4383,(R Z7743 u98 98),(R u32 Z1209 32)⟩,⟨(R u103 Z2025 103),Z5432,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2876,(R Z6503 u89 89),Z2876,Z2876⟩,⟨Z3654,(R (R Z7096 u83 83) u89 89),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3708,(R Z7130 u98 98),(R u1 Z42 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4434,(R Z7764 u98 98),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2074 112),Z5468,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6544 u98 98),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z389,Z3870,Z7363,Z389⟩,⟨(R u21 Z1475 21),Z4618,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2238,Z5711,Z2238,Z2238⟩,⟨Z3134,(R Z6737 u89 89),Z3134,Z3134⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4066,(R Z7540 u82 82),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1645 96),Z4907,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),Z6005,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3321,Z6869,Z3321,Z3321⟩⟩,⟨⟨(R u21 Z1050 21),Z4270,(R (R Z7689 u89 89) u98 98),(R u21 Z1050 21)⟩,⟨(R (R Z1897 u39 39) u53 53),Z5241,(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6361 u82 82) u98 98),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3510,(R (R Z6998 u70 70) u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3762,Z7157,(R Z192 u67 67)⟩,⟨(R u74 Z1352 74),Z4486,Z7801,(R u74 Z1352 74)⟩,⟨(R Z2135 u73 73),Z5502,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3006,Z6584,Z3006,Z3006⟩⟩,⟨⟨Z512,Z3886,Z7386,Z512⟩,⟨(R u32 Z1533 32),Z4690,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),Z5772,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,Z6775,Z3181,Z3181⟩⟩,⟨⟨(R u77 Z763 77),Z4122,(R Z7558 u82 82),(R u77 Z763 77)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4960,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2430 112),(R (R Z6058 u70 70) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3375,(R Z6898 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u21 Z1105 21),Z4310,(R Z7707 u89 89),(R u21 Z1105 21)⟩,⟨Z1943,Z5352,Z1943,Z1943⟩,⟨Z2780,(R Z6396 u82 82),Z2780,Z2780⟩,⟨Z3566,(R Z7025 u70 70),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z262,Z3818,(R Z7315 u82 82),Z262⟩,⟨Z1383,Z4530,Z7839,Z1383⟩,⟨Z2189,Z5607,Z2189,Z2189⟩,⟨(R Z3051 u115 115),Z6640,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3998,(R (R Z7497 u82 82) u83 83),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),Z4719,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2319 u13 13),Z5814,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3223,(R (R Z6807 u83 83) u89 89),Z3223,Z3223⟩⟩,⟨⟨Z900,Z4182,(R (R Z7590 u83 83) u98 98),Z900⟩,⟨(R (R (R Z1791 u3 3) u39 39) u51 51),Z5016,(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R (R Z1791 u3 3) u39 39) u51 51)⟩,⟨(R u112 Z2473 112),(R Z6114 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3427,(R (R Z6952 u70 70) u82 82),Z3427,Z3427⟩⟩,⟨⟨(R u21 Z1163 21),Z4351,(R Z7731 u89 89),(R u21 Z1163 21)⟩,⟨(R u103 Z2013 103),Z5398,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2840,(R Z6431 u83 83),Z2840,Z2840⟩,⟨Z3632,(R (R Z7082 u82 82) u83 83),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z334,Z3850,(R (R Z7343 u89 89) u98 98),Z334⟩,⟨(R u32 Z1430 32),Z4575,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2218,Z5662,Z2218,Z2218⟩,⟨Z3093,Z6703,Z3093,Z3093⟩⟩,⟨⟨(R u77 Z646 77),Z4035,(R (R Z7524 u82 82) u98 98),(R u77 Z646 77)⟩,⟨(R u96 Z1606 96),Z4770,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2342,Z5930,Z2342,Z2342⟩,⟨Z3260,(R Z6834 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z999,Z4226,(R Z7607 u83 83),Z999⟩,⟨Z1852,Z5158,Z1852,Z1852⟩,⟨(R u113 Z2519 113),(R Z6252 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,(R (R Z6969 u70 70) u83 83),Z3463,Z3463⟩⟩,⟨⟨(R u32 Z1216 32),Z4398,(R Z7747 u98 98),(R u32 Z1216 32)⟩,⟨(R u103 Z2029 103),Z5437,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2885,(R Z6516 u89 89),Z2885,Z2885⟩,⟨Z3661,(R Z7100 u83 83),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3716,(R Z7134 u98 98),Z159⟩,⟨Z1307,Z4446,Z7776,Z1307⟩,⟨(R Z2105 u9 9),Z5476,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2982,(R Z6556 u98 98),Z2982,Z2982⟩⟩,⟨⟨(R Z403 u70 70),Z3874,Z7367,(R Z403 u70 70)⟩,⟨(R Z1489 u13 13),Z4658,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2242,Z5724,Z2242,Z2242⟩,⟨Z3141,Z6742,Z3141,Z3141⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z4078,(R Z7544 u82 82),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u96 Z1649 96),Z4922,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),Z6024,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3325,Z6873,Z3325,Z3325⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4276,(R (R Z7693 u89 89) u98 98),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1924,Z5261,Z1924,Z1924⟩,⟨Z2734,(R Z6372 u82 82),Z2734,Z2734⟩,⟨Z3521,(R Z7004 u70 70),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3767,Z7161,(R u1 Z201 1)⟩,⟨Z1364,Z4498,Z7809,Z1364⟩,⟨Z2144,Z5508,Z2144,Z2144⟩,⟨(R (R Z3021 u51 51) u57 57),Z6604,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z531,Z3923,Z7392,Z531⟩,⟨(R u96 Z1547 96),Z4698,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),Z5776,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3190,(R (R Z6793 u82 82) u83 83),Z3190,Z3190⟩⟩,⟨⟨Z777,Z4134,(R Z7564 u82 82),Z777⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4982,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 (R u103 Z2435 103) 112),(R (R Z6062 u70 70) u98 98),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3385,(R (R Z6922 u70 70) u98 98),Z3385,Z3385⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4315,(R Z7711 u89 89),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1958,Z5360,Z1958,Z1958⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6407 u83 83) u89 89),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3591,(R Z7030 u70 70),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z267,Z3823,(R Z7319 u82 82),Z267⟩,⟨(R Z1409 u89 89),Z4546,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2199,Z5624,Z2199,Z2199⟩,⟨Z3061,Z6656,Z3061,Z3061⟩⟩,⟨⟨(R Z588 u10 10),Z4011,(R (R (R Z7512 u82 82) u89 89) u98 98),(R Z588 u10 10)⟩,⟨(R u32 Z1578 32),Z4726,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u77 Z2328 77),Z5857,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3235,(R Z6811 u83 83),Z3235,Z3235⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4195,(R (R Z7594 u83 83) u98 98),(R (R Z907 u17 17) u50 50)⟩,⟨Z1821,Z5057,Z1821,Z1821⟩,⟨(R u112 Z2477 112),Z6136,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3434,(R (R Z6956 u70 70) u82 82),Z3434,Z3434⟩⟩,⟨⟨Z1194,Z4363,(R Z7735 u98 98),Z1194⟩,⟨(R u103 Z2017 103),Z5405,(R u103 Z2017 103),(R u103 Z2017 103)⟩,⟨Z2864,(R Z6440 u83 83),Z2864,Z2864⟩,⟨Z3641,(R Z7087 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3855,(R Z7348 u89 89),(R Z347 u67 67)⟩,⟨(R u96 Z1444 96),Z4586,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2225,Z5668,Z2225,Z2225⟩,⟨Z3101,(R (R Z6717 u70 70) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u77 Z653 77),Z4043,(R (R Z7528 u82 82) u98 98),(R u77 Z653 77)⟩,⟨(R u32 Z1627 32),Z4777,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2351 48),(R Z5974 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6841 u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1011,Z4238,(R Z7614 u83 83),Z1011⟩,⟨Z1864,Z5192,Z1864,Z1864⟩,⟨Z2646,Z6276,Z2646,Z2646⟩,⟨Z3488,(R (R Z6984 u70 70) u89 89),Z3488,Z3488⟩⟩,⟨⟨(R u96 Z1229 96),Z4406,(R Z7751 u98 98),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),Z5442,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2892,(R Z6528 u89 89),Z2892,Z2892⟩,⟨Z3670,(R Z7104 u83 83),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39635 ok39635)
