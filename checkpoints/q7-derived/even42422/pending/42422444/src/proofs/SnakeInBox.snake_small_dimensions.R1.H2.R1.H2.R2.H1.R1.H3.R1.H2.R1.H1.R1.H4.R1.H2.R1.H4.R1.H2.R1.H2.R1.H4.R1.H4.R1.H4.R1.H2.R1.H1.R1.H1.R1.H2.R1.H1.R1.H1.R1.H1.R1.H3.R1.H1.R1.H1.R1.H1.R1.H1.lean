import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s40935 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 11879702697) (lf 9297843639466133225488) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 1062924286098178056) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955257345633878072) (lf 15972810790) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 113261375897743) (lf 1116976278525206552) (lf 113261375897743) (lf 113261375897743)) (node (lf 16711622809) (lf 1080949679992668188) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 882782497342275596) (lf 1777753) (lf 1777753)) (node (lf 1153061709118619886) (lf 135256305746036) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 32437673631771) (lf 100067101294636) (lf 32437673631771) (lf 32437673631771)) (node (lf 516157) (lf 8043735291414593568844) (lf 516157) (lf 516157)) (node (lf 8523604047) (lf 8781532962685419290638) (lf 8523604047) (lf 8523604047)) (lf 3408159)) (node (node (lf 1315079681447600132) (lf 13825065032) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 14631420108) (lf 17248698450) (lf 14631420108) (lf 14631420108)) (node (lf 140203907735727) (lf 1125984577425539098) (lf 140203907735727) (lf 140203907735727)) (lf 3440973))) (node (node (node (lf 9740205143287027277828) (lf 3539325) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 33538661834789) (lf 7822203192758487072784) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995625029) (lf 115457848393736) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827377979451) (lf 1044943972181000230) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 114910844559501) (lf 119857237147676) (lf 114910844559501) (lf 114910844559501)) (node (lf 1126004373065261210) (lf 783713201413275678) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711884953) (lf 8707745985290935238668) (lf 16711884953) (lf 16711884953)) (node (lf 3227907) (lf 8560181070686570725444) (lf 3227907) (lf 3227907))) (node (node (lf 119857371906203) (lf 837765192699297838) (lf 119857371906203) (lf 119857371906203)) (node (lf 1548465) (lf 9127862280) (lf 1548465) (lf 1548465)) (node (lf 1712289) (lf 693636809342795798) (lf 1712289) (lf 1712289)) (lf 3408169)) (node (node (lf 57728185999397) (lf 119860458373196) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832738501) (lf 16778272890) (lf 14832738501) (lf 14832738501)) (node (lf 132507192107217) (lf 1107970178647736346) (lf 132507192107217) (lf 132507192107217)) (lf 3391829))) (node (node (node (lf 24740957888517) (lf 92368640737296) (lf 24740957888517) (lf 24740957888517)) (node (lf 30239992635415) (lf 7895963151853741735960) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368581) (lf 8560181037701221892104) (lf 14564368581) (lf 14564368581)) (node (lf 139654890217658) (lf 15972810802) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 30238650343447) (lf 112160789856286) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 1080956277062434856) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 7305586271203111387150) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178765) (lf 9224480030123436720196) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939724) (lf 113261777895476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953832472922519257092) (lf 1107974028549603342) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449976939) (lf 1107967979624382486) (lf 7449976939) (lf 7449976939)) (lf 3391797)) (node (node (lf 11068532865974057410572) (lf 117661971955796) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 12322920488879407095878) (lf 8559919828922833928200) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 68727329169461) (lf 130849265991716) (lf 68727329169461) (lf 68727329169461)) (lf 3490145))) (node (node (node (lf 43432789811215) (lf 85772107743256) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639543) (lf 9298239960631389061144) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215052822) (lf 8707502790911056789516) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445872513900345131228) (lf 135253218738246) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117659959279767) (lf 95668786282536) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228309023) (lf 954858784151896110) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 1098956382188912654) (lf 16980353243) (lf 16980353243)) (lf 3375385)) (node (node (lf 855771900802154638) (lf 136351656640566) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1753287) (lf 1318950) (lf 1753287) (lf 1753287)) (node (lf 138554573168812) (lf 1107967979624480790) (lf 138554573168812) (lf 138554573168812)) (lf 3178821)) (node (node (lf 104465417232526) (lf 138553095848026) (lf 104465417232526) (lf 104465417232526)) (node (lf 1071971074416623758) (lf 7305586267904576503816) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69826975031351) (lf 1071964470836232228) (lf 69826975031351) (lf 69826975031351)) (lf 3408241)))) (node (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 11879686289) (lf 6198817656675055681552) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 74770146443272) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775456473) (lf 107756703334438) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 82209907356971112272592904) (lf 86871887822876) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 67624059232307) (lf 9298077833243826683932) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401625) (lf 9395650572) (lf 5973401625) (lf 5973401625)) (node (lf 1056895) (lf 1062957271447273522) (lf 1056895) (lf 1056895))) (node (node (lf 50029859659787) (lf 112161729380396) (lf 50029859659787) (lf 50029859659787)) (node (lf 499745) (lf 9372081009808703979598) (lf 499745) (lf 499745)) (node (lf 778329) (lf 8781541969884674048014) (lf 778329) (lf 778329)) (lf 3522847)) (node (node (lf 161631833489447) (lf 14362001480) (lf 161631833489447) (lf 161631833489447)) (node (lf 1679437) (lf 17248911468) (lf 1679437) (lf 1679437)) (node (lf 139654084812974) (lf 10335174682) (lf 139654084812974) (lf 139654084812974)) (lf 3359055))) (node (node (node (lf 11275468937) (lf 3441023) (lf 11275468937) (lf 11275468937)) (node (lf 11363716799950966136868) (lf 1080943082922901520) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12544308438262711230546) (lf 134149546344456) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69827243499579) (lf 1126015363751493670) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7674638256168252850316) (lf 1116978477548462108) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548349) (lf 819741998432305182) (lf 1548349) (lf 1548349)) (node (lf 67626341195859) (lf 8707754992490189996044) (lf 67626341195859) (lf 67626341195859)) (node (lf 3318163) (lf 9076689904751377694788) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 116559910174766) (lf 1286173) (lf 1286173)) (node (lf 1515681) (lf 675616918576742412) (lf 1515681) (lf 1515681)) (node (lf 66528037642313) (lf 82466727821334) (lf 66528037642313) (lf 66528037642313)) (lf 3522857)) (node (node (lf 89464347826477860678565896) (lf 139651667968076) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14832738445) (lf 891820487016497220) (lf 14832738445) (lf 14832738445)) (node (lf 132507191877809) (lf 9002893898167406329882) (lf 132507191877809) (lf 132507191877809)) (lf 3359063))) (node (node (node (lf 95118293082253) (lf 100065222246416) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633159703) (lf 7896026202248525037592) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416773) (lf 8781596009781667708936) (lf 16443416773) (lf 16443416773)) (node (lf 68727732084845) (lf 108864805060676) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1252030385236410391) (lf 954849988058832926) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685058205) (lf 8855364989270316662824) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 78067876003854) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 8707908146763358076998) (lf 3244303) (lf 3244303))) (node (node (lf 86440483642843358226989070) (lf 131953475846196) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 14228750533) (lf 1107967980363235350) (lf 14228750533) (lf 14228750533)) (node (lf 68726792478797) (lf 115458787917846) (lf 68726792478797) (lf 68726792478797)) (lf 3391803)) (node (node (lf 129754989985965) (lf 136353669906516) (lf 129754989985965) (lf 129754989985965)) (node (lf 100949364644900102929432590) (lf 639585916427550728) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028053) (lf 14093533220) (lf 139104933028053) (lf 139104933028053)) (lf 3195235))) (node (node (node (lf 43433863536651) (lf 95667712540696) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825541145) (lf 7526983236581629083676) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 8707538819708075819020) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872510601273245884) (lf 135254024044626) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 84628054252200188107210760) (lf 11274879016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 7896026217641687826484) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 115458251046926) (lf 14832803997) (lf 14832803997)) (lf 3490073)) (node (node (lf 270361) (lf 12482838586) (lf 270361) (lf 270361)) (node (lf 57729259987013) (lf 130852689133606) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 9076680872263355498518) (lf 1957999) (lf 1957999)) (lf 3342661)) (node (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (node (lf 7583965263) (lf 9002686722688942260232) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672215) (lf 1071972167417741348) (lf 140204444672215) (lf 140204444672215)) (lf 3506545)))) (node (node (node (node (lf 4630618117) (lf 3244411) (lf 4630618117) (lf 4630618117)) (node (lf 16174686353) (lf 7526983229984559317008) (lf 16174686353) (lf 16174686353)) (node (lf 1522266157846519874) (lf 1044909887320277000) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641238713) (lf 134148203626534) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 79724190736521) (lf 98966515908636) (lf 79724190736521) (lf 79724190736521)) (node (lf 11584834534455804051482) (lf 9298113862040845713436) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8120901705) (lf 129751768203276) (lf 8120901705) (lf 8120901705)) (node (lf 2105599) (lf 1071965570347876402) (lf 2105599) (lf 2105599))) (node (node (lf 10404368998033204142090) (lf 119858310889516) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1056817) (lf 9298239996915272777818) (lf 1056817) (lf 1056817)) (node (lf 761889) (lf 8781695092272004923406) (lf 761889) (lf 761889)) (lf 3309861)) (node (node (lf 22542605918217) (lf 16643981384) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 16375513121) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 127553684439066) (lf 62129856946281) (lf 62129856946281)) (lf 3490127))) (node (node (node (lf 1812045835) (lf 10603749406) (lf 1812045835) (lf 1812045835)) (node (lf 1499191) (lf 6198817661073102192664) (lf 1499191) (lf 1499191)) (node (lf 14564368595) (lf 891787497708077064) (lf 14564368595) (lf 14564368595)) (node (lf 13946306041455445753914) (lf 1099009158747635750) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 14295474329) (lf 94568603549726) (lf 14295474329) (lf 14295474329)) (node (lf 8389107771) (lf 963857187447832606) (lf 8389107771) (lf 8389107771)) (node (lf 12765696389844770185242) (lf 8781713105571002810380) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3482023) (lf 9224317900536851087428) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020239958042) (lf 136351119769646) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9445588753034933305504) (lf 76974471397388) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361844068098088) (lf 1098960780235407382) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3522861)) (node (node (lf 127555698294953) (lf 119860592590926) (lf 127555698294953) (lf 127555698294953)) (node (lf 130306960629957) (lf 1107994367903711265) (lf 130306960629957) (lf 130306960629957)) (node (lf 9445818464107210014928) (lf 8707809043382299934746) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3391835))) (node (node (node (lf 94568470151309) (lf 113259361976336) (lf 94568470151309) (lf 94568470151309)) (node (lf 104465954168982) (lf 1080947480969412632) (lf 104465954168982) (lf 104465954168982)) (node (lf 65426781003847) (lf 9003056017858387312648) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672121417788) (lf 134153572876356) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1252047979033116695) (lf 1080950779504255006) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091037) (lf 8855401018067335692328) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 1098956382188896270) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 8781713137456840015942) (lf 3457297) (lf 3457297))) (node (node (lf 87421577519247) (lf 102266795671606) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630279) (lf 17248239642) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 134150485868566) (lf 68727060930605) (lf 68727060930605)) (lf 3350935)) (node (node (lf 1433647) (lf 1144030862041055299) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 8559928836122088685576) (lf 14027448463) (lf 14027448463)) (node (lf 138555110105300) (lf 16375513124) (lf 138555110105300) (lf 138555110105300)) (lf 3342691))) (node (node (node (lf 9961593105864873598986) (lf 10201137176) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639145) (lf 7895963154052764991516) (lf 12416639145) (lf 12416639145)) (node (lf 118211661586583) (lf 7231817308207136849932) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138711704186634747966) (lf 134155988795496) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14563877015) (lf 117659019165736) (lf 14563877015) (lf 14563877015)) (node (lf 17114325179) (lf 1135019264605519944) (lf 17114325179) (lf 17114325179)) (node (lf 9298154428528259072156) (lf 134149948997646) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3293467)) (node (node (lf 1319065) (lf 117660227125306) (lf 1319065) (lf 1319065)) (node (lf 57729259986953) (lf 2105394) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856700463) (lf 9076689879462610255894) (lf 62129856700463) (lf 62129856700463)) (lf 3260743)) (node (node (lf 7583703087) (lf 139654889193596) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 8559982879317617229832) (lf 5436448785) (lf 5436448785)) (node (lf 139654621749462) (lf 1099009158747635748) (lf 139654621749462) (lf 139654621749462)) (lf 3309941)))) (node (node (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (node (lf 168229171789875) (lf 7600815242275805528080) (lf 168229171789875) (lf 168229171789875)) (node (lf 14631469267) (lf 1107960283042988040) (lf 14631469267) (lf 14631469267)) (node (lf 9445854497302006923448) (lf 1044942872669356070) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 114908697059465) (lf 112160655638556) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001394393243) (lf 6715371534432717832222) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 137448349712396) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 1108013059601662002) (lf 3162371) (lf 3162371))) (node (node (lf 120407194837147) (lf 139649520484396) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564849) (lf 74769341095944) (lf 1564849) (lf 1564849)) (node (lf 1810641) (lf 9076870019049658892302) (lf 1810641) (lf 1810641)) (lf 3227943)) (node (node (lf 31338833174537) (lf 139646433034307) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114897932) (lf 16510099574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279995991998988336) (lf 135250265948186) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3227987))) (node (node (node (lf 42334217674763) (lf 14362001475) (lf 42334217674763) (lf 42334217674763)) (node (lf 65424767508519) (lf 6420223625954293252120) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 1098953083654127624) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204713140411) (lf 13288128562) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14228357272) (lf 102265185058846) (lf 14228357272) (lf 14228357272)) (node (lf 4094009373) (lf 7822203205952626606120) (lf 4094009373) (lf 4094009373)) (node (lf 16846135515) (lf 9076897039547911536652) (lf 16846135515) (lf 16846135515)) (node (lf 3211529) (lf 8781713136357328388164) (lf 3211529) (lf 3211529))) (node (node (lf 12684861595) (lf 100067638165556) (lf 12684861595) (lf 12684861595)) (node (lf 1613893) (lf 17248141326) (lf 1613893) (lf 1613893)) (node (lf 16644964585) (lf 891795194289373206) (lf 16644964585) (lf 16644964585)) (lf 3227955)) (node (node (lf 26941055082509) (lf 1117005965339246659) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 630578717038575624) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 3355754532) (lf 2007157) (lf 2007157)) (lf 3375457))) (node (node (node (lf 918828892453732493) (lf 131951059927056) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1515577) (lf 7896161310237346398232) (lf 1515577) (lf 1515577)) (node (lf 52232641372183) (lf 9003083039456151584776) (lf 52232641372183) (lf 52232641372183)) (node (lf 139105067245757) (lf 127556637229126) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 118209782210711) (lf 1134993975838007326) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341807) (lf 6862999537914772619308) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 891790796242862094) (lf 6241755165) (lf 6241755165)) (node (lf 3227927) (lf 9003074085033454960744) (lf 3227927) (lf 3227927))) (node (node (lf 7010483411371519295630) (lf 116560447045686) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1468220762355195970) (lf 1056804) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 139104396091565) (lf 891795194289471510) (lf 139104396091565) (lf 139104396091565)) (lf 3473729)) (node (node (lf 61027123585039) (lf 138552827412566) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040714439) (lf 675614713446580232) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 127550328553508) (lf 2023543) (lf 2023543)) (lf 3244399))) (node (node (node (lf 113811198828687) (lf 117657945423896) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622745) (lf 9297996768450533867548) (lf 12416622745) (lf 12416622745)) (node (lf 972895731106496662) (lf 1044912086343516172) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140204578889967) (lf 137454792163436) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 14563877001) (lf 138549740404776) (lf 14563877001) (lf 14563877001)) (node (lf 12819226783) (lf 1080980466318344264) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 1071934784022134798) (lf 6376087583) (lf 6376087583)) (lf 3473693)) (node (node (lf 29139809902597) (lf 138550948364346) (lf 29139809902597) (lf 29139809902597)) (node (lf 99135754527527676485877768) (lf 13288874054) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826438094895) (lf 9076897045045469675542) (lf 69826438094895) (lf 69826438094895)) (lf 3457353)) (node (node (lf 3288670225) (lf 684626313029550096) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 74770146426888) (lf 14027448525) (lf 14027448525)) (node (lf 2039929) (lf 13288128550) (lf 2039929) (lf 2039929)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 11879702673) (lf 5829873768000938803216) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 1071931485487136776) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554793) (lf 16375513126) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (node (lf 9150418326558640242840) (lf 1134992876326420508) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401685) (lf 1044912086343532556) (lf 5973401685) (lf 5973401685)) (node (lf 1153061709118619838) (lf 137455329034356) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 50029859676187) (lf 102266124582956) (lf 50029859676187) (lf 50029859676187)) (node (lf 516145) (lf 9298113888429124780108) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 9002893891570336563214) (lf 6375989279) (lf 6375989279)) (lf 3440927)) (node (node (lf 30239724216359) (lf 113254932742211) (lf 30239724216359) (lf 30239724216359)) (node (lf 1687756) (lf 15570108449) (lf 1687756) (lf 1687756)) (node (lf 132507191861423) (lf 10335076378) (lf 132507191861423) (lf 132507191861423)) (lf 3457357))) (node (node (node (lf 92919001391241) (lf 3359103) (lf 92919001391241) (lf 92919001391241)) (node (lf 64325524299827) (lf 927820693310603280) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 127552476479496) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732002907) (lf 1098987168514752550) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 114910844559497) (lf 131951865233436) (lf 114910844559497) (lf 114910844559497)) (node (lf 1126004373065261210) (lf 7822203200455068467230) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1117012018962530456) (lf 9002893890470824935436) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3252619) (lf 8707755023276515573828) (lf 3252619) (lf 3252619))) (node (node (lf 981886983952629915) (lf 11677532206) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548449) (lf 88519813251080) (lf 1548449) (lf 1548449)) (node (lf 1153042465383121056) (lf 9076491721079005593622) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3424553)) (node (node (lf 57727112224777) (lf 131955086458956) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906480325) (lf 17249026170) (lf 15906480325) (lf 15906480325)) (node (lf 132507192107185) (lf 7305793443383040573466) (lf 132507192107185) (lf 132507192107185)) (lf 3424597))) (node (node (node (lf 42334217674757) (lf 94567664025616) (lf 42334217674757) (lf 42334217674757)) (node (lf 65424633258023) (lf 7822203197156533583896) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443449557) (lf 8707754990291166740488) (lf 16443449557) (lf 16443449557)) (node (lf 138555311210682) (lf 16375513138) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 47830836387863) (lf 918821190502998046) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 1134999473396187176) (lf 12685107357) (lf 12685107357)) (node (lf 16846119067) (lf 8781325797102559870990) (lf 16846119067) (lf 16846119067)) (node (lf 3293453) (lf 8560235114981610897478) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 116560312827956) (lf 1302559) (lf 1302559)) (node (lf 11953868501719538221060) (lf 10066599958) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8255283307) (lf 10066739222) (lf 8255283307) (lf 8255283307)) (lf 3424565)) (node (node (lf 130304007577741) (lf 119860995244116) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322848423588720590862) (lf 8707493781512778776584) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1675407239156768820) (lf 135247849373732) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3514795))) (node (node (node (lf 43433863553039) (lf 86871619387416) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639465) (lf 9372062965723380514840) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 8781289767206029213708) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513900345131196) (lf 137452242026566) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1253401) (lf 98967321215016) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 1080959575597318190) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 9529868302) (lf 14832853149) (lf 14832853149)) (lf 3408153)) (node (node (lf 1318945) (lf 138550679928886) (lf 1318945) (lf 1318945)) (node (lf 14362984647) (lf 1056806) (lf 14362984647) (lf 14362984647)) (node (lf 131957301805228) (lf 7305793441184017317910) (lf 131957301805228) (lf 131957301805228)) (lf 3195205)) (node (node (lf 130854635831471) (lf 1135026961187029059) (lf 130854635831471) (lf 130854635831471)) (node (lf 1712209) (lf 7748308125674411048968) (lf 1712209) (lf 1712209)) (node (lf 1684415537923154006) (lf 945864778902454308) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3441009)))) (node (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 16174686381) (lf 6346391609265000529936) (lf 16174686381) (lf 16174686381)) (node (lf 12470404365078758056002) (lf 882780298319020040) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 136905775456441) (lf 108856349179942) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 82209907429036952849072140) (lf 92369446043676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 34638576115739) (lf 8855364982673246896156) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973385289) (lf 107761535320076) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 1107993268392067122) (lf 1056893) (lf 1056893))) (node (node (lf 50031738740763) (lf 113261241024556) (lf 50031738740763) (lf 50031738740763)) (node (lf 466993) (lf 8855401042256591503444) (lf 466993) (lf 466993)) (node (lf 778321) (lf 9076689875064563744782) (lf 778321) (lf 778321)) (lf 3178789)) (node (node (lf 161631833538599) (lf 14630469704) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535388872717) (lf 15972810785) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436039342) (lf 107762474844186) (lf 131957436039342) (lf 131957436039342)) (lf 3408207))) (node (node (node (lf 11275534473) (lf 3473791) (lf 11275534473) (lf 11275534473)) (node (lf 16443187381) (lf 8855391997673941401616) (lf 16443187381) (lf 16443187381)) (node (lf 12544308438262711230532) (lf 135249057988616) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 67627146502203) (lf 1062977062656868390) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 7674638256168252850312) (lf 138548935098396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124085) (lf 7600878300367170224158) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905947) (lf 8707809035685718540300) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326211) (lf 9224263857341322543172) (lf 3326211) (lf 3326211))) (node (node (lf 51129237069837) (lf 117659421818926) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105529) (lf 88520081571852) (lf 2105529) (lf 2105529)) (node (lf 66528037642281) (lf 891795194289356822) (lf 66528037642281) (lf 66528037642281)) (lf 3375405)) (node (node (lf 128104984289417) (lf 1144026463994478659) (lf 128104984289417) (lf 128104984289417)) (node (lf 15906480269) (lf 1062957271447273505) (lf 15906480269) (lf 15906480269)) (node (lf 132507057856721) (lf 9076680874462378754074) (lf 132507057856721) (lf 132507057856721)) (lf 3408215))) (node (node (node (lf 112710479126669) (lf 102264245534736) (lf 112710479126669) (lf 112710479126669)) (node (lf 93696104730989123407757334) (lf 927825091357114392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 9224317867551502254088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 114852675792889672658419804) (lf 115461874925636) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1252047977422454807) (lf 117658348077086) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091061) (lf 9298086847040151207976) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 9529753614) (lf 6241869901) (lf 6241869901)) (node (lf 3375377) (lf 8781695123058330501190) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614550798358) (lf 136351522422836) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1671365) (lf 10335035418) (lf 1671365) (lf 1671365)) (node (lf 68726792478765) (lf 127553416003606) (lf 68726792478765) (lf 68726792478765)) (lf 3440955)) (node (node (lf 129754184654988) (lf 1117009263874179139) (lf 129754184654988) (lf 129754184654988)) (node (lf 12322920488879339913230) (lf 78074452492296) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028021) (lf 15570108452) (lf 139104933028021) (lf 139104933028021)) (lf 3228003))) (node (node (node (lf 43433863667727) (lf 98966247473176) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 756690504137375772) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 9076473701182937939980) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 137453047332946) (lf 2089087) (lf 2089087))) (node (node (lf 10330573028833030774792) (lf 112161460944936) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325111) (lf 963870381587365942) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 127552879132686) (lf 16980353229) (lf 16980353229)) (lf 3522841)) (node (node (lf 270353) (lf 112162668904506) (lf 270353) (lf 270353)) (node (lf 40136939708425) (lf 409633) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929839) (lf 7748524306153106620438) (lf 62129856929839) (lf 62129856929839)) (lf 3162439)) (node (node (lf 3288719405) (lf 139654083887216) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 9076473698983914684424) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672183) (lf 1126015363751493668) (lf 140204444672183) (lf 140204444672183)) (lf 3539313)))) (node (node (node (node (lf 4630814725) (lf 3342715) (lf 4630814725) (lf 4630814725)) (node (lf 8855234388183685070992) (lf 7895918111459421437968) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 120410953392339) (lf 1062924286098194440) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641107641) (lf 135247849472038) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 97316511015053) (lf 100066027552796) (lf 97316511015053) (lf 97316511015053)) (node (lf 11585104751533025091634) (lf 8855401011470265925660) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973286937) (lf 130851279847436) (lf 5973286937) (lf 5973286937)) (node (lf 2105597) (lf 1107994367903711282) (lf 2105597) (lf 2105597))) (node (node (lf 10404369013426366930954) (lf 131952938975276) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 96718788214909369626001440) (lf 630578723279699976) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 663585) (lf 9003056021156922195982) (lf 663585) (lf 663585)) (lf 3326245)) (node (node (lf 57727112241189) (lf 136347495497795) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285802504260) (lf 16375881844) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129856913457) (lf 129752707727386) (lf 62129856913457) (lf 62129856913457)) (lf 3539279))) (node (node (node (lf 1812062219) (lf 11543273516) (lf 1812062219) (lf 1812062219)) (node (lf 31339772796967) (lf 6641539518842936737816) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785989) (lf 945830694041829384) (lf 121510330785989) (lf 121510330785989)) (node (lf 13946297033705294348346) (lf 1108019656671526950) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 14295670937) (lf 95668115193886) (lf 14295670937) (lf 14295670937)) (node (lf 4094074925) (lf 1080950779504295966) (lf 4094074925) (lf 4094074925)) (node (lf 14832853203) (lf 9003074034455920082956) (lf 14832853203) (lf 14832853203)) (node (lf 3514795) (lf 8707908145663846449220) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736280076) (lf 138550143057966) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 9529729038) (lf 565315) (lf 565315)) (node (lf 1621357445551554600) (lf 1107967979624366102) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3359023)) (node (node (lf 127555161366664) (lf 131955220676686) (lf 127555161366664) (lf 127555161366664)) (node (lf 121509793800333) (lf 1071972170840522834) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445818464107209818288) (lf 9076843004048964386842) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3440987))) (node (node (node (lf 112160656195725) (lf 116557896908816) (lf 112160656195725) (lf 112160656195725)) (node (lf 135252682408119) (lf 1134990677303164952) (lf 135252682408119) (lf 135252682408119)) (node (lf 47834326425623) (lf 9076842994153359736840) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792886373586534460) (lf 135253084520516) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100615985504407) (lf 136350046027806) (lf 100615985504407) (lf 100615985504407)) (node (lf 9298010295745849426076) (lf 9298122875837170237480) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369941) (lf 1107963581577854990) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 9224480031222948347974) (lf 3490065) (lf 3490065))) (node (node (lf 105014032031895) (lf 12214403126) (lf 105014032031895) (lf 105014032031895)) (node (lf 47834058006599) (lf 2550431777) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722466349) (lf 135249997512726) (lf 62129722466349) (lf 62129722466349)) (lf 3375425)) (node (node (lf 26941189316623) (lf 119861129461846) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967751) (lf 8781289765007005958152) (lf 131405666967751) (lf 131405666967751)) (node (lf 138555110105268) (lf 16509747236) (lf 138555110105268) (lf 138555110105268)) (lf 3178857))) (node (node (node (lf 96217938927759) (lf 112160387203096) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639129) (lf 9297915703657241051164) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164759) (lf 7748326142271943819276) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711704186634616894) (lf 135255500439656) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119307280507017) (lf 119858042454056) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 954876376337989704) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 135249460641806) (lf 6376087639) (lf 6376087639)) (lf 3375389)) (node (node (lf 1319057) (lf 119859250413626) (lf 1319057) (lf 1319057)) (node (lf 57729796874309) (lf 13153894433) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324303) (lf 9076743922658138800150) (lf 69826438324303) (lf 69826438324303)) (lf 3293511)) (node (node (lf 3288703017) (lf 5756068777307456864272) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 9224065665972369047560) (lf 7583965257) (lf 7583965257)) (node (lf 139654621749430) (lf 1126034055449444388) (lf 139654621749430) (lf 139654621749430)) (lf 3342709)))) (node (node (node (node (lf 40134926016521) (lf 3441021) (lf 40134926016521) (lf 40134926016521)) (node (lf 168229171806259) (lf 7895963147455695224848) (lf 168229171806259) (lf 168229171806259)) (node (lf 14631485651) (lf 9127215112) (lf 14631485651) (lf 14631485651)) (node (lf 9445854496202495295672) (lf 1071964470836232230) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 114910844559503) (lf 113260167282716) (lf 114910844559503) (lf 114910844559503)) (node (lf 138001528610971) (lf 7895963155152276619294) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 1062926485121548300) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 1108019656671526962) (lf 3187075) (lf 3187075))) (node (node (lf 120409073885339) (lf 98967723868206) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564833) (lf 74775448043528) (lf 1564833) (lf 1564833)) (node (lf 1810593) (lf 9076897040647423164430) (lf 1810593) (lf 1810593)) (lf 3260711)) (node (node (lf 57728185999399) (lf 113263388508236) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027432133) (lf 17248993398) (lf 14027432133) (lf 14027432133)) (node (lf 111225898279995991730552880) (lf 137449289236506) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3277139))) (node (node (node (lf 24740957921293) (lf 83572547584016) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638307680295) (lf 6715371531134182948888) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916741) (lf 1107960283043086344) (lf 14295916741) (lf 14295916741)) (node (lf 139105067032763) (lf 14093533234) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14228553880) (lf 837756396606275614) (lf 14228553880) (lf 14228553880)) (node (lf 8389107757) (lf 7896026211044618059816) (lf 8389107757) (lf 8389107757)) (node (lf 14832853147) (lf 9224470992137856385036) (lf 14832853147) (lf 14832853147)) (node (lf 3227913) (lf 9224434994127162933316) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186381) (lf 102266661453876) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 882794047180668942) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355549880488) (lf 945838390623125526) (lf 136355549880488) (lf 136355549880488)) (lf 3277107)) (node (node (lf 59926672416805) (lf 138552290541646) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 630578717172793352) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 107756703236132) (lf 68727597867093) (lf 68727597867093)) (lf 3408225))) (node (node (node (lf 1171471) (lf 136349106503696) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 8855392002071987912728) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 639588115450806284) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067180221) (lf 129755660517446) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 100066162573463) (lf 139648580960286) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228341791) (lf 918828887084433452) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 945833992576614414) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 9076861061328427384936) (lf 3277079) (lf 3277079))) (node (node (lf 720663361889681550) (lf 117659958689846) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1468220762757849154) (lf 108856349065249) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 132507057627309) (lf 945838390623223830) (lf 132507057627309) (lf 132507057627309)) (lf 3506497)) (node (node (lf 11142328850567662002190) (lf 139652339056726) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 13893165199) (lf 82472499068936) (lf 13893165199) (lf 13893165199)) (node (lf 69827109511255) (lf 135247849472036) (lf 69827109511255) (lf 69827109511255)) (lf 3285391))) (node (node (node (lf 95668115996815) (lf 119856968712216) (lf 95668115996815) (lf 95668115996815)) (node (lf 16711622837) (lf 927827290380369948) (lf 16711622837) (lf 16711622837)) (node (lf 1108004270019068054) (lf 1062926485121433612) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204578889919) (lf 134156391448686) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 14564139161) (lf 139649252048936) (lf 14564139161) (lf 14564139161)) (node (lf 17114325167) (lf 1135023662652096584) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 7305793436785970806798) (lf 6376054863) (lf 6376054863)) (lf 3490077)) (node (node (lf 1315079681447624741) (lf 1135009369000796218) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 99135754527527676485861384) (lf 17248600134) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13503521126143666798638) (lf 9224480004834669281302) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3490121)) (node (node (lf 7583703081) (lf 7600743184681767469072) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 882780298319003656) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393833) (lf 14093533222) (lf 66528440393833) (lf 66528440393833)) (lf 3277175))))) (node (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 16174686383) (lf 6198808649475800924176) (lf 16174686383) (lf 16174686383)) (node (lf 1080978823360118928) (lf 1107960283042971656) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905775554777) (lf 16509747238) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9346855575561) (lf 139648178307096) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 7822338307344378200092) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 1062926485121449996) (lf 5973401673) (lf 5973401673)) (node (lf 1153061709118554302) (lf 891820483057057842) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 50031738724379) (lf 11543314476) (lf 50031738724379) (lf 50031738724379)) (node (lf 516129) (lf 8855392031758801862734) (lf 516129) (lf 516129)) (node (lf 8523603999) (lf 9076680867865308987406) (lf 8523603999) (lf 8523603999)) (lf 3473695)) (node (node (lf 1324087980348211239) (lf 14227767368) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1786060) (lf 17248878696) (lf 1786060) (lf 1786060)) (node (lf 140203773255855) (lf 84665751093274) (lf 140203773255855) (lf 140203773255855)) (lf 3490125))) (node (node (node (lf 92369178460297) (lf 3383707) (lf 92369178460297) (lf 92369178460297)) (node (lf 64324987412517) (lf 954842291477479440) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 129751499767816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727731871803) (lf 1107994367903711270) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6493974569610265067656) (lf 1080949679992627228) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 137451571470490) (lf 6715425577628246376478) (lf 137451571470490) (lf 137451571470490)) (node (lf 1794139) (lf 9076680866765797359628) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 8781541999571487998020) (lf 3260675) (lf 3260675))) (node (node (lf 119859250954395) (lf 112161863598126) (lf 119859250954395) (lf 119859250954395)) (node (lf 2105533) (lf 1044909887320236040) (lf 2105533) (lf 2105533)) (node (lf 23757406274) (lf 82465922514966) (lf 23757406274) (lf 23757406274)) (lf 3457321)) (node (node (lf 57727649128457) (lf 136353133035596) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758931085) (lf 130852689133618) (lf 13758931085) (lf 13758931085)) (node (lf 132507192074449) (lf 8707745992987516633114) (lf 132507192074449) (lf 132507192074449)) (lf 3473749))) (node (node (node (lf 42334217805837) (lf 95667175669776) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258007) (lf 6715425574329711493144) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832804037) (lf 8781541966586139164680) (lf 14832804037) (lf 14832804037)) (node (lf 139654822838458) (lf 16509747250) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 47832447000599) (lf 113260301500446) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 7822338313941447966760) (lf 16980091067) (lf 16980091067)) (node (lf 1126020867820241050) (lf 9076473702282449567758) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326221) (lf 8781596043866528170054) (lf 3326221) (lf 3326221))) (node (node (lf 17044242358287) (lf 117659824472116) (lf 17044242358287) (lf 17044242358287)) (node (lf 11953868503918561476612) (lf 10805755926) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8255299691) (lf 107762206408726) (lf 8255299691) (lf 8255299691)) (lf 3359031)) (node (node (lf 130304812884109) (lf 131955623329876) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920481182758518798) (lf 5534662808028219293704) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1675405039931916340) (lf 409636) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3539297))) (node (node (node (lf 25840603750411) (lf 92369177608216) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825639449) (lf 6346391615862070296604) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 9076437672385918910476) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445872513900345000124) (lf 129756465823826) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330573015638421454856) (lf 100066832859176) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4228243487) (lf 9298239972726016966702) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 107761669537806) (lf 14832804045) (lf 14832804045)) (lf 3424537)) (node (node (lf 270367) (lf 139650191573046) (lf 270367) (lf 270367)) (node (lf 44535120453701) (lf 2105382) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135039063399170220) (lf 7748515298953851863062) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3260741)) (node (node (lf 130853696299150) (lf 139652607492186) (lf 130853696299150) (lf 130853696299150)) (node (lf 5436465229) (lf 8559964864919107715080) (lf 5436465229) (lf 5436465229)) (node (lf 1684412239320891446) (lf 1044943972181000228) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3457393)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 11879653521) (lf 6420178585559972954128) (lf 11879653521) (lf 11879653521)) (node (lf 1522263958689046594) (lf 891787497707978760) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905775325369) (lf 127550328553510) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 82209907429036952849072136) (lf 94568469331996) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67624193450035) (lf 8043735265026314502172) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901717) (lf 108861046964236) (lf 8120901717) (lf 8120901717)) (node (lf 1056889) (lf 945864778902454322) (lf 1056889) (lf 1056889))) (node (node (lf 50031738707979) (lf 116559775957036) (lf 50031738707979) (lf 50031738707979)) (node (lf 1056825) (lf 9298239993616737894484) (lf 1056825) (lf 1056825)) (node (lf 778273) (lf 9076743918260092289038) (lf 778273) (lf 778273)) (lf 3195173)) (node (node (lf 1384489) (lf 16107044936) (lf 1384489) (lf 1384489)) (node (lf 59929625468997) (lf 15973228654) (lf 59929625468997) (lf 59929625468997)) (node (lf 139654017433774) (lf 108861986488346) (lf 139654017433774) (lf 139654017433774)) (lf 3440975))) (node (node (node (lf 92369178460297) (lf 3506559) (lf 92369178460297) (lf 92369178460297)) (node (lf 16443220149) (lf 9298239956233342550032) (lf 16443220149) (lf 16443220149)) (node (lf 119311307530437) (lf 137448081276936) (lf 119311307530437) (lf 119311307530437)) (node (lf 13946306041455445885018) (lf 1071984262045827110) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 7674638256168252833928) (lf 139648446742556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124077) (lf 927828389891997726) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 8707908114877520871436) (lf 67626072694811) (lf 67626072694811)) (node (lf 3350935) (lf 8781596042767016542276) (lf 3350935) (lf 3350935))) (node (node (lf 10478020867438799962124) (lf 119858445107246) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1450145) (lf 9395511308) (lf 1450145) (lf 1450145)) (node (lf 62129453998121) (lf 945838390623109142) (lf 62129453998121) (lf 62129453998121)) (lf 3391789)) (node (node (lf 128105521160329) (lf 116562057658446) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323589) (lf 945864784204152902) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057660081) (lf 8560181047596826542106) (lf 132507057660081) (lf 132507057660081)) (lf 3424599))) (node (node (node (lf 112711552868493) (lf 9664266256) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669463) (lf 954846689523990552) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 8707908112678497615880) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419772) (lf 129755526299716) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10256777044239291973655) (lf 119857371365406) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12684992669) (lf 8043735271623384268840) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 1044913185855143950) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 9003056051943247773766) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614550798350) (lf 138550545711156) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1736901) (lf 10805788698) (lf 1736901) (lf 1736901)) (node (lf 59930564993069) (lf 129752439291926) (lf 59930564993069) (lf 59930564993069)) (lf 3473723)) (node (node (lf 1062952877965025420) (lf 138552693194836) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448519) (lf 639585917232857096) (lf 14027448519) (lf 14027448519)) (node (lf 136905641074869) (lf 15838576676) (lf 136905641074869) (lf 136905641074869)) (lf 3260771))) (node (node (node (lf 9961593097067841052682) (lf 100065759117336) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8120639513) (lf 7600815248872875294748) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415255) (lf 693631310845132812) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827243729007) (lf 129757942218856) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10268893321) (lf 113260972589096) (lf 10268893321) (lf 10268893321)) (node (lf 12819325103) (lf 8855419042361449857082) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 129751902421006) (lf 14832738461) (lf 14832738461)) (lf 3244315)) (node (node (lf 1319071) (lf 113262180548666) (lf 1319071) (lf 1319071)) (node (lf 44535120453641) (lf 1318962) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574799) (lf 8560181045397803286550) (lf 69826572574799) (lf 69826572574799)) (lf 3211591)) (node (node (lf 3288719401) (lf 138555109113976) (lf 3288719401) (lf 3288719401)) (node (lf 5436448841) (lf 84671522357256) (lf 5436448841) (lf 5436448841)) (node (lf 136905775308983) (lf 1071984262045827108) (lf 136905775308983) (lf 136905775308983)) (lf 3178869)))) (node (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 32439284441139) (lf 6420223621556246741008) (lf 32439284441139) (lf 32439284441139)) (node (lf 119861130461395) (lf 1071931485487153160) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445854497302812360920) (lf 891820483057057830) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 114908697059469) (lf 102265050841116) (lf 114908697059469) (lf 114908697059469)) (node (lf 94905178124558541550665754) (lf 9298122869240100470812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901657) (lf 134149814779916) (lf 8120901657) (lf 8120901657)) (node (lf 2105593) (lf 1108000964973576242) (lf 2105593) (lf 2105593))) (node (node (lf 10404369013426501148682) (lf 136350985551916) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564861) (lf 725157614459142152) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 8781713106670514438158) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162407)) (node (node (lf 26940786663433) (lf 16912449608) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249052440094493409292) (lf 17248977012) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 111225898279995991999184976) (lf 130852219371546) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3162451))) (node (node (node (lf 1155085) (lf 12080144436) (lf 1155085) (lf 1155085)) (node (lf 31339772796951) (lf 7600770210677578252312) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206611) (lf 1044909887320375304) (lf 134705007206611) (lf 134705007206611)) (node (lf 13946306040904549089338) (lf 1126035154961088550) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 14295670941) (lf 98966650126366) (lf 14295670941) (lf 14295670941)) (node (lf 4094074909) (lf 7896134291938117009438) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139091) (lf 9076861010750892507148) (lf 138003542139091) (lf 138003542139091)) (node (lf 3547567) (lf 8781695121958818873412) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020239958028) (lf 139649654702126) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 581699) (lf 10805690382) (lf 581699) (lf 581699)) (node (lf 1621361843598065704) (lf 10066640918) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3162419)) (node (node (lf 127555698237576) (lf 1080977167783411779) (lf 127555698237576) (lf 127555698237576)) (node (lf 130305886822541) (lf 1108000967859552338) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818464106941382832) (lf 9003074042152501477402) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3490139))) (node (node (node (lf 112161729937549) (lf 117657408552976) (lf 112161729937549) (lf 112161729937549)) (node (lf 135252279746710) (lf 7822347312344609701912) (lf 135252279746710) (lf 135252279746710)) (node (lf 65426781003799) (lf 9224416946743304585224) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067245805) (lf 137452107808836) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 118208171548823) (lf 1116979577060089886) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 9298239969427482083368) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 9529769998) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 8781695129655400267858) (lf 3522833) (lf 3522833))) (node (node (lf 105014032031887) (lf 112162400469046) (lf 105014032031887) (lf 105014032031887)) (node (lf 12027664488512367419458) (lf 294945) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 68726792233005) (lf 137449020801046) (lf 68726792233005) (lf 68726792233005)) (lf 3408193)) (node (node (lf 61026184060967) (lf 131955757547606) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858267791) (lf 9076437670186895654920) (lf 114912858267791) (lf 114912858267791)) (node (lf 136355885252788) (lf 16778215460) (lf 136355885252788) (lf 136355885252788)) (lf 3309929))) (node (node (node (lf 113810124972175) (lf 113259898847256) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622839) (lf 6862963500321660567580) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 8781343810401557757964) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138711704186097745982) (lf 137454523727976) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 119309428007063) (lf 131952670539816) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292319) (lf 1080977167783411784) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 137448483930126) (lf 6376087631) (lf 6376087631)) (lf 3391773)) (node (node (lf 29140078370853) (lf 131953878499386) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 13154656324) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324271) (lf 9076843001849941131286) (lf 69826438324271) (lf 69826438324271)) (lf 3342663)) (node (node (lf 3288702993) (lf 6346364587667236257808) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 74769341120520) (lf 5436416017) (lf 5436416017)) (node (lf 136356019486902) (lf 409638) (lf 136356019486902) (lf 136356019486902)) (lf 3211639)))) (node (node (node (node (lf 40134926082057) (lf 3473789) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 9297915697060171284496) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 107761266884616) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 1107993268392067110) (lf 2056315) (lf 2056315))) (node (node (lf 97316510998665) (lf 116558702215196) (lf 97316510998665) (lf 97316510998665)) (node (lf 104466222637210) (lf 6420241643651337650206) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885013) (lf 1107962482066341900) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 1126035154961088562) (lf 3195139) (lf 3195139))) (node (node (lf 120409073901723) (lf 100067235512366) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105535) (lf 9127075848) (lf 2105535) (lf 2105535)) (node (lf 1777873) (lf 693636808537489430) (lf 1777873) (lf 1777873)) (lf 3309863)) (node (node (lf 57727112241161) (lf 116561923440716) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906513101) (lf 16778215457) (lf 15906513101) (lf 15906513101)) (node (lf 111225898279994892218925104) (lf 891797393312727066) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3293523))) (node (node (node (lf 42333143965709) (lf 85771570872336) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307680279) (lf 7600815246673852039192) (lf 34638307680279) (lf 34638307680279)) (node (lf 16443416787) (lf 8560172030501967134728) (lf 16443416787) (lf 16443416787)) (node (lf 140204578660539) (lf 15570108466) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14228553884) (lf 10603790366) (lf 14228553884) (lf 14228553884)) (node (lf 8389107741) (lf 927833887450136616) (lf 8389107741) (lf 8389107741)) (node (lf 16846119123) (lf 675618011981463566) (lf 16846119123) (lf 16846119123)) (node (lf 3293449) (lf 9003083072441500418116) (lf 3293449) (lf 3293449))) (node (node (lf 12684861581) (lf 12080185396) (lf 12684861581) (lf 12684861581)) (node (lf 42336097181701) (lf 891801246435426318) (lf 42336097181701) (lf 42336097181701)) (node (lf 16108036264) (lf 1044917583901671446) (lf 16108036264) (lf 16108036264)) (lf 3309875)) (node (node (lf 33538124849165) (lf 139651802185806) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104501263) (lf 76974940848136) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727597867061) (lf 108856349081636) (lf 68727597867061) (lf 68727597867061)) (lf 3440993))) (node (node (node (lf 17043571204107) (lf 138548129792016) (lf 17043571204107) (lf 17043571204107)) (node (lf 3825655849) (lf 9298113859841822457880) (lf 3825655849) (lf 3825655849)) (node (lf 103366625961301253300994070) (lf 78074720927756) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664527069) (lf 130855172161606) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 117658348617879) (lf 1144001175226966046) (lf 117658348617879) (lf 117658348617879)) (node (lf 8523341883) (lf 7822239238048180518958) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 1044913185855160334) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 9076870068527682142312) (lf 3293463) (lf 3293463))) (node (node (lf 855771900802187414) (lf 119858981978166) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14362984647) (lf 127550328438817) (lf 14362984647) (lf 14362984647)) (node (lf 139104127393965) (lf 1044917583901769750) (lf 139104127393965) (lf 139104127393965)) (lf 3522881)) (node (node (lf 131403519221903) (lf 131956025983066) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 675614714251886600) (lf 16040714383) (lf 16040714383)) (node (lf 69827109511223) (lf 137447141163044) (lf 69827109511223) (lf 69827109511223)) (lf 3342703))) (node (node (node (lf 113260302041231) (lf 131951596797976) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416524441) (lf 954848888547246108) (lf 12416524441) (lf 12416524441)) (node (lf 1108004270018969750) (lf 1107962482066227212) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140204578824383) (lf 135255903092846) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 7969822190145161576584) (lf 95669054717996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325151) (lf 1080981565829988424) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 7748515294555805351950) (lf 8523604055) (lf 8523604055)) (lf 3522845)) (node (node (lf 1315075283132653572) (lf 139650460008506) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 14698537165) (lf 14093533217) (lf 14698537165) (lf 14698537165)) (node (lf 13503584177088541343790) (lf 10335059994) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3539273)) (node (node (lf 7583703057) (lf 7822104113566684741648) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 891787497707962376) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950812216) (lf 15570108454) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3309943))))) (node (node (node (node (node (lf 141841429250052) (lf 3473785) (lf 141841429250052) (lf 141841429250052)) (node (lf 11879686313) (lf 702640711539064848) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 9127116808) (lf 1728595) (lf 1728595)) (node (lf 136905775554745) (lf 16778215462) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 82208726765350394861289480) (lf 1143997876692082712) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 33539064487963) (lf 8043699236229295472668) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901719) (lf 1107962482066243596) (lf 8120901719) (lf 8120901719)) (node (lf 1153061708850118846) (lf 1044942872669356082) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 32437673615371) (lf 94562832375852) (lf 32437673615371) (lf 32437673615371)) (node (lf 499761) (lf 9298239990318203011150) (lf 499761) (lf 499761)) (node (lf 778333) (lf 8560181040999756775438) (lf 778333) (lf 778333)) (lf 3490079)) (node (node (lf 161631296618535) (lf 116553870278723) (lf 161631296618535) (lf 161631296618535)) (node (lf 1786062) (lf 15838576673) (lf 1786062) (lf 1786062)) (node (lf 139654084813006) (lf 1107970178647638042) (lf 139654084813006) (lf 139654084813006)) (lf 3539277))) (node (node (node (lf 10201727113) (lf 3408255) (lf 10201727113) (lf 10201727113)) (node (lf 11363716799950966136882) (lf 963849490866438160) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544200349672429731908) (lf 130851011411976) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69827243630651) (lf 1108000964973576230) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 7674566190327676371080) (lf 136349911810076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 137451705688218) (lf 7896017198347805163550) (lf 137451705688218) (lf 137451705688218)) (node (lf 67626206978131) (lf 9224254819355742208012) (lf 67626206978131) (lf 67626206978131)) (node (lf 3293443) (lf 9002902928456405270596) (lf 3293443) (lf 3293443))) (node (node (lf 119859250970779) (lf 113261375242286) (lf 119859250970779) (lf 119859250970779)) (node (lf 1515697) (lf 1107960283781840904) (lf 1515697) (lf 1515697)) (node (lf 1908841) (lf 10066624534) (lf 1908841) (lf 1908841)) (lf 3506473)) (node (node (lf 89464347826477860678582280) (lf 138552156323916) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15906611405) (lf 891820483057057825) (lf 15906611405) (lf 15906611405)) (node (lf 132507192074417) (lf 8781532969282489057306) (lf 132507192074417) (lf 132507192074417)) (lf 3539285))) (node (node (node (lf 81000833945388945089052676) (lf 98965710602256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65425170161703) (lf 7896017195049270280216) (lf 65425170161703) (lf 65425170161703)) (node (lf 16443482325) (lf 8560235080896750436360) (lf 16443482325) (lf 16443482325)) (node (lf 2072701) (lf 16778215474) (lf 2072701) (lf 2072701))) (node (node (lf 47832447049751) (lf 116558836432926) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 8043699242826365239336) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 84671925010446) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 9076743949046417866822) (lf 3211535) (lf 3211535))) (node (node (lf 52228882915351) (lf 119858847760436) (lf 52228882915351) (lf 52228882915351)) (node (lf 14228750533) (lf 10067386390) (lf 14228750533) (lf 14228750533)) (node (lf 1941613) (lf 108861718052886) (lf 1941613) (lf 1941613)) (lf 3359035)) (node (node (lf 103365905588364) (lf 1080980466318344259) (lf 103365905588364) (lf 103365905588364)) (node (lf 12322920488879407095822) (lf 639585916293333000) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1675407238955171892) (lf 13288128548) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3162467))) (node (node (node (lf 43432789794827) (lf 94568200896536) (lf 43432789794827) (lf 43432789794827)) (node (lf 8120639541) (lf 6420178592157042720796) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 82472767504396) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872513899808129212) (lf 130855977467986) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10330573028833030774806) (lf 102265856147496) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341871) (lf 9372026949020989390894) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 108861181181966) (lf 16980353237) (lf 16980353237)) (lf 3473689)) (node (node (lf 270365) (lf 1144014369366499382) (lf 270365) (lf 270365)) (node (lf 48933166964805) (lf 127550328455201) (lf 48933166964805) (lf 48933166964805)) (node (lf 138554371571884) (lf 8560172038198548529174) (lf 138554371571884) (lf 138554371571884)) (lf 3293509)) (node (node (lf 130854635823246) (lf 136355548954736) (lf 130854635823246) (lf 130854635823246)) (node (lf 5436465225) (lf 8707538817509052563464) (lf 5436465225) (lf 5436465225)) (node (lf 1684415537855774774) (lf 1044950569250865188) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3482023)))) (node (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 16174686377) (lf 711647910793822224) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157712302146) (lf 945830694041731080) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905641238745) (lf 130849266090022) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 82209907429036952849055752) (lf 95667980976156) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67623924949019) (lf 8855392004271011168284) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 127552744914956) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 1044943972181000242) (lf 1056881) (lf 1056881))) (node (node (lf 10404224882845128286218) (lf 117659287601196) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 401441) (lf 9298239994716249522262) (lf 401441) (lf 401441)) (node (lf 761937) (lf 8707908115977032499214) (lf 761937) (lf 761937)) (lf 3260709)) (node (node (lf 31338833174565) (lf 131948912115779) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458639373) (lf 17248927854) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 115459056353306) (lf 1974385) (lf 1974385)) (lf 3457359))) (node (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 134153036562613) (lf 7822122132363240767512) (lf 134153036562613) (lf 134153036562613)) (node (lf 134704738771155) (lf 882780298319118344) (lf 134704738771155) (lf 134704738771155)) (node (lf 13946306041455445884986) (lf 1108013059601661990) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 12147990681) (lf 92369580261406) (lf 12147990681) (lf 12147990681)) (node (lf 4094124061) (lf 954849988058873886) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357961242) (lf 9076842996352382992396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3449251) (lf 9076743947946906239044) (lf 3449251) (lf 3449251))) (node (node (lf 10478164982626875817996) (lf 131953073193006) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 2105521) (lf 10805673996) (lf 2105521) (lf 2105521)) (node (lf 66527500509225) (lf 1044917583901655062) (lf 66527500509225) (lf 66527500509225)) (lf 3457325)) (node (node (lf 101166882300040) (lf 117661569302606) (lf 101166882300040) (lf 101166882300040)) (node (lf 130306155323533) (lf 1071965570347876385) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789224625) (lf 9076689881661633511450) (lf 132506789224625) (lf 132506789224625)) (lf 3473751))) (node (node (node (lf 112711552966797) (lf 112159850332176) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322647) (lf 963853888912949272) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641470535) (lf 8781695088973470040072) (lf 52232641470535) (lf 52232641470535)) (node (lf 114852675792889672658288700) (lf 130855037943876) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1252047979033067543) (lf 131951999451166) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091053) (lf 9298113868637915480104) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 1071934784022020110) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 9076843028238220197958) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614550765582) (lf 139650057355316) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14228750533) (lf 10335821850) (lf 14228750533) (lf 14228750533)) (node (lf 68727060930637) (lf 130851950936086) (lf 68727060930637) (lf 68727060930637)) (lf 3506491)) (node (node (lf 129754989961356) (lf 139652204838996) (lf 129754989961356) (lf 129754989961356)) (node (lf 16040730831) (lf 7305550239107557474312) (lf 16040730831) (lf 16040730831)) (node (lf 139104664330421) (lf 15972810788) (lf 139104664330421) (lf 139104664330421)) (lf 3309923))) (node (node (node (lf 9961593105864873607183) (lf 102264782405656) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 12416639157) (lf 7822176177757792567324) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 84671790792716) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243728991) (lf 130857453863016) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 12416393367) (lf 116559507521576) (lf 12416393367) (lf 12416393367)) (node (lf 12819325087) (lf 1080976068271767624) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 130851414065166) (lf 16980353181) (lf 16980353181)) (lf 3277083)) (node (node (lf 1319069) (lf 116560715481146) (lf 1319069) (lf 1319069)) (node (lf 57730333745223) (lf 1056818) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574767) (lf 9002902903167637831702) (lf 69826572574767) (lf 69826572574767)) (lf 3227975)) (node (node (lf 3288719377) (lf 139654620758136) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 7305604282303086018568) (lf 7583965261) (lf 7583965261)) (node (lf 140204310192311) (lf 1108013059601661988) (lf 140204310192311) (lf 140204310192311)) (lf 3277173)))) (node (node (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (node (lf 168228903354419) (lf 756683907067609104) (lf 168228903354419) (lf 168228903354419)) (node (lf 14363033811) (lf 1098953083654029320) (lf 14363033811) (lf 14363033811)) (node (lf 9445854497302812229816) (lf 945863679390810150) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 97316511015049) (lf 10469572636) (lf 97316511015049) (lf 97316511015049)) (node (lf 11585104751533025091610) (lf 9298239962830412316700) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384981) (lf 135249326424076) (lf 14564384981) (lf 14564384981)) (node (lf 2105585) (lf 1062977062656868402) (lf 2105585) (lf 2105585))) (node (node (lf 102815008792731) (lf 138550008840236) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 74769206878216) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 9003083042754686468110) (lf 1810649) (lf 1810649)) (lf 3211559)) (node (node (lf 57727649128487) (lf 17046683720) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285802504204) (lf 16509747233) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 111225898279995991999184944) (lf 134150754304026) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3195219))) (node (node (node (lf 15944059559947) (lf 12482797626) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772698647) (lf 7895918115857467949080) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804051) (lf 1071931485487251464) (lf 14832804051) (lf 14832804051)) (node (lf 140204713140443) (lf 13153894450) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 12080873624) (lf 100066161770526) (lf 12080873624) (lf 12080873624)) (node (lf 8389107765) (lf 783718698971414568) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439131) (lf 9076870017950147264524) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178761) (lf 9076843027138708570180) (lf 3178761) (lf 3178761))) (node (node (lf 10537361549) (lf 1144009971319988270) (lf 10537361549) (lf 10537361549)) (node (lf 680003) (lf 9530515470) (lf 680003) (lf 680003)) (node (lf 136905372803241) (lf 882787994900414486) (lf 136905372803241) (lf 136905372803241)) (lf 3195187)) (node (node (lf 1417261) (lf 136353267253326) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 1108013059601661985) (lf 130306960629901) (lf 130306960629901)) (node (lf 9445818463007429755056) (lf 311332) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3318163))) (node (node (node (lf 112161730035853) (lf 119856431841296) (lf 112161730035853) (lf 112161730035853)) (node (lf 135252682399894) (lf 8855364980474223640600) (lf 135252682399894) (lf 135252682399894)) (node (lf 65427317907527) (lf 9076861008551869251592) (lf 65427317907527) (lf 65427317907527)) (node (lf 139105067245789) (lf 115462009143366) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 118209782161559) (lf 138549069316126) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341815) (lf 9372062974519473537064) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 882783596853903374) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 9224480037820018114642) (lf 3211543) (lf 3211543))) (node (node (lf 105014031999119) (lf 113261912113206) (lf 105014031999119) (lf 105014031999119)) (node (lf 1468216364308684866) (lf 1318948) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 139104396091597) (lf 882787994900512790) (lf 139104396091597) (lf 139104396091597)) (lf 3440961)) (node (node (lf 61026049777679) (lf 136353804124246) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 675614713312362504) (lf 131405666967695) (lf 131405666967695)) (node (lf 138554908508340) (lf 108856349179940) (lf 138554908508340) (lf 138554908508340)) (lf 3342697))) (node (node (node (lf 113811198713999) (lf 116558433779736) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622761) (lf 9297933718055750565916) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270019068102) (lf 9395535884) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 115457138711701987074490430) (lf 130857722298476) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12416393353) (lf 136350717116456) (lf 12416393353) (lf 12416393353)) (node (lf 17114325175) (lf 963886874261880904) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 1044913185855258638) (lf 8523604059) (lf 8523604059)) (lf 3440925)) (node (node (lf 24741763391493) (lf 136351925076026) (lf 24741763391493) (lf 24741763391493)) (node (lf 99135164195684672269221896) (lf 13288128545) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 61030076637231) (lf 9076870023447705403414) (lf 61030076637231) (lf 61030076637231)) (lf 3424585)) (node (node (lf 7583703085) (lf 6641512492847125954576) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 9127100424) (lf 7583965201) (lf 7583965201)) (node (lf 139654554370230) (lf 13153894438) (lf 139654554370230) (lf 139654554370230)) (lf 3228023)))) (node (node (node (node (lf 9740061028098951421956) (lf 3506557) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 31339638579237) (lf 783705504831881232) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 108860778528776) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827377979483) (lf 945864778902454310) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 114908697043081) (lf 117658213859356) (lf 114908697043081) (lf 114908697043081)) (node (lf 137451705696443) (lf 7527046288075924013086) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368537) (lf 7305793435686459179020) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 7748524331441874059332) (lf 3219847) (lf 3219847))) (node (node (lf 102265185861787) (lf 102266258800686) (lf 102265185861787) (lf 102265185861787)) (node (lf 1548473) (lf 10805641224) (lf 1548473) (lf 1548473)) (node (lf 1777825) (lf 84672461881366) (lf 1777825) (lf 1777825)) (lf 3326247)) (node (node (lf 57727649128485) (lf 117661435084876) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027432077) (lf 16778535034) (lf 14027432077) (lf 14027432077)) (node (lf 132507192107241) (lf 1098962979258777626) (lf 132507192107241) (lf 132507192107241)) (lf 3342675))) (node (node (node (lf 42334217707533) (lf 86871082516496) (lf 42334217707533) (lf 42334217707533)) (node (lf 65425170161715) (lf 7822176175558769311768) (lf 65425170161715) (lf 65425170161715)) (node (lf 134704738771141) (lf 8781532959386884407304) (lf 134704738771141) (lf 134704738771141)) (node (lf 139654890217690) (lf 15838576690) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1237015) (lf 86866250981406) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 963862685005971496) (lf 12685107381) (lf 12685107381)) (node (lf 14698569883) (lf 82472901722126) (lf 14698569883) (lf 14698569883)) (node (lf 3326217) (lf 9224471022924181962820) (lf 3326217) (lf 3326217))) (node (node (lf 14832345229) (lf 112162266251316) (lf 14832345229) (lf 14832345229)) (node (lf 46734143692805) (lf 945844441963970574) (lf 46734143692805) (lf 46734143692805)) (node (lf 16644907176) (lf 1071939182068547606) (lf 16644907176) (lf 16644907176)) (lf 3326259)) (node (node (lf 59926403915789) (lf 1144027563506122819) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 630578717978099720) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528305913909) (lf 129749620146212) (lf 66528305913909) (lf 66528305913909)) (lf 3473761))) (node (node (node (lf 25840603766799) (lf 139647641436176) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 8855401009271242670104) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 639588116256112652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664527037) (lf 134153707094086) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 117659959230615) (lf 94569274638376) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228309039) (lf 927837185985019950) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 1071934784022036494) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 9224471044914414518380) (lf 3326231) (lf 3326231))) (node (node (lf 855771900802187406) (lf 131953610063926) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1687751) (lf 311329) (lf 1687751) (lf 1687751)) (node (lf 138554573168844) (lf 1098960780235522070) (lf 138554573168844) (lf 138554573168844)) (lf 3547567)) (node (node (lf 131404458745999) (lf 136354072559706) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532684431) (lf 7231799291609604079624) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528440148023) (lf 1044942872669356068) (lf 66528440148023) (lf 66528440148023)) (lf 3375473))) (node (node (node (lf 113261375783055) (lf 136349643374616) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622825) (lf 963856087936204828) (lf 16711622825) (lf 16711622825)) (node (lf 1108003719927611542) (lf 9395552268) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310388927) (lf 137454926381166) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269787) (lf 98967589650476) (lf 1269787) (lf 1269787)) (node (lf 9371806279240076607646) (lf 1135039055815114824) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376054815) (lf 8560172033800502018062) (lf 6376054815) (lf 6376054815)) (lf 3359007)) (node (node (lf 1315079681179164676) (lf 13690830920) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 14631420108) (lf 14094180434) (lf 14631420108) (lf 14631420108)) (node (lf 140203907735759) (lf 1062934181702828058) (lf 140203907735759) (lf 140203907735759)) (lf 3391821)) (node (node (lf 11879702701) (lf 7895891089861657165840) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 1044909887320260616) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445145505848) (lf 15838576678) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p40935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12fc1c34b11897a18fa576c33506b617943b887fb8fb61fea1abc33506ad1c2e0c085251f1a1c2a408c6970d263f3c588862115d91fe62a08efe8f9715143248f1d0c663ce43e547d9866a3cb40c546a38ff21f6231ac6350d46204280ac18b0d4f001c353871ca027149400386a70f9d40460a880e08edb0cd41ad80070eda203c34e47cd8f9a1042807c7170311206e5cd832f063a0cac1928b6510363d3a578c15101011f463e8852495df15e42b88fce95b72bc456d855115dd40360b3826901d53fb607583790dd73fb4375500b8d1e07ec296859c81ef03dc05d50098806084405546ff85a2199a183c14d0dfe209436586f301160c1c099459b8d1e166a803c1f10b3140162e784e70cc9400e349827b0b96185a800c2bd0ca11446288850701863fd40a58fff9f761b827fec53700510e6619d83ed07313f0628a8fc1029d3fee245833b06ed3fe60b382af020a04c27fbc55d069d3fd624480c301cd04d60b5803d09b204d27f9c167057200ec09a4ef38d16134c2e08652821f001c779810e9fe310f420c4fbf8a2a3efc0734fef874a014a36ac6d51fdb1d7c3be4feb8fd21b4e3e186d29fd307f41fb808a9fcf11241a64fe58d261a444f84fc389b63f0c5a886529fc705a4136849501ce3f243004fe189b60af4329813116a3207c37dc7c30df51c265a88ba3051e2dc235ac6b50e113f7e295826b1fbb3cec2ce46af8d5e3f7237ac48d02ce09b407586f502613f763d184289fb70af426d8fd982ce04d27ebc26702ce125407347258fce1c927eac31301d21d5c372c8050dc93f4e3ab83128e5b1cb41894f819f020c4a7cdc1691f353f4637288050d9d1d1641287449f9f1a5c34889ea9f9b059c08184f91ed73dac0994fcb84da17f40758fc990121ba63e186e89f8f07c42ce4fc581ae03f27e1c2bd02693e562de8f948d671acc0b486e901d53f067dd87b89f7f1b9440287bc8da3107405c46b18d621b427dec7df1f77209437f4fb9838e15827dbc7370feb203c3fa4fb58d2a1a4c34885f10be6174c2268231043a10347d9cf0f042d1a9635280068e871d0c1134fb181da037a7d7c53903613eb62e98fab816a17427d4c3451f4f3e440bf4fa58d6a1b52774cee90a493e8e11487410dc53e8611d8f3c9037094c121881a8f8f1f1c29246f58dea206437147e58d621f927cfc8070ef31f9c3bc4f9d8eee20143f147298d6a1ca27cdc08f0d9e1abc37280ea9f333bbc3b54f9783fa0fdc2ce4f95856e194a7c9c801102f206440b4f918e221d9e3db876690371a444b247438e86201440d4f8f8d6a1baa3b0c5250ec23e3640687c69f1710443cdc0070f361f6c35246b7901a1ada7c4c71703153e1e348852294f314dc30d4a77840e06ba53aca7505620ab453b4a7594ea0aec53c4f85890e1a3413082df0bbe3e0e18985ff1f03200c3ab4f7f9ed604d27b3c5151ece10aa7bdc5151ef619ca7bec5151e863dee7b087b89ef305bc27185229eef0bcc7bac20103c1208e411882510293dce0b782c305d60cc27b8c3271edf0c5c0f04adf83fe07322dbc6970b6d2ab626e84df069d1d563aa83128af716442bd4aa1955a018c0308aa0955b2ab402f8ade9ec73d8c1894f6d8b120f82531c6890d1a298a785c6b50f892b5e344868d15ad1b5e78586d690071abc4014f6b8a2a1bd440c87ba8e5b1d5440c872c9ed305bc276804f02813d9e3dd87a190321e823e0c6b30f8214523c2c7c30f093d961898f431ec71d4c7b0c82510453d7e40786d68e8320643a04f5d84520c4c3a088190ea91e6608a87990ddb1fe43764e37851e38da7adc2071eb30b1c0e34f57858e08ba7aac277016d3d4e163820706613d4633e858c9e9f2dc45b6833096cb2d845b283309e9b0bac14e40fd82e203f20acc16d05de05627a5c6c90edd3d0615e8f408e331c64364c7f90d9119de34484fd0ced3d2621d8e568e8f20943a34f478cf217da7a2c6890a0219da7a1c6890ced3d0634584db062604d43aa8f3f90321bd279ec68f0b363cee18987e50fce1d6279cc7f910211ea641287a88f3b1f7c3c4c8250f111aa63ce85c70d521fc279bc717030d1f263e485249e6b0324799c71b0db71f6c36d4b098d2e1a4c3488b090ade2c1a59cc1d716711dce3db87728d431a840034f319df61c52779cef30dd93cbe076847c8e3f001c353c6a90d4d1ab6356871e9e5b1c7c1ad86ad0ee91a7e34f83350eda0d6a793c3371e4d1b1e40786c69e0b3c140c54f2b8ee61edc38e4f29866e1144793c35b08223c963b6880f0f2d3c8e0188f21868a1a6e3b0869b0d331a640034f1f8026060278ec5410a491c4e35687129e370e941a7440f866e103a78cceef0f293bb60038eed03013c5e3db879c8f9b1f342924f158a4a103c3e6c7cd1e271f6c3cd47178a4a1c5c40787c89e230cdc208821b1e1f1e743db873c9e1b075c0c54f0b901e1cda784c19303113bd62928ef504353c1e34a869106560c742f885f308e60942782c7170d3e1cdc10d4f039dc61cda780c24304353bfe3e685249dfb1cd477dc80d0e153be677b8ef50a493bde11282188d8320343604ef58f9a1cee3ed873a9de71fe43504ef188760d3a777c80d0ec13bb6385880d0d313bae292835b1dd31f24773c80f0ed91a8e3518ee58f961492771c80f0e2d102e19b840a9dc30fcc0fd852d0b35) (ReplayFast.packedGroup 6 0x43960e480509ed70af401e8f6aa1c7059c15c80451ed543860098344a1bf1ac43824f419e3210325b8c6950d26174420e8b811e822dc2863d0c704313cc6798818697372e6c5c750dd9dde0d0a86dd02906b53e3634b8691065e0c740f181e107ba161a796c325063a3e34796829c80e305140384f919f220602864c18d036e432286cc1d7030d435e019871ea1ab23d447d856f11c1434e49a856d125d434640b875aa19f3e5c7f58fe8a19b14e45c24fb98d261a5c2af83ab1f71432e1208ef4a193004c0be4b39865e0cac192831d16722d925cdcba30cda2e6a863cf0f081d43163868ee30311430e35381888d7f1afc3ba50c18fca20aa7dcc32f064a3ee285fc6cf217b1b9407546b38d660c4a85dc3ab070542e63c7882aa16f3e641ab50b58b0a1a1a859c2750c3142c60b587bb0f721ac4372808d061603aa857c0a9014e083401550ad82820b2405d50ab85f2057a854c4c10831429e17990a584e6094a851c2030159428678b8410a13f0ac4327909d902e1d5284dc2ef05391e463c8874ea133130420d50978b1a0fec2db5095857e0a72849c245043542462608644a11f0b1c0ff83308ef71dec189508d8c8a19042709066a1170f243ce859aa113108c2e3508787fe16da842c20b0b65420e0768026a1030dac5f8504f88aa413a83fc45106b141f61fd835ea0f73d8c33a5079889a0d8a83bc58b042201fa83ac40d20e711341b050718bf21742837c73b0d4941b620c841708c612d2835c64105ee1a1a834c6450c7e0b143345067859619a2832c2750c2d418e831805284af256c12ac257062e0952831c2cd039110e621c834ca0c3090c5ee505f88760d3282ec53d0a7209fc30b44b5896a148a82dc09300a1416611585d48d371a6c1a05057843a085a82ac3ff0b65414e1fd85b2a0a31cec10c5037848a40da827c24901a11b163628768a09b080c0f1504b8486179a824cf5f01a1411e3838312a08b1c1c3a74239848e08e43ae50438f1e1eea774cee906b141061128180a07f126430b503d894a104281dc7490ea940e6009800b181540de1128216a06b094c819c27301b940c61b48358a05f03b40154bef86ea2fba816c5fb0b8940ae14d900a9f9b3f3429250299e4a1032813c0cf0db61a92812c71f0e7a085a811c41d081940363f2859a85370a6414d500b8c8a190c33e865906610a6e14d8330a00f128405d48019002205c3275001842e17143df873487670ecc1a74ffb86d60d627fac45108aa34aa7f6c2cf0cd13ece7d9840c9fc70eec1af46578cae190a77ec2171dfa06027f0c0ed01713f7e3e0882c9f9b3c5c2064fcb881a3c641a24fc7842e1b5c0674fc38b321f943dd430782ce0c1a7dac4931fd93e560fd8fde9eff059c7bf4f5382ce3f0a7a0c3371f6929e63468fca9033133c7e646f589aa1bd2407c1671fc120360b38f40900b123c80647ef8d1e401a3f6c68d1fc51f9e1f68ffa8fb705a47fa439989a20e623e9c68b20011f3e3468f948f871a3c7e347b78d2a29e23dac2771ea51d7e1388250868b0ccc1a246018d1a18022ffc68d0bfd04ce0b381328263059c098412d82ce04b2097c167025d19ce34486728ceb1a2433a46718d1219c2043c16b010d02260b5808886870ccc1a1434186660d022fec68d0bf91936345864c86ab0cd41aa4359866a0d62047c16b011d022e0b5808a8b2f1a3c2cb45958d1e16522cec68f0b3903ae0b480ea81cb05a407240e782d2039a074c16901d1193e345864e8ca71a2c329464b8d16192a328c68b0ca1166634785988e631d7c39846fd8ebe1bf23c8c7c30f691dee3e187908ea31f0c3bd47078f861c1a003c751000d1cfe3a8873e8dbf1d4436f46c58ea21b1235fc7510d7d1bc63db86f08dbb1edc36e46c38f6e1b0a35ec7b70d791e3e3f3878e8f071f9c3c1472f8fce1cba3d6c8050f591e8e40287a28eef20143bb47b190321ec23bfc8190efd1d2640c87488f8b1f6c3f746ef8fb61bba35cc80f0d711efe40687ec8f7b20343e945258f9e149228ac7c50a291eee3df85148f731ef428a475b8f7614523acc7b90a290c4e3ad83128d571d6418940078d56001a34ec69d000d103619b840c88230cdc208414b82ca052a0a6c165029905260b28148811b05ac046435b866a0d6a0a7c165029d40261f9900aa00b1a4c80246ff8d261bfa56fc2c115bd3bce15b8ef29fd305ac7f44ff9899e3fe27cbc68f1f2d3da613b8a76961309dc7ab4aef95de2c22056c1730159029e0b980a6814b05cc05240ab82e602aa054c173015105060b7814082c305b40b0415d82da05722dac6970b6916ce34b85b28b631a5c2d84ee18d1e3b82334c6930cd1186e34a861a8d0f1a4434346198d2a186230bc6950c2d185634a861482b705b40ad415f82da057a342c6910d091a0e34886828d031a4434046678d26199a332c6930cc9198e34986628cc31a4c3304f0b82e640223abc2cd1ed11c8e0d383130eae2014391475d86261454785875ca04304dc09247538ea60c4a80fc3130ebe1d7280ec15100f9406e1ef8362a033024402a482582a2049a0f3c1d71bf107960f2831903cd1cce41287329dd70efc7754f89866a151480c8f8906b540662a283351dd1405e2a2866d0c693e265778f889f1b1a4c34886409e5b1a4c34884c30c7d05ee112817a8f5f1e3c3f387ae9e3b)) (q (ReplayFast.packedGroup 6 0x6d419381b2a2c712548b147d389b61f4a3dbc27f0f6d1d7e179875ea3470bd48d1519d893a4672901c2fd0d05480617e816096730a0459c4f8989323e225bdc40316f545061789140970313ac5c046ff89de1bfa8ffc389070541fe211907f08a240a28fec3fd015147ee1d1834aa3f3167c29d51f786d243da8fac3bf03ae1f628f9c319064e09428f8c4d1072d47be1fb808b1fd647128f6c319038d47ae24885290bfd47a60ff81e0a3cf07c42cd51e58556096c35551e38ae2166a8f0c2e7091203142f0818323bf03a412587450dc1477613685fea3b70ab40fa901ea3b3040c45c51d781d610ac3d086e2a3ab1b9407451d388ea0d8285fd0bf01193f5624a826d1fa947462bf8684a39f136c32951cd8dca039a7eec1fd07ee3f72354c2250d5210328e5c59f0b1147261ee8386a38f17743ec51c583fa16628e1cb5102653f0e0fe83f71f85470633685e6a3630eac1c2412382da05bc09191b116994416882808ea37f180c29c4f8384da12547c151bd8df63fe28ddd109062546e63ad8f3f026146c68d891b9021604140b6816f111146e60b688b902de46c40818894a233141488c4801900218028dbc6e901cd46c68d88972a36709a48d951b182da46c48dac101119946ce00b81f90d6546c60b788a0a35f1ee48d6c7ad08bd46ae35886aaa08f030412f9047029d46a6003877506ad3ba6272915f0661195e26f865696cf09040644b25866a0da47744b1996ce2c940c98b1896cf06440d18b66a34f04648d2c4e30281468e06c815ca343121427d8514a33f00ac055519d84f6173430d519b841202b28ccc033000d465e1d183848a97152c2e35195859e07fc0e35193870a0fe41c35191873a3e328c7c6550c8546361fd85b4a25f0034897518b839624228c4c3f91022106c8328418a30f10b41a651158a821f1a772c43108ce1052351c333222915ee77286a30af53c5619b8f14a30b0b6c14b904502992ad60b9816f156a0df4029917f156a05cc0b6832d06360f748c1469f8d3e1e5a8c1c1e300f5439633c8586956b460c0b9816f06460cb485d90e4946b05b40b88a35018a2ad28c1c17302da01f48bfd17f165d4606324831ca2ff00bc59a517d82e605b41ed807ca2f7180c2e951798262052c7dd86f2a2ef039c8bac6e51fa545ce28282e9029945c615e864ea1bb04cc882808aa0df41bc10d41cfa1ba1daa0e5c1cb0642073a8b7c3bf06d20d5a8b6c1fd07ee166a8b5c2f90b021a1a8b4c26d092a03a47e8808ca2cf017c172814ea2cb0fc426887b8a2c709b42fe5161895a103a8afc49706c13c662068f190685457617b85ef0d0d40161659004a2b70f6c1c15139a2720d2c272834ca2b341f42da51578b6a45562018028a2a70f741c15151874a0d2a8a7c3fd07054536229840ca29704dc08f514985fa057a8a3c4e10ccd45162de8d5ea2870da41a051418c7a1a0a85ac2fb216944fe17b8682a27b161c2c6913b840a16da89cd065069944de1398250a26b1ae43b18342a2670e0c2b0839d0b693a1e747836b1d0d44c62f985f70932186a897c36b068144b613b80baa2570da41a15129897a106a893c4970175449617a80d902c1448e10382c1054d447e88f8344a24300d40e3511f9e32103a866c4531e4d430e0b7817101711f561fd8583040a16d2299c3690a660d5c3b987d4a11f0ffc2da506d81a20d6c36f8774a0cb125c198502b8cf217c2805c23101bd3f9625e83849f9f09048614fb98b0e01dc2c44f898bda41927bcc551171d3dce24c86189e5b125c209847a9e0f11cc20b4ba385ae096c3aa4b9b89b601142aa813316a219425cac2670b7a17f25c7c1f70b312e2601e812e970b0bdc2f7868297030b3c2ae866696f708440564b71827a02da59cc4a10c352bbe25e841893c70ed41a5481b8b3e206c4bdc2fb0b0d206e2cf858a9023137c27284188f97356c2118d56830b061484747b5830a40aa384c18520151a5e0c2906c896b061425a429b830a0a6a34ac1851ef11a4e0c287b48a4706147b94331830a148a153c18506610a961528315054d061679681848d230e24197c3bb07050cae017871e830b3ee40c28b88864b1d9c3f8431d8b8e103c78b87f0830b061434b8691171d06165d18185063a187c7e785910d2e1a54866431d974615a434a8691065e0cac192831d1fca2e6c2f885f3089a08c43498aef16ca2ce41ed8f8916f51a4e2b486970d2a1a4c197831d03c62b942c890cc830b15a45d186950d220c9418e829f103619247f28b9b0be217cc3e5870912f611345d185430fa214943568f17030a204425f8411170106161188fe50d2e1a54197832b064a0c742c8856f170a14ec0c6818516c925ee349833713c612fc5c047cb8c921a4c4bd87ca903715a45b88b9b10352dc65ca8f0716e144760098fa70685446e47c88f50aa2237a7bdc50505d23dea88cc2e90ce9445e2118fcaa22b1d841a251139ec219d2888c4c10241443e31f811d0c8144360488026a217207c884c6fb0261441e0998fe9220b1ac437c510384da12542ff91018b3643fe3f28806a1fb166c7f5808ca1f70ac43ae50f98482085a038c03300e11b5636a8378a1ef004c1a050f59dfe43ce39d8216a1e33bec0c050ef826e02f2876c4550f993e3625f8384971f3e342c48b8ea1d70e941c150e9887a105a873c0191f35) (q (ReplayFast.packedGroup 6 0x3e2c36d873b01a2042c84950ed848a404c77a810d21d94c8e2a29322a6231954988918ea68b19542eb534384863c327c7c26d1f1d4d060c68188a67f0434809533d9c0e1514700533b851e39aa99cc38502460e9c1985337892a29e299ac28f1cf1482e1e68331074e12ec1c250c78f521182862c423218d0a8618d851b06460a84905417da18a05f2999c20924d93e067c085fca66334d41228e04a65f086410b828f1aaa09047034d87848a361a996c241048a389a972d2e5209d428625290a0a64b00cc0a293250d491e462588791052d4cae10e9316a65312b414781158066051408a86a4a64f180c8df853f041e414a7c7c0eb1f1e20ba95fc011257d1d76210841f0eb94c9636d80d0a6473bfc3fd91c0a64311547879092a63f0f64937531d9e86053c98dc6b5105d4c66252838907014c5e30185d49e47004479153158c0617c2989c2f704a14b8e2fa92e30be14c4631f930f85e21a1a986c27b1ee5361e69182411b0d4c2e1478dd4a613090480a46a783261a9a983c2fb0b0a1a12791c3331e454c161209024a5f30274153506f848241ba7cfc5ff1f3e0de286cc01325f10ede1d783b68d4f1a9c86c530387aa0cc2980c4c323611bc6378821aa5ff0c640e452fd89860e1297dc02f20254be61999012a5ef193c5a88fdaa5eb4bc425c9272a5e71a142f941158dde0452978d20d07094bbe0f0858aa5db0bcc0f04799828a1e642075207a40e0d1283ac79f20e94bae8709207a40e103a974c2411e194b9e1478e62a5cb042420852e385ee1a12970c46906c14b7e1ed835ea5bb08441078028a5b70bbc0ae511788a6445a96cc789078d4b5e6aa8d4f1e8e354a96ac37b0eee1e02969c0d10216086a7e4d1c51f9203a2968c0c702294b3e1b4927c8ec30cd43b052cd8cf21912965c42322993c8e1c88f22a59300c40035281866a4a02792d27d1e4a4532814c453084640a493e51fd841a47f2963c20b0b6d4b167c78820a5873b84960c1a70e521faa895c42322554afe018871ea57b37fc95dc1bf18fd4ae687c8f039e064aa2363c6c700d91bc608a86f10e794ade1dd906ca56b038c06452b38a82404a958c4c3070d1d863b09142a16f0dac85b52af8066404a86bc33521ad4a7694e8e4ca553064c9545049a0921cda956c33523314aae33c8588a55309040c44f419e824382953c0cb01a2097c07552a58eea1e7c81e52a388da40aa94bc453252e49f22a5c423044a152a85bd0b7225d4a861b48bfea53f09dc0d84db99bb206746dc4535834614d294ec5411c9d4a6e10381c8a47f108c91f4f118f2e3c447af9299820e034294bcf2508214a562a090f49f8f15047e348138e7e204a949c36b084649fa948c36b06ad4a3e1b490b723ed4a361b59224a517080c1535289895a151478a52878a823972942c45306b51a7e229869f22994a0e17c815ca44f0e1c1c184a50712447a875d0eb074a0eec9138384a5031e6c8a6527f86863e6493ec45306b149ee28b8478a4f30a9c28f8478876f0edc1985277a4361e5293ac137017149ce906833124e30f341c14325864a1712937c3870706137c262526d858e0722935c22f24d30b2405c526784f2126c07e526582de05cc0285245857e08ba90dc0132489486609f80b88a93004c2a4454b8026486c90c854a9e1f3c3c206511d86d64472931c3330f9949861d7809f00a9497e09f8056a4bb1dd41ac525b85d60a9a906c39f241949669098ce2a4af0c5c0b04ae9820e331a553d19306612a9617c858c948f0d4c6604a4595d22a940618a44946728cc55380c1148d49562d185869467031c0628a32a4a70be40b0525182e2494268bccf9044a345a928c16f016d493e10180aaa49b118c1b0405985820162879c17f21e61c3a925c2fb0d09492635a880aa48f138433041c5838a070c15347c58f8a1712917c497245d491677d8eef0f7e05fc1a1852f0b89490e24d802aa48319e42f9523f844a004c20686a90f2a3bec77781810aaa438291ecfc901d548ee23583608e5b1cb40e0523989ba13941c25237893a1852910c431082d102e910840aa46b0f641af523381da2f2a918c0e3017548be24d80baa45b0f3c1cf8382a4571dac1ac522981f202ea913c4a51e4d40f61ad83bb207a0e1a912d0b70685488e1a18f9906b148863ca8eef21c141fe1b4907ea43f12f47f29189070d48767af80cea1f3089487c453582fe16fc29a4fc7848243d22e3c0e31f8d152690d85490a970d143b487650e261f142a581808a9315342a48181242e171a90dc01306663bfc3e886a30f8a1c4c2e3855503014866009854d0a92060484492178f8a1c3a90ac6090be1484e1128cf0a4230e24870520f851e12b4788520d87520cc2905c4c50245431e112828f095a431a904c20503c1481e252920587120e12823c169208d15ee2a0857a9f9b0cdc7e6469b86661a6a8ebc48f23ad3f560b48fd49fbb05ac7ee4fc382d63f0a7c1c1691f0546ce0b591b29ef705947bd50e389b2438a7dac1691f693e563468f94a3cb0b5c8f251e184ba47828edc16b23b546861f391a0a2cb05ac8b246a380261a8a5d1c2ab17451c2609187089ea70af47a94fa986663ea253cc16914f147be0fe91eea3c707c48f151dd866a001a5c4c4d917112e6e15d8b9a901f1a2c40751c5892a47728b8c3f7238906d626d91708367) (ReplayFast.packedGroup 6 0x15dc20e84210caa01b446b85d70c9608744108eed042e086411a91da90271da438a92e110251c9e07f80bf25be056c2b983330f32388c393803300622cd462e92f508d218148af85f10bea4c4c2ea47279f9e1c7c0c9871d19d64ba491a8e6e8e2b37e42b9833304821c9c72c92a903261c7438a8fcf0dba3c5c77d8107021a0324207817f01c6107410e80ba8ed315cc19987691e06381c19985731e0603fc203932921963352781c0ff080e3c0c73a81931f9e00cc8658cf49e0709041479329241e086c2268737267e3b8c9548cea8ed315cc731828f1bf21c9e120821b1e063962319c4a5022115ce29386330e421c9c3b4800d00260d4405f8dc326ba49f49b7857306ce3c923b4c7270a4e18cc39083331f1e3812390c3330e420422393c5270c661da439080131b6d1c86006801308a609049b1871d0e7a062c0c4821b042e07b4143826303521c9c39086e90e8208a496590290f2e0d9c90e4769866618cc0848f1108a64064603836b24fe107498b821d1b6e41043ba879f0ed20d54208834107764c62820c6030e2605fc0c6853ea0330ccc3198f11208204240188c7f006633545af8b6308a6149c00a8db72032107498b821d254a1b7c389873f02fe0604827821903e608d411e82870e45410630184530e3e4a047c5873d083a12949af9317043a498c10b8655046217cc1c38679264d40660488453229a3f2c3ca83891df6406486480288213114c12081090482114c3528f8b209241ba788c63308a64104788842325964a4c94087970f3e424c60350a1843a48c2820d0410c65424e7af873f0482413a820d0931e22114c21192cb222e4a043cb87950f3e0e240198f5f1df61cfc827824118fe335480c81b7208236da827d29904353c4670184530482413c084cf11094a042495b8386a09f47748275093a592413e3ba879f08a640f2319c633209e42840098fc6a09f18cc19990c522c240dc22a8245264a4b7c66a503788aa40dc9a3873d2126413c0868f5f0f2e10428b0c0bf04aa381412080ff017e4b7c0ad8cf3028a22da862c633214302fc12a840708fe398422a824512b51e662118798a0f3004c6e3504fa09e041c9a35057a0ae4c5a384c26f04a118ce384863297271e7c3b492068e131c2407f80bf25c24b7c0ad881320f248d45c95079a5be4b840099079083a4c5c9af821d0caa004c19990a119aa2d846ff803325ea4aec77650a18666090410b873d0e3e4afc0198c5d166a4bd283cc33320ea466459a92f525923172409c8131f8f48d407f80bf25be056c5c9c1e51b9e36dc5c98cca902703fc05f92df02b6204c2118e23a46a079473d8e0319e22e4e0a281d71165204e009833320ea1cfc8cc881321f23352409cb9325ea4b2464a470981fe02fc20388130c06388c33c902b0be647cc83c86030cf217cc118902b089a4c5c9af821d059609bc10b8f4d0e12428439e4e239b8e204c1998e23083a4c5c9af821d0caa3bd672e8df91f8e396a711c013102602fc20383331c4639746fc8e5b0482150477a4e238c0619549af917b043a388c11885f520f3125c23c4e238026085c77e873d036e1d9c90885669b7b1e7c3b492ea9027397c2118df91b8e1e6687c873d0ece3c5c97546338c66204c91a8e628c67204c14784ad01fe101c3cc931f054a25cc6de863326be4dfc9ad4dbd89ba13123cccdbd080e03fc86587990846388c1208e029c470f6483c920e8f330a3c8b087990f3e1cfc10d824119a936f61478dbd0482086c39e8f1726e645826decdbd218a388a409c8131cfe204c14784ad01fe101c944841d08460a9473d935f0c66150c73b897326ff19742625289851e45843cf873f043609047004799851e12b4019879890274a2420e8423102603fc20383331cc63a0c98b821d219633d4019926300263752931c0bf0d4a1cec99750cb87b649ba409d0cb251118ce98b935f043a191c10c88130c65432e199828f0a8a432c20e80bf24c611349bf93838c064c5c2fa85f1262709bc989537f88460d8471152638a8a12b4931533f87b60d8a944d28926fd3bd678a933f1de94a26944844d06c2398a9c0c1890d5a41d29bfc40d1e2e0ccc2928545081a1e5c7718e071baa4ba47a0838919ea456c731537d87123f2a9bdc6550acd4de62cf8538a6ef19542b053519dc64d440c353218302191c990537586320a7278cc0131e3143c60db90f0a64306dc2b3521d81d6487291ed23d0c0149f62298333048a3e3c19f9363252e49f439e87712126412636d810b01a13e3e2298245268e3c4408681092092424a788c4531e2210422f3c0f90661073e1b481cf259d15ce34f914d0f2e1fd47af84532642091414585e70bca033c2b985011f1e19d27dbc5d70ba208742fc82171f6e17929b9c4231cbd4dc63a382969f473e8c075536f866614943b9845106b20cfc7e6536d892e17d29b5c16502d203229b4c3ff26c94d9e29f9365841e16ca9b1c7731e2e49f419f914ca6c33eec0a752c986660044964535f8c0617429aecff5048a483a9adc5431cb54d6673185451cb94d5e32a855ea06f40dc38f462d8cda18b29aac3db19d94d4e18c8686a6a3063429e534f8756159a95fc333257d40de22a9036a69b09c412952e585fa1a1a81bc6dd1e2e4b92787c45508463c3c81b534b8056009c9a4c20d03614d1e22a82450d4a)))) (q (q (ReplayFast.packedGroup 6 0x119470241a99c9e075c6fb419b925e23f42a889328333075c720417d82fa004c008824103b2066422992a50dbe1cfc067821701c6087463b8f031af906660be8013033248d46e3419982fa004c6e381d902fa0044009833325be31dc6be8dcf0e2a39620bec1a902fa0da496792970ed612947778572832f108c5c9417d866606a4120817d260a001c352906f1f9e4c2415586db0326065c0cd82d926d62d643aa8b930e82108c114417d835209040ec8199246a371c6c68b7903264aa40be90f30e3a1ab410e87671b7a10748778c8d005e00e40df8ce70682396c1ee8375070e0e0c60f84bb073a48a419841998352066495c8423244e2e4c38a83db1b8d066619981a9048207640cc8dc71b1a397c954871b1dc61cec3e4821b26b24a1c14284c3231e396a0ccc333035207640ed92df0e4a1f4411a8d7d1996066434f4235866606a43e885410a8a1f5c3cf824103b2064c954817d1b7a43cc38e871b0566107420f821f0dba1cec10d8727046a13fc16d8455230a0a5c017874b0e9a200c39785fd0382164c29847258d5a4aa438a41db835209040ec8dcf1b2a064c95490f30d5a08746de841d21de076a11ac2350842103234fc02f18ed08d6068841105b613e43c841db99264b7c0178cee835308d40d4845306661a7c2b48725254a090436f86ad0e7e001c06780d126d6062c0c4821704d20b9403281ed0442076c3998b370ea51c9634f845307ba0e1c1c184a50712388a0d4c4530482076495286df0d5a1cfc06780d126d6062c0c48217043609a40a182e503da0a141558b591afa1aac0938725094a06a41b592968e2b1ab438a469f88a609041998f11254a1b7c35680d10316050c0e8808107762c7c34f4f119e22114c12092a50dbe1ab400380d1031601946774f1188a64a947e38f11083a3f327e3c45304821ab4788818b083a15dc34f4fc385c2411a7d4c3350e3d3e2e19b8f8a9f1f1a3c7e14f7b8d1e3f727aec33523513d4e3448f7a9e4b1a2c7a94eed80263ea212bc3e923c508d611a8dc703b20ccc12b4e598fa206662a085451b9a4c046ea4195833206547ae4257848202fc6be8b57246a373c96f8ccb03ca075c48e930904aa00bc9708ef518ed08d611a8257246a4b7c0c8801503ca39646758e6f0366075c4704e59832209047768e59083a4e0272cc241032243cc112821d20e63962787c6950179396696f81d9017e101c788879f082212941c283611f1e3f1c0178cf084af076411a8241032243cc12b8225043a005405f8d8d1cb2339c72f8eed005e32348778137088602dc07e827d0c2214fa12bc241046a06448798225002a02fc72c8e5f04ae113422a8e610c0617d429f91f31e0b09c40d74eed86663f3a711c4111f961e7c58fc41d1e211e6622183308b8f09e41174235846a36dc11a8e2303b2371c1208d7d19960d8491a844d03ca1c546e7871d03ae3c5c782891d08220a1489284a5024d08d671185c720e61e640ec80bf080e0ccc6c18dfd16c2335491a8e01046a31fc77a92e122be4cc470293231e1e381c2618b1e846b37f41b08b5f16c602fc2038333005e001c34c871f20ea3bec39e841d0846380c7e3821d1dda085c0bf81b9037a08d411e87228f3341cc3cc4ef5a5e212ec93947999e4a090477a841d0f3209040ec840706663c443cf8411094a0e1c1ec8b1f191e39bc8d887d10a8239b258fc361070a02fc7c7821d042e1cdc39a8f5f1df6033c0bf80e3031a14fc0158499177a2c7c9784f8f9f1e3f1c8778c949f8f4c5c2ea860f08f53e3e6cb8b4d18de1754307920c9e4b41cc3cc824103b20ccc77a841d006a3c94017917f19e2331c91a8cef1e221e7c3e884110a8215142528cf5246a0d7c9aa920b25c24c42788c2410dbe1cfc390c0cf2142085a2e3cdf90e4202fc12087990b8e113422a8f111b7a107472c8e5f27063982788c1d9017e1cfc10b821d1b1a39646468e5f1e2239822e3c24103b23bd420e85c69e4b090479245c784823634646813721de02e410e85c68e4337e41998e5919ce00bc003871f1b7a1cf420e872108aa0904673802f1e4b4c1485090269e23180c2f885f505ee09441398f03826e02da77acdbd1e323d0436f873f07da033c10b82651f69095e96f8dc71bf21e6412b8e5e9c474b7c05f8e591b8e37e43cc8e5f04ae113422a8e610c0617c42fa82f704a209c429f4257a5be37e412080bf080e388c23f82569c4737e412081d91b1a0ccc7118f03083a4d7c98b821d1dea43d432a93589e073d047e6838925fa4d62711c3dd070e0e0c252838908223d043cf841d0e7e415a390c3331b8e37e473090f91b7a4c1472f841d265515ce902914283b30764229857306d24b3c94b8771094a1b6c39d8387070a0eec1c4928f1b6e0904969457383b215cc3908dfc83b307640098fc720f20762409c2c105391da632a863e8e4f087410a872683b307643b488131e22388c7814f11a46a0f6c1998f03006238147008c7f21da150485d8dfe9e070ccc9a38e04902737e43b4c1d90ae60ccc81b8e611ce6374c19981931f9e00cc96f8cf28e4f4ad405d417d832605f238acccb25d2373a0ecc1d91f8e371c0ecc7690e2a4b7c393923510260764711c03319a9076607f80bf25be056c2dc81e50c3a0ccc5b18cd51c0205148cc92b30e3e1a8480988b31b7a37fc39e86c903b2) (ReplayFast.packedGroup 6 0x164e7f880368ae70a1432386250c86381a2a4c4231e3114d626e8330868731fc6db8dff039606fc487432598fe072c6ff81bf12222434204890e846b2d841984037806e36dc7018df5044a2d8429a8dfd046a24f41928c070a920d844a28df906d637dc1a6834b083a13941a18dfb08a6114469a8e050ae63e1c2fb85f1046217e48004573869a127c24e853f01be14e41078f048a9308d401b8df51b6e380c1128b610a9237e489c8df70ae6250c2118dfb0832118c787457396c200dc24b9239066115266db8325180e37d47018225046a24f401b8b6106d636f2192c03716c20c946fb9139064a37dc1a6834b09ca107411a80371b6e380c6fa822516c20d844a28df9068637ec22984511a6a381458f8231042e1cd43df85c50bf21e421a1d18706610c9611a80371b6e380c6fa822516c2004c1928943068625142a48dfb08361374198849f10d600ac0c690f30462031458f8d348a930d0c1b08df9046a37d46db8e03044a251400984531a6a3ec40768231086f00ac0c690f2868737d46db8e03044a08d4192894300260ce42268497068637ec225923f081a139c2728dff0f2a43c42b34343846a0c946fa8db71c0608944a18497006e2d8421b8330864b37d46db8e03044a08d449e803716c21074211833b1bf624fc05d88110bcd08d629a8dfd006e36dc7018df5044a2d843eb822f062a0b1c16582351bf20d8489c8df706660c9458480ed01f202cc1288343084637ec23784190d2e41749988573267a43d21a1cdf51b6e004c226822512b215249988dff08de159c9be8dfa864b2d8401b82351bf20d8489c8df7089a14d46fe87d7045e0c8470181af0a7e126430b846f0b2637ea11ac5351bfa1f5c11783211b6e380c6fa8225046a06bc29f85f9064a37dc1a6841d016610ec2e28dfb0fe21fcc78b873f229a103410b8d35089a402a192c5351bfa1f5c11a822f064206bc29f85f91b6e301c00582c91c0637d4112836b0e9a02e420e832506851f5e13b827b0a7d1d3629a8dfd1c0609e4059822f130a0c8421181af1bf614fc20b84990c2e3c1c93342358a6a37f401b8db71c0637d41128b610e9a37dc0098b0901da03e405987d71df61efc0bf818d0a7e17e42e284231bf608d420c4b098a6a37f46fa8db71c060894015818d161206b411782c9059602e420e8eed0712015c2b38c7f072237fa3a6cdb71bea08941a6841d016610ec0158dfb031a388c0bf87110e1e3c5c39d840d089a1d32711cdb7001e454463f47d79bea34d401b8db71c0608945b087350f2a4b2c6fd8419096a0cc499784b71b0514d6701853506be37e43eb834d1bee0da44c284231bf6105c226922b1b6e14d41af8df90fae0d346fb8eef23fe47da3ebc53506be37e43a58527006e37d46db8e03044a2d843eb893d0e160da46ded1391bed1d2e2938db70366301c1b881a311d11c2e49e894106a6251229ac0371b6e380c6fa822516c214d43a58df7069a0d2c20e84e50e161efc2e2902d0bf238143c8c5f108823e1a385c74b1bee0d3429a870b1bf20eec2938df51b6e380c11287350f220dc460387d70e9a251258fc0df093e0cc23a6cdf51b6e089421d8dfb08a6085c3a68d348faf02cc3e2c0270056083494f474b8a6a1c2c6fc83bb1c060da43a587918ed60d5a3a6c2311f611d2e6db80131bea0894777921b2256107420b8dfa8a6b1c2c6fc8335077600dc6db8e031bea08945b0844d227237dc0098369127a0d543b58ee71df63bbc3de921b0f9205fc0c091f70a6a06340db854d0712301c0158dff04f2159c399c2cb045d1c2e01b8e0316c237d46db8361089a1ccc6fd870b1bee0d34774834a8e67149c7018df508e211bc12a93311c0a17ec231861512c11c2e112842324ee103201bc0371bfa380c3998df51b6e08941ce834b070637dc1fd83cd079e0f4419980130ac637e470081e5036e0da4491870b0ad62632399c51d16c236dc6ff872f07060d7c906839b1bf231fc0e58df7037e0da4482472f87f20fec1e683cf069637e47008df70b220da44c64727837e241201bc0370a3a1b7482e40378e4e0e2401b853907f60e0a2e1d2170b8500de3938389070636dc3938389069637dc009860b0bf2380c3978df91bea08941fe83fb0a7a063401b817f127a1c3c19d87c48e5f0d84237834b089a37ec2c98df68e4f1c94305872f1bf20d7c1fc83fb0e4d1cbe70187250c1637d46db82250dba1c9c20083f90a7a00dc49e894912820d4c4a285e9129e161c2b68e00806f063419a8db71c0637d41128b09045e0b2416580510ac231fc6ff800f037e05fc44688431df600dc34c47279bea36dc7018225127e268c11782c70596158c48489a70aa237fa392c6dd0a711c567d383408dbb0fec34fc3ff0705164e6fa8db7044a004c211923f20ea3f2c3548dff0e260e24990457396c2169411ac4b30661076e6db8df5066638042a085250ee6152c701854700260efc8b7901306b60d5c6fe802f08a231fc7029327244e38046db80130666107419d81db1bf608d41b08df906d60efc60387d10a4a46643b98d83250a04dc7f08d34846b38041998b61089a08d46c181370172126c77a8eeb1bf108d6226805b06662d846fa81d91a6a1f34252838523260e1c906846b07c1076e1998b611bea487c20b84191c0e129425f82a51b060a3c4b59017241a)) (q (ReplayFast.packedGroup 6 0x381a3a5c73901da1d2a39cc2350172138c05d8593006e2d8419883611bf21d342e5879107060ffc20087388f230fec1fe87398a72009c39c474d96c2164c11a80b909c61d341984765934e462c3b0c55113451d3601b85d106c237e420b8dfb1fce37dc3a680270ebb10048a7474d806e301c3a5836b1bfa262430184511c091ce63a58dfc8b271ce424080370b7237d42c9841708c61194233849b1bf209549988fe710da254c4b08df704da0da41b5923c8b271ce40ed8235094a00dc6db8dfb0b26113424d84111fce1e546fb8efb002605fc0c6853f005637f40d18c068b2737ec01b863104561ce42e88517046a164c2f885f50c6e0bdc262825101e202e408c80dc8b271b7c07885928e7300dc24c86050c46105c3a64631a00e17520edc037043a076c3188443200d076e6db87391bee004c19981db046a12945b0875d097e12ec6fd83310ec21074913840f079e3c4c99e8efe8ec308d43ae8b6109760cc46db87391bee004c19981db043a00dc2eb80bd21de1bfc63f839d07060f3c1e8933d25f633523aec7391bee076c7038df5043a08d401b8b611b060a9414789690eba175c05e896f09c21bfc19d8331073a25aa3aec4dd087a13123a6c6df1bf51ce60ed821d006e11242eb80bd069e0e8c37f41db8686076c317c34d1bed076e01b821d0686175c32a8dff0baa02ec2508659046a138405e8b610c5e469490f8dfb06622d84916839f25ea0e0c6fc83d103b63352317c4c304690d0e11a84a5006e2d846db841d09ba112421e84431bee37ec009840f223e1e7c1c4862f1bfe19542af8343244d18be1c48db700262d841c891ff18fe4bf497a83311b0637e41e892ad19a908d611a8384887f36dc0db80570ace4af21b9c13f09e10d0e1fd8330846b0dcc20d8dfb06861b7c1c480370c5e08d4307843f01be03cc07a87098a7e1a5e29c8325841e06ba11ad193064a08d2317d19306e6106c6fd83430dbe0c941c4803716c237f43178331087e037c07983610e9637e221fc631006e37d411882170e7a1d9c21f85d504de094c07882f501b910fe01b8db7083a10fc3c8462f8662188e30984a10b27037c06e83d985ea094a1a1c32506e600dc5b083430e9a17c21a1c32516c215cc3118df506e6106c6fd8337006e18142fa823105ee18c410b87370e763b9c34b868507b20dcc01b86050bea0bdc20d8dfb066e37d431182310c62085c39d86970d0a381c1a185930c5e1bfa318c037043a110c2ea462f86e6106c6fd83371b6e1cf41c383dd232e0eac66a8df718fe004c195434386e600dc30285f50462188c33583431bea106c6fd8337071236dc10d873d0e721cec3b38f390d2e381c31786310a8610246ff90e1232e37da34bc0370caa19e46ff87f91c01188e1a1832506e6106c6fd803716c227644f08409139a1e644ec83f906c2265431189ba8ae7464c7c34343864a0dcc01b8b611bea191c1a182850ae6190c4e98e070b260a3c3108d8313ca049c9018fad0c0a0cc41fc8361131626c4311c3531bf10d0e323832506e6106c6fd8389006e2d846db834312e2190c4b984091c0e12b430f862312de360c4be9193070e049c90182fd1f0e1a142bf843f22be46fc6fb8df91bfa004c3b043438c8e1a5c703863f05e21c2432386971c0e1d9431f82f1064a0dcc20d8dfb006e1f441a1825304de09d42e9434385e200dc06f875d1c0a2d842508281066218641ff840106c214f46fc912308a2158402883428fa3191c34b8e070c7e0c941b98389006e2d843e8874d0be91f4601b8df51b6e08c42f5821b0ba21cf420e876708921e468708df68ecb18fc1788373006e0b0c14e81170e120374070827304a617ac3aec5d301661742384c373083637ec01b86df0eba174c38485f48ebb0c9401b8b610e9b181455346df9a6a37d4702825526621b7a34bc373083637ec6fa861d054a1a5c09082c3053e0bc417585f701c238149988d350dbf11544ad46978c3a0c9401b8b6105de0a7c15f82c10bae174c24e86971bfe1d342b04697883a00dc34b84491bed1a5e2a183890d4636da2f3c2a5053e0bbc09045939bea0a1414781251b050c96272851706e6106c6fd8b611b6e0e9c906832486e700dc5b08df51b6e0dcc28b84e509d6175c10e83a1074e48346fb8dff18fe072c00981bf0302244448b870f0ae641421b9c44d071200dc5b08db70b2637ec1b9821d1fce37dc7a0841d0baa12645534373806e0dcc20fcfe71bed0dce6fa85931bf60cdc22680371b6e004c1b987750f3e1f44208841f02fe1c3c39d8219050a18ac703918f1bfe150470083d9870e0f641dd835b1bf1107e5b0818d083e301c015802901f21004198441f831a00dc5b08db7034637f429f853d0c1e1d321b9c3890b2637ec6fa844d1b6e3d0420f801316be2d8c36f87130e7e06040bf8219042e07cc14282ad05ae097418987550dd21bec3a485e706e61a5c69a81d91b06049c0a192a7003a032a34bc18d071236dc34b875d034640bc603475d831a2d846fe853d0e9b0ffc19846979b6e11ac24c8df90a7e47dc6fe437396c62d7c16b8fd310061d4c3a287550e920a1420f8df5066e00dc2dc87630eca1d9c3fa8f130a4a10443158e07052e19140ec84ab0cd6092c3ae85e306e618022f3c337127a262c1a08ff90ece225c29280af0c5621c414b81d901cd) (q (ReplayFast.packedGroup 6 0x14342b6859b218219d20d3c1a70e52202a412c2cd038d1fd6179928a887f08240e34411809610fa1dacf930c01092e201824a819b10445a180ed04620ed4066841d01762dac10e8b551fce2dcc00984368fa3063401540cd88222d0c07680cd0f0e0bd412982710055058e17a934c819b0ed42088b43019a2df419b8163046209341278b6b01da1fd43fc809d0fa208b415347f982d205ac41d47f582c603b45aa816902ce05ac596800f0fea08741168217054e1cf41958b33012e27f405a89f28feb058c07680b70fea0a9c168917b036200aa3fac0ed02d205ac015820d10751d2e16682a7040e1d2a1dac41116860ed420e80ed017602e413782c9045d1fce0768b42876b2e445b587f307691f465b892f8876b10445a1823116d603345be80ed042e1cf478b840d081e113406e816902ce2184252823116d6085c39a87bf0e760cdc3e883b5104a04dc5998b2d005e1a940078b54876b12945c88b4b095a2e74321864709de0b4484481410cd20e141da8b728fa3045c1618f4c8e970824012441184622d7c2088b9116d64dac7af873721f22d52208c23126d63d7c39b8411043a085c5b5441196d608c40668b7d26d63d7c3cb84110e961074206914d089a1b5a3a5c0cd16fa08c49b58f5f0e6e086c14280bf01ee094417a8127169607647f38b7288231294208844d08a61b5e1b08b76819b05a40b2823116d61b5c3e887f516862d541128b91087a105c22680cd0db61c6c5af8255255211bc3a58b828feb1f4436b8b6b01da02ec21e8b910fe708945aa47d184622dac36b816902ca1f440b480ed10d51b5e5b5816902ce08c43f986d7016a218236bc23116d61fcc137821d0fea1b5c5a147f582d2059478383d910c51b5e0b481650dad1fce10e816902ca03b43e8c6d716851e1e0b4816510c51d1621a84188e6309cc3a2453384e63f121cbc19300260da494785330fa20d5c912876b09a23bec0bf82b31eba00e41f781f7072e1e1c39881c08fe34994198920d24bd1f4694785530a651e66172814c8e9b09bc92d474b887a105c98b863108f91b5e10b86d7019113a605b80bb09d205023a2c49b1f891ce65198a448e5f002c0c88f3102fd067e91c819e8e1f156c84246df86be11fa317c15d00f5164e155841e8a9b100c2da42918e920a4226ec4ef028110fe2768140883f098c3a9435580ea056a1a1c0ed01b9092e10880a8846b0bcc10282a683b7158c2af82cf09ce19920cfc497154d00de01b819f04960d0c11a85cf03b60fe41fd855f237e37fc3978dfc83b736dc20f8df70026092c28e819f083a076c5b08383241a0e741c48c7f1bfe43840df8f90846b36dc20f8df7002608d40cf841d03b610fc1af8df90e16104c1aa443f868636dc20f8df70026092c0cf841d03b600dc1fd893d237e25246fe83690a5a37e40bf836108de1c4c83a8dfa868700dc0cf843d1c0a092c21f83611bf236dc20f8df7046a067c20e84a51bf611447a08f1506860e2499e83cf070510fe20f8df70496147411a819f083a36dc226841308ee37ec7a0838924e1107e0cf8449006d0d569138dfa849708d40cf84dd006e2d843cc41a189ba41920cfc235094a2d842c9841f089a092c6fd84110f2a3bec0cf833109c210fa0cfc235094a107c226824b1bf610443ca8efb033e164c0ed80371b6e06840bf818d0a7e14f430183fb06be11da125cdb716c20d346fb801303b637d411a84bf1b06487c703828f04321cd477d817f031a1cec2c984b306620ccc0cf853d1dfe169499e419f846a067c6fd84b3083e067c6fd834d1bee37f422681a104961c34388870f1dce1d9c39d83551bf211c42a6435586d2450c34883548a9b107c1a68df7089a076c6fa8217266211bc8188df884972d842c9841f066206840cf8dfb1b6e37f40ed818102fe06340d18c070056038c12580ed08fa00a4144c3fd06bd092e0d0841f069a37dc22681db1bea3c1c2378d351bf20cd41b48b2506b21dac3b887751dde1b6c39d80072286032c2a68219020e37fc8c88d82833f36dc6fe8235083e11342c981db094a00dc5b08df5080e10443ca879f1df61cfc10c821705ae092c2e884e1066206840c0817f055a06340d18c07005603b469a8245033d092e0ed8df5046a129420f844d08221e7c39f821704320b5c3ca8efb080e36dc6fe8593006e2d8412584e10b960cc405d82810c3217640d0818102fe0ab40cf41a1834236da125c2d7050a36dc6fe841f0b26076c01b8b611bea175c13d86190bb217a43208e07051210fc198819f02fe0686009862e833f107c2c98b5f16c636dc0cf81a10ea61d1412580bf08f2178e1e6835e887f076c11a8db7155a138c26f8df7087e3c7a20fc41f06c237e220fc41f0776105c6fd8593046a129401b8b610bc61b7c7948e048dbf180c9af85f109c218dc19883cf25c5178e3a6841f0776105c6fd8235094a433469a441f882e37ec11a84a5006e0d8c6fc85e31a6a1b7c9c18dfd252e0da420f45e3882e37ec1b18df9046a12942f1841108a2381439c81db006e1c2c3a582791bfa180c8df853f041e1e4607681ae8bc70d8c6fc87970fea076c6fa879f0e7e086410b823101c2178c01b85f50c061d363a58dfc8bc7105c6fd8235006e3814228874d0cd6480c2f1863720e11d360ed8945050a00dc4ed85dd13ae172c4ec86410c42) (ReplayFast.packedGroup 6 0x16e458c84c7162a04fc558889d1132151c595889696470b1c91c85b91632131c0948b2313c2273426f89a7162a2ac42a389951657122c19d839908561e8c3c04b15962a072a591c12916320b1c7928fdb0a8e1be437d81cb24da1ac440f8ab1063208240ff820b036a137c42b892d13ba18747f4829f00b6017c092815f11992c6616380350396071c193820b045e19741d3855e8d5f13cc20484830d5e1ee258ac55f15d7082c0e34ab59562072a27ac4f50e530f943944ab180a64ccc02b4aab808a3242553c6251cf12a7e455855511312a767fc8131120603fc534c2ef212928e68af83610932126c2358469122a24144338255120228e40158a67804e083407bc1b104ee03da532d275014d28e60d988df0a5e007451bcc1118a6090c61a4a358a4e033458c8b53033a2c5a509c26b0a5617fa508c1fd011928360a880dc94070484161829e8feb09043dac18b1e6603423b7cc5117fe089461a474b86960fe41534447863e09dc2744289828601d41fe835502be0c5418b831905ea02ac7d883fd015602a414483fd015202ac22680ed0776020c3a684a503420df405c80bb069e1a5410e802b08ce11b40c6874a851303b4144813f016e02e4223822e8e9b067c1c2804b01711d2e3a5874d19ce36347248e570066004c7c5474d86b61dac3b78efb0d921d346748f2919e51d36036800102fd1d2e6e38dd31e523722144c0ed08d6048c14480268da3061c349cf2b06b515ce91684b90245042608487f4888b0424222453582122d8a11ac1090469067e084819e8a4304242b9451f82122a9a28dc1090a69068608481a0896b04243a643b782121d2a198c109076d0cb608493028653042497a43238212487a18dc1092419071608481c4854f042489c42a18212462214dc109224506160848184839b04243da4173821212d20b8c109053505be0848f8682db0424349412382120cc208ac109054d0136026919a82132bac08a81cd169a042428f8b7f024611f40b89129147204540b781731fde0a8428d816d06362d943b683bb00f90c6e0918b7882e304245cc81090a3e2dfc091847d225228e4191851b02e22eb419b845523321e7c81190c282e3042428f8b7f024611f48948a390646051408a816f02e63fbc150851b02da05c419a845b06364c9451b8a13048a00640138b22864728e408a816f02e63fbc15081090a3e2dfc091847d0a362cf45a0833508b61a743528ee71e2644a459f840d083a28e422d817302e2009c58a42a185422d3218dc51b14722d94558412386460c6c6fb812316fe147c08484bd08f60d82150c031165d048e191831b0da2048a0e6ce230541042608a8e2316fe0ca418d82510a3628e428f8521065a0a8450181e3039a0cd41a88479171a2cd41f08b4d146a0efc5d98b6902122e92501cb7f06520c8c196831b1e8e48d493c41cd839a45f45bc41cd865a0c8c51c811502de05cc7f78b2f166a07340e38a03028a2d320e6cb35022a05bc0b98fef165e0c8c19683a3039a2d34196831b03c628e40b9816d02de05145558a0d14ce00ec54e46d19c46045228dc11502de05cc7f78b57001e2cba08acaeb022a37e428f85210a361b443f883b88da3284408a83ab16ea1b44009801116551b465ba8333022a0e243684a11969a00c408a8df90a3e14843f88b2e94171504292411596ea0454008801316762caa08aca3906460cb45a28035141604540a281c71405045608a92fd1699282e08a92fd169a04540b9816d065a0c6c7f28a0b167e454c8c14a0b956a28e4505845316f1282e1c284a5168a00c47c546d182de05c43688f209407282c0b9816d02de280c534803b1421280e0b9816d02de011401f8a028547114c7c541238546048a505c17302da05bc54f8a65007a282a5c6c16d02e601ea5b6c1450cda2372091c12302da05bc28d811f098904565758114968b2cec597411582e605bc08a8053165d2ad68be8b34822b0c8c18d829f16da048c55a84a5147205cc0b68b75173e2d341998011051e045459a917d16f201f47d483bb0d421cf4376821b25a21db259dc17302de014a575c16d02de2bac0904ab79ffe052251ccb7f1689285655b8a15003228e2004c00906552aae5558b8c962b2c547fd834d167537f6009817e96ff2dfc5b64aeb897e130c5754ab1866a2ac25bfce5916fe05b40b781711bf93966191831b02460a740b6816f0241388e0b78171087602e2703c4232239381624a8e0384da17f4700d1b710112ed62c181e296ff2dfc0b781710172494420e821d02da05c406d80dd046211347d94aeb854205b40b7832306360a7c08f4ab1800e4972554cab115d6030c5544ab1818a03045584b6588a6116c5da4aab86520c8c196831b03ae2d9251ac14502da28d45554dff835e14f26fec0dd082602e234dc36b0d3527f600e89fc9bf337e41968323038d37e6191832d075607226fbc29d024511162208445066136f624e90069b6f0da49114d358c323dcc66ac49d082d109e3d184268cc7198c8a387450ccd31fe24d849f082d301e10680ac96c7125c273833096c30bd406f815a964b0b2c3324b1f8a021a240fe856d1ec92c2606f815c948b17d43414a338c72480a411c4fd0c4219cc411864e8dab124400d852f0daa0232394c4cb0eb61ec4258451386a60de2286c35307910c16289830f060a))))) (q (q (q (ReplayFast.packedGroup 6 0x138c02084df097604946cd44f189e22034271804109be12ec09284b909c248e41d885d104f616e409f85190a2e08b479285470aa226c44b988b902061fc40dd49b18c4a18844ee88cd13ca04040dd8051042204542d982fb0afe24b404089b100d6331a406c4f109c6010426f84bb024a12e427092390762174413d85b90a3208b479285470aa22a74312862113ba20344f24a9d89c6010426f84bb024a138491c83b10ba209ec28c897312ea187c4be880da292480c17e935f022a1a1489d82110afe01fa278c4b905760ec42dc84c725ed12e602084df09c60ec42dc84e1027e245c27884b88bcf2d440da44f1827e138448b84e3111a0af402084df12220ec42dc84c70c3a195c31f81b5057e0bc440f829d0df62a7409044b98972240c25dc2bf0bcd12e6488888d0c4a06d48de881e8083138c270813f2472146427880570ace2ab40208909122e2234481880d007a210c25c854f1226084459e85b2897312e471f8e79051e12ec6c9480d827e1384020891709c6223415e8aad120648e402b84f1076216e42638b4d0c3a4bda146c3530fcd0106556813f09c2138c02b923909e2010445589a712f2011425c8b4c837713bc6364041955a04fc270856709c6015c1d885b9043a131c15d8b3b113225ac40681bb0ca6324473c88210082059c15d868b006e373471f81b9051a2d0680f818f046643ca0ddc80d155a2cec4b584e31132131c91c84e1076204fc02b856716ae0aec34585d10a3215444d181bb06e606fc4278dc51baa0844125828f0b6e35f4301811f02aa1a0a0ddc96b19322d1444c8167006e31dc64481bb051e13bc099811f0df6480c18985eb0466255259dc4e109c648e427884b90aaa48e427084e3027e015c2b384f1155a39e45a084bb16760a3c71f4b578c822cd42aa8e7916ae2aac4564b578aaa18845a0caab11292cd64b589a90c4239e464c81bf1ba92ab627084e3247213c440684bb05492a9e2aa880e938726a4460892522e6016c02f80a9109d2036270923909c612e427846f7954e26821d8c3b109c713b42718384896f064c40043b189c248e405c8279045e0afc1d884b90c850ec659a86f7247202e413c822f057e0aa4190831509c204fc25b8aad07660d3c1d889e1024a24444b9868b16a6215c01d8c911682326225bcb3502ce1bdc91c80b904f208bc15f82a906420c54270813f0a2e131c25b881109be27840928911138625cc345880d006a0cc40288fd90dfa2d5c46681011b1e366c6cb84230c9236925abc4c702ba057c03a80d51362274c8d0898a901b1a2c5a98857007607d464a8b57020223340ae80ed01a606bc4ae88f305ae09744064b5798e2108c6394b5382ce146426380ad01da008c128815d11e6257446681f305ae097459fc101237512de59a9239017209e411782bf09c204fc2788057096e2cfc5a98b4d008a06fc4d38dd10c9237525a6cb4d19312d4e4bc855512d52d36644828f097631ba5a2c28d19112d063248c94967f12dc09f84e10ace015c59a9239017209e411783210a32242448b890d0a9e244c2d98b3d167e0cec4824b3f994619246534b3d921200f44219153015112de09f84e10ace48e425b8909121a241419d8e4c896f04fc270856700ae48e42788b35017209e411782bf05520c8418a8517096e25ac4b780451966328464d8c851656108c30b8cab1e0e0944634824112a112de28c8c910076011442789a7015202b434584b701da03fc080815d118112de4bf8167098e04c459d86fd023e12dc03a815106be266c93d91a1133d2cd637b9239017209e411782bf09c204fc44688a1112a137c55680570ace2a7c25c8b3509762cee2778d7e966b2cd432e8896966b3aec1478e889033017c44746f7a47202e413c822f057e146428b84a5267248e405c8279045e0afc252812509c2190c19083150dee206459a89cd165e25ba59ac51704f2185c11782bf09c21294321923908322cd44bc81051b1e366c204862913b217a44f84b358a2e09e430b822f057e138425286432472106418a8b2f166a040c45c815d02be035406985f723921a1259acd9b0c3e25f46cb85e90c9225c42048db0965f04145974819894a04943218419017222ac44e88950c4a366c085888902ba03b406a81af113e222c2048e291bd6064462546f7a47202e413c822f057e129409284e110321bdc45388ab0b76227237bd23909c20afc59584a50c8610641548321062a04fc28c8167020a3fe437b86fb10062cbc48b89ed139a1a342468d9b0c5227c434185d91b1e10244ec8b8512c6098416b83130bfe07dc29385b713d12cbe3128d9a965725e44bb85bb12dd206691c80b904f208bc15f84a5024a138432184f105520c8418a813f0a2e0c6c5978b35120625e44bb896f0d16123440c897d0c3e2caa40cc4a5070e146434283dd0afe02a40af8975109622e41fb803b10312cd60828d96965f1294321888d115622543128b2b9dbe37cc0df8cba89c313842758384956b222c4498183111d197644e833b113113be63781bf1b250dce01d803d121104fe1b9813f09d613bc32e8ab486e70b1c91c8f57064e09e490c81c6827f0b1c91c813f094a2cac1b98b1496570e9c1d481ca9647222c41e88a3003614b4014853d182214cc0c188929633082c2ad926c827f2c8c09f84ed09be228209fc2c72472) (ReplayFast.packedGroup 6 0xa746d8851b0c8537ae05b886d10d621941af88711be637ac10a80ad10de04dc14e4df39b02369465d4deb9106100c200887d10e6157c2a7852d1db63a5c1218e2a9bbb123c24989849b630a7c6d8893911c624f400e8bf7197600dc0c98dd78486314a6d8cd3b11ca23a447382151b4a30bc618836918693696743837106ea3a126c0cbf91bae0dc46ec4d3b9a76240c4a8896902ea00745fc8d7f980a090c5fa4d3b9a76322c00e8215120a05d46dc4d3b97ee05d44808215197730240c98c34994704046904c9591c205d447e4c8b91ca00744a94c7791ca03144784c7392160d4c4874c7198e60d4c4768c71121531ce478890f18e300740ba8bd6976711fc6348c4b176531a6634895b0182232a636c0db06be0d2c436887110e621dc43c887510c60cec1a980c71ac531a606180c5116d312e6b18d6d06ea2f825d9c47f155223a44c48b8d1a5606445f04bad912e227c1a9889a974b0abc0809178973f09fc140802a973301dc7b84b8d9a7235042288d3a96ff21940c1886896f3036c23f4b4584e22d125bac20f0012126c13e81230b4a06c25b4c14b263619ca5b3c68f03f61d4a5b2c4ff0a0a276a2dfc5bf04ce17f25b1c2eb2149280e15282ed14052d86904858696af03c40914b5380120d84235832c96a3037455680e10b1a2d361398b4585ee094a5a0c95b06a6254a59ec6370abd2cee1298b2f84de02ea55ac00906be0f4c0914aad81ba429c0704a9d8bb217842ed8939129609d412946cd87e2135c0458651102e1b324d8c1b30012008c13e80f30362048c10383f900a922861cf8383102b0ff4029481193da27342df894c901b47644b947f187fe14e23e7c0f901711a5e0d9827d0d2d1cde379873717f62ff41b487348e6f1bcc0ce8dbb06ea1cd64c8852b13191bce47a88f70a5223a232bc02710fe21c4432852f17fe006c41d46258c4a3da42e946258a7e21744f6899511f2006c2978bfe8c3f26dc1a989908ab32d840af4519858a0a7a28bc97d0af2247a27bd20305fa11cc0ae44f19bba4c2c6c044ef83960b0427744e3833233e2004c0092472138a277c05304120722271c4e30179138610384bb8582071a25cc27d00ae014c10383b5804606ba1d9c55b03950ec613280ea87531244195c2670f9e16f41da428b859e15640dcc20b039104fe1f7859c813b0f941e3408383fe078a020c8f9101e222a004c28b001201041d881b90cae0afc27092390ba209ec26f863f05e2045414284e3027e087404183a90ac2324471f83b300a20864726820d013a0caa1d4c083001201041d881b90cae0afc27092390ba209ec26f863f05e20454271813f042201441d38c90810700dc145800909c6010426f83b10372195c15f84e10c7e0bc414e81212472174405c8285043a020c64482190e6a3bec1d48dfd069a322a1d4c19103262ef464780ed0c0648048e492e4810700dc145923909c613841d885d104f601040dc8657057e02e407184df0c7e0bc408a8285097204fc10e83b300a2020c108820d013a12a40c88c1b07520862254c8f90aa223d21d4c0370e6e1ae41958c1d0322002c00f432b8e6a3bec01b8dfd0322064c29e8c228517002402083a918ed002691c84e309c20ec42e8827b008206e432b82bf09be18fc1788115053a0a1425c8811027e087405c80e30242174401b828b1b8a372419b82190e6e1cf47af832b0482349c0a880ed199600245fb432b8286038c0648d2701aa034c4ad895d08122562145c0370242050c07f800f037e0a2c71f8e65066e086439b873d1ebe0cac676815116ce3532145c63f0b7215842d18211040a083c98885eb156a00ec407885c837312e402084df09c6138491c83b10ba209ec25d8125095200d4278868b057613dc28c81b905161894450803b10ae13bc14781011b8a23340df80b922920bf403a80731c7e1a145a985a30b1513be02084df09e206e4145862509c6228425484bb024a12e41d885b909de151c40744ef806a131a145c4e30082137c25c84bb095213c427b8519006a049427092390762174444a803b10960a2c1d384c789de35f2145c973006a040c45c914924060bf403980750bd217ac0ae86850b162c240768b7a8373138c02084df097212ec25481251b36145c26384b909e20aec1d885b90c9e2084271804109be12ec09284a91b361a2c10e8037173a391c6ea828b001e06e45a04519824a22b44f28b2f12f913de27884e30082137c25d84f70c42187c4b944f7897213c415d868b0952138c02084df0976049440884e124720ec42e8827b0b7204fc263864f102a20847b08d9b09ee145e4b988950076040c42588b905120e1a27bc5d105ba00dc5ce8e471baa39ac0dc81bf09ee407c73c88a1031e158401d88f310ae14dc9a444f785ba13dc0828673113a090c2048fb689e3138c02084df0976049427088ab12f2278408284f113e218a46cd44f189c248e44e6804109be278427184bb024a20444bc88ab020a363c20489d9097212a401d885d006a0ec42e885190a2e17a45c28683240611ec18c80db01da02b2254c4e30082137c25d81250972204427092390762174428b84c709e222ac4e6897913c20ae408281331b1e1fc437984a9081218a47dd89d913e217a423d8683240602fc16a814b11ad13c627884e30082137c25d8895114218941d48c988fe3)) (q (ReplayFast.packedGroup 6 0x1834714851d04520c7c18b8ee90c2a31c410a8eba9dd3169429e4ebb9d7600746f589690806439414f4ebb90e221bc00d829f1076100c8724e2d9c5a068c6e04723850209fc3068327062e078c13a8e290e4600da714cc8b10d91c8e5bf8183003a248a305c60d04520c5c5fa8e291d76182c3438f0703061c8a714c22917ea18347748e290edd3ba628e82290c163ba2391c60d045209d41408327062e1c8c77f893517d2078a787c95f219e2122783c2750e462592782c5a50b152fd65fa8c089dff259418f831717f22fd410a8183048225f449a8e79053a3dc40a880da8e4708a430687231d771dbc5fc8bf51c53064c5fb4bf5982e08945fa47238d1208a430682750502096419383170a4e2fa40f18c591c52249c4ab887505be07b40c181691812305c11187229c531a243068229001209d4140831f0af215b4434891d125e0b8c20185ab108a248c334849312660adc8d94be98b4a161a306c22904fe09ec1408327062e238c714860d17d2185475d88ed1dfe3ba401581e30d0e238447d857918b3300c62c8c369dff2fa46fc4ebb97d2183413f82291a2e37e25f4ce2904f609fc471822904ea0a0424c802b17d1345e28e83fb0a7a1852306ce2904fe0a044328259063e0c9c3068d171bf20ff41fd83f907c6009442088e911ea181c24981fd1d75345e13f82810056345c306860b1c5209ec13f88e30452002413a828117d217a409188fb0ede23b4201840111ea161c1a5835f11d215b45fe8e2318b3089462c4d1784fe1834714827b11c608a4004827505020c9c18b802517d217a468b8ef58d3e048a775c841004a23b443288e501b622bc03e80c100c22f125f4c86501be31dc5ebcbd717ba08945f44e2984fe0a0413d88e304ea0c7c18b8d3b1dbe38a43058eea9a2f23d442088ed11f6161c2b681e311c201fc0318d17199d3bae4328b9f11da05a4472835f11d2124c00c88410806100447a88eb06961a3c6d2821511ce0a7414f80ff0c3a13d4479863d023a13042fb80db08f138a613f828110ca3b7c69d82290c2a14f447484031c513ba62d2905c9dbf34ec6fc4e97848636e66ac84511ab5359e3c783c69a7709ec6de461186d60dc46b3451b9ac234cc1128d788453002413f82810c26146c11488650c22048c5cfc3fd16372104329c01911d1184613f82810452219428d86130012048c1f183fd0c22124c4744611845209fc420828110ca146c5cf8259063e0c9c1fd83f911ea07f475d860791d623d4420805511be158c01f8553178508a658d851b173e181c30886130b72002413f827b04ea0a0412c831f064e0c5c6dc8df907c60ff41fd83f90ca637ac1148e971cf2036c05d80b70b9210f42af847703920cb40af81171a753b6e6f5884912a6257c0fc84930a5a2ffc0ba89011d7744847cd4e9797f202fc744847d12a6257c1a8852d1f6908a61fe8deb17f20fe41a583fb06c2037c7068e79044231a40b080791d12256c4af891d091215bc1144e89848a090460c4e87818e35fa73cce7917c935fe6bf8a371cf32f5c0c98bd89aff31c46bf8d251a7b068c69e4d7f832235fa6dcc009127221ac09183fd07f637ac49e8e7912912c6e28d8b9f0c0e1844309827f04f609d41408259062e36e46fc83fd07f6194c58d8deb127a252473c893896370c5c12c828104ea09ec13f86130c22181c5cf851b1b720ff41fd86531bd62c6c55a8687132e27ac4b28e798a5a28da58dc611173e0c5c12c828104ea09ec13f86130c0e146c6dc83fd0ca637ac5fc83f9069638341108b1b132e259465d8a369c1b30145fa8bfd0486254a329c51b07f20ff41f182810ca621ca58dc607062e1a1c2b4851b216a0fe41a583fb07fa2e7c30885b904ea096411486070c2612242498ddd131210f423b42299bd603ac37186e70e821f941148b1b12a63b844af4b1b9bd628dc65d8193109a248c58d82df236536e600488e510ca238c47d816902de42d434383fd07a60fec1fc88e1108223a447a834b05be07bc249801917fa1a3c51b8e2304421aca6bfc19d048637ba638cdb90322068c706451b84f60a0418f83270a3631c441d887507d6194c4398d7f10ce071c02780b69b03006c4384d7f850231c428d883b04fe219413d886b04ea21b45cf86070c2205d41af8871003635fc6c04653850209fc432827b10d609d443685b90ca620862e480ba8ca720ec0fc816b04b20c7c19388830d160adc26b8e5910ce07240e38547006a194c40e88210d62407c04582df00b63dc44344e59871206dc0ba803f0aaa01542b38c7a966b242459a89a698e33f9c6384e2980322102711cc2f06d230c26ebcdf317fa32ec6eb8c109977064c605836918192ff65fe92a117f52fe665d8bf898e3146c5cf86070c22184c13f827b04ea0a0412c831f064e0c5c6388df98012048a616c28f185931c605d843d016e0d7c2dc83e308ee037c63881c7026e2c246348bb317b637ac6fbc8ed11d20d4c4784deb802e00744264c7186be31c46fb893d0e1637aa6fbc35f1bee254c4828989109a05d4062801717ad37de249801d01d61b8c3a08deb18e605d415982289bd700745fe8c0d03263ed2638c35f18e1146e5cf86070c22184c13f827b04ea0a0418f8327062e02ec05b84490b920d7c6f5851b1b6310041c14c7191c623a463b8c711895146e05681370092) (q (ReplayFast.packedGroup 6 0x5943628b4b0d4a1bbc319841a8b8b007c25f8b7c868b1c341978b7300221b1c1dd85c5083a007c5be816702d6104c1a2837e8e1b0cd41978b7300221c345a5801f16fa44a45ce810f16d51b1e19a816b02ca1b1a386c5c5083a1b161978b730022007c5be816702d63e341a2c389008e1b141a245c5865e2dcc0088335003e2df42e284bf082a113478e83bb0e1917165a585c516d51a465b58691169612fc20a4691865e2dcc00883350b8b007c5be810f15de2e72087c16702ca0a3c087432f803e417c5be401f803e1a445bb832f16e62d542e2800f21d62cb22e2c32f16e6007c5af8b6b16aa3f9c1a68b91083a089420687951df61efc0bf85c5031a064c2fc853f17051c360b5816500da3d2c1ad401f865e2dcc0b4816b16be2d545cb8b1d0016064400f86b90e1a3f9c5c8817f044a2daa5cbc69116ee114c5a1844d21851f4624f812281931b6c0644691865e415c5b9432f96be0cbc58e800d02d205ac5aa8191003e1ae435b87630ed61f445bb836b25221a4487b47d1a1822d0c3e891d3172d1f4619787d09bfb0dac89a80208fa32c74006816902d62d540c8801f0d7a1c7486481888e230ff4827432fa1822d0c06690c516ee3ec4076844d065e107405d821d16aa1c443e88dfc8e231c343888ee71e2e40f2197d0c1168603347d8844d081a1e547778b5521822d0c0668fb1089a43145bb90e107120cbc86d50c5819a43045a18fb1218243145a150c984862daa862c0ed004e0d7c23583fd1bf1430e0668fb0819303245af824116d543065af817d16d542c60098b54a14f43942c6820525d91afe0b4816b001a008435f9290a143180c225509f86d242565f78c3503b22f92849cf0b0156422e2008562a11307fc0e490bb038d1b1e363869ca10b08c48124295855608545d18749052942060f982b3062541e604590df1e5541d612f80c501cd3dfe26a803b05723dfa839c1f509b63ffa7b5c2ed053512d615f84b487cb1a2c1f28f6aa0e318dc2f8506587f2048a390c6db0e761c82830c49d26d91e6e3cd840ca0b30c5419081e08c27184c2219058a0af0d843a5835ea0a3106420b84b308ca048a827c077249d3dbe1008f6f035d41261378253208f0c541175041845209342fa4dad86960d341fc844497df2fbc1b4908097df2fbc6d64ffb9ff63e648975037a4d602ea3b3c1211536049238ac321064e08ba1abc37503461c521a0c7730ece0d5c3488340a05b10f48545029a15a02e2813c49b0171408e04c807ca0330bf40ae4f2189fa3c8251dc4fd1475405e0698160a017083c1388114a00f0b4405e50018a8e16ca7ffcff3007644127fcc68b05b6427a7f7c0550281056608b81589fd30fd4580450d87ce14327dfc16909aa3efa7f2c0752401069e29581a714253f86804801b0a5a4b027eec50500d615e498e4fdb84fa06ba305c25700d60b94305479d87d2422a1e4c3e90ae2095c3ce83c88267136c15e81329fa70b84281814e9f9f006412f849301d13f361b083e09f970bec341443388660d3a7e3c55f232a158a7ded1731f7a45b2188d16d1fd62842186d0b1061a0c4485f4fc58d9e1ac437287bb061a03a2554d1710fd21ba407380eb00322aa27dbc2bd239d0fbe344856f07de3df27d9c16709b643443e94fa789160cec7b34f9385a210427c8c2670c013e1e2e4861a9ecb00f47bf4f5f8c12048a799c321062a1a1432d85b29e63183c0914f2b85b60532792c5570b653c862ed86729e3f172430b44eb89d6155c1a683b88c1b0c7c3064b0180be2a360f7808c950f2c045468a8509922a1a546c4cb09a22a32580c4d509b2133c5804f198182097c07445bf891a16fa75dc16507d6018475d4edb881213cc8d74ebb8a063f0272dc10109fe438a55dc281094203f23f3d1650eee1f9a54dc2ef02c12a66069815c86030c0c18090dc809b1004026405985860162520c4a10502185a51dc5e10ce528c65188a991482031c51d4a998182030c55d4a31953628c40628a989a770fbc2cc450d89f6143268bc169092a1f02603c5e9207d28461fb8a1097eb371c72d81bf19192f5e24d81228e73030c074456587ea099487343498712155419d85650692328234ac3f90d29183619081ae84ff0ff460342758bc224aa11ec23d18762fd439c8bd8847b21b449c8c6917ad08a613d8275045224e4140886d047a1834004827f04b20c7c193802b1b7a048c1f183fd07f614f476d4229847a1834114800904fe09ec13a82811a76048c1f183fd07f60fe468b802b0a7a0d2c6c08f19108e252475d852d12793aee0fc8c111d76060c48d4f1997f200245fa8241017639e4225847301bd3c56435887d10e214b43b74d819bd6360441d4f139d122fe2788c183006d38c671882251c1d30ee61d906117d53c1e0fd81f312253bfe49389b30ade26f261dce89049230ea76fc9570306249a5bfcb7f10d908f611e8ede8e470aac15b89788c2b16040f1460b9f7a053a11ec60d04f60a0411e872310d6007449e423d9b620a0413d827f0056182c435893d0926250413a89390a3a0f8c306822904b20c9c18b88471dfe07e47b881e300b615a4774808d0c2a2fe436586cf0da617647b086e50fd203a4770823d12923d142c0894e9dff211c4a0891b00fe060c0318bc89d770c9c18b8f7103c6016c2b490fc8e471c8c140827504fe) (ReplayFast.packedGroup 6 0x2f6a018c03118cd2d0e1d5902886af2fac6998d751ad200341ab4b21a6f619542b083ff0ba24d1413d800916421da48c782f1057e04542d181230c0a4c42590c00926f619542b083ff0ba24d145a18641057e2d2c7988b2096ab116c72b4b4b8236048c25080b896430ffc14e837d16420bb42c64b43a6f619542b083ff0ba24d1413d81230c1e18145a1867d0b4608b408a4b43a6a616d2599c3e71f652cb627d83e70d163eca54ac4d509a62a52590d3750b691b6600e86d9187a064c6054b1da38a1254700437f897a0dfa58dc5eb227d1c3e1ff870e962f14b49614b03812218ba576c20105e6078a56ec13700a12b6603e928300fd2b3641487ad08c10e4e26883928a9717842a54ac785760adc1588ad8958b0fd43ad4ab986a6018468543c186a60f9c1e04aa386a6312a1d8c3b1258a3bca548c3f515090e4e1f68392951317044074a8589fa27f2521ca43150a134c26a8a88950b290c54284db1605290e26884d709b22a421c9c33b072528fe03990aa944305ac3e044e78b92139c2254a0b8bce1bba4fec6891ef927d64fa89f785960a824fac0091b7a048a3f9c1650d791efe4a78941116a1e5448d479b992a05d4458891912161e561728fdc8f0705d4377476b81c62c6c7754763841e06c2396c8b122ce210a389d13d0b611c361f386890a021aea377c6d917fa0dd41b58de48763123c1d846d997f6377c0ce8dba8daf0cec26891d68d932ee45e0819317751b1e0b5816913ee27d44fc817516ba2c5c1b8836116b51b16344907a8d83122c2498a3e8d7f172491b428189420a0430c46bd87da13447d346bb89a2122c3dd878307311ae68088b088d6f1adc4fe8a248d6f006c00b8a4c8d3300b45708ab914862b745518a21003603045f08be50d230da45ef46778322064c611463383ae32fa2f3c5c51c5a30522e2c1910326313a2bdcde91bc2108c6f8454b85c619da272c68905ba444c2c9443b8876132c2688acc88772b1c2648ac4885f0074075435d8d1213f42f08f7c864b18ec8a342a184f6172c117421985d219ca099c5e70265065e24c9378831f147423c4181a2863e64818410f95de107424b84e50876104c1508c1d1e3a048c0878bec81930ffc091406f8736048a017c0370302306c1919151184230740cb83bb005e01bc615824301920d8460f843508a22bb495285f90d5a4d0429f40c9983600dc0be8bdb0012147c2358499031e10d2037c02f006e0c8c6108c1b0302454460e817d17b60024064846d0a3d00be0cb83bb006e0c8c6108c1b0302454460e817d17b6130c0178bed185601bc064835d1795065e0c09151183a00241c1835f073e10d4091860f031f14e430983250a7d00be25284c317da00bc7948c1e83030c8c6108c1b17ee00dc614818122a230720c0c225006a2c745908013032e1c4c39f818102fe085c10c854b03e6063c11d82ad0e5903261918c2117ee00dc8a88c1d002615ec0648bed184610d49589301246a4b7c1dd8c25184e10bc5e5457b97ee004c01780c9086b307c5fb8037184606cc0c980cb86d223a2064c0090c064c54064821d262e45ec22190710a4103262fa8231183603245fb80cb1dfa30940db8655269d0d76004846d0653048c18d806c819717d48158231252a309a037c02f183e0c8c6108c1b17ee004c06492ad00662e4c952841d089a11441ae8c2b18464c5c301821d210a17d2017c03718362fdc00980c9005e48d496f8c27179600cc95786a70a821a746118c251dc619549a1935f185500be037802f06463082017c3610196125c1948bbd005e107422683330f35032619a8c1f066e0324610442f866e075c2bd435d86d2149c01b8bf70366064c47443458be60cbe1788684822307d47ff410f873a0e7c6128f2317790326064843d08c6106425985e30245032e96f8bca8193105c217843502460f341ae406f80262fda036c3d10705008601080010dad00860008b77003e2df42388b43089a05a40b280cb0db21b24010806d00de0f6c599406f80022ddc0b5816500de48d45c581d716bd01b6000835f16ed00860008fe316ed00060b4806d01922c74000816b065e2dcc1b580210d6e1dac1a283bb2521032606483bb00da007c5be810f1e3a2d2a087c01f16fa05a40b5803100662cb4599809110760e0c63f831a819301b400f8b7d02d205ac5af810f097e2d2c0188033165a2ccc04880c91075043e5b58b5f003e2df40878b431dca002428f410f803e2df40b2824120da113420d40c9812203340b5884916d609043f9406d865e2dcc0b4816b02ca42c40888b8b01922d0c0878b1d06d6008435d86c9068a0eec1ee806d16650d160b4832f16e642c40b5836b00421ae43b18383071244ba088c111168603261978b7321620cd40b4816501921a92088c32f16e642c40888b2d066a05a40b5810f163a0dac01086bf0d7a0eec85d8a0b170d043e00f8b7d06462e741978b7321620cd4066834516d600240878b4b097e147a1a2c46701e6037a088c32f16e6004419a816702d60594319844d068a2d2c35286990eda1bbc36083bb02224c6402343458c6611341a28b33065e2dcc008833502d205ac2e2841d0d2237f458e4691819a05a40b286a50db6032c5a1815101da036a2e2c01f16fa171420c4633803e2df4319841d0d2118ce1978b7300220cd400f8b7d02ce)))) (q (q (ReplayFast.packedGroup 6 0xe361f6833b1382214c46389c5139e12140b584ff04322a14415838d0fca45c22e5d29d1d5a3ad46f08e1b066e1c5c78444ab92fe261442688bd1312265c268816b07e213fc24189fc84f70d8420b8009005a187407084ab0bb23d1c2fb85f50cf61814091827b0b96254c45e8989018e4b5a13dc22901c21d8c1fd8029157609ea2e5c3e304520d3c01684050f4a172c0e58053059a045497e8207005230fc622909f1891172e114834f00aa172c3b48027005202bc0d885d7064218dc31c812709b91e9600a81b3157636045cf88648ed306cc5fe85e70c0d172e11480b91576172c01481e90361172e02a82290c3a2aec05e80290b9608b40d88a4304024bf414e87691086214c42e884f107a01141a447698d321da44468a75111e228c45588890aa200fc02f86cc8ed304441b989031162040463a4699934e24248398898895716e425581b3002a009c13e82810ec606c42ea81e9040e02bc34c8769133a2424427889907ea1354088476987da1da44868853113a1de626c81108ed30fb419d84d1091610ac3d387a51f4a1de41bd875b011e0dcc01f888c8eb72164294885a8ea31a3c34689e68d3325fc4828985109a22f444b8989131a135427f84830aa63e3a255c0e106c200a425582810baa09e405780fd156212040e5859f0d321adc4a988bd1d0e262235bc34f0c46197426c83ed067624345b588528d330384460899f1d0e2552311c6ef0c46068c0c88e188c47167461e459f91d223ac47788af108223c447b888b11be0fb427f868d1efd12ae01480e1069e12ac47488eb11de21045188865067600645ef44ab81c2319a13dc02901c231b43b58c69185100b62dc861d0a8e19549a285d104f62c84163802d0ab6082c08a82d50d721d4417882ef096a12ac1fd81c7069e002401a8b73024615a42cf84a10932181431181b1017200ac1b080490d32254c474898910e203146bf4699900a1da4413875b11de1a644e0895910ee1adc8f0480591f625946c08dd68ed319d488c84fd11951d6e40b877f17260e644d344ab805a4d14590820b0caa174413d82c7022a1d4425a82ef0956100c17886b90b1a00245b9470d957a286400c8a3c895719549a28b21058e174413d802d04160454255875b0ea20bc42ad854703621c323add34516420b1c32a85d104f600b410581150ea20bc42ad85470a6e1c360e3816d11d623b447788e911f600d438647518caa190433d867d0ea2183c2d58df88ea316d428e86188d730bec17686408957063432a85d1268a2c84163802d0ab62c541af802900a602bc6c080db0956126423e80db164200b42ad83470caa4d7c73c8c230b3a22f44a980c110e1167665d8bfc8957036c0c68029169631b21e4c2ef023a057a1dec2df05c62b9a1bcc1fb0b390c362b880630622337c0c88cce805b19542e8802d268a2c84186860f0caa157c1988f5a861b14f4016418586a60f220b6c16502d628220acc2eb04a500b632a855f268a2c8416385d104f6151c2dc861d184a1864140930d0a3a12043b4818502b23f9c1d5912925621d5c503802d1eb627cc2b491ed0d0d00b63ab818d005a1ae40b68169003a0de41de8751095613ec1f3875b061a28b2255ca8b09562c1a186c16909f61d6c54b8ae509aa018c186475195262c3c255c805258a1f4a1deca2b151e2c345858b0507ea1a2c1de4379803a09a42969009188e2fc461a8c3d0fd2076437480e882db0634016816d07ea0de45178a5b14ba296452a868f077b13ec7d9437987ea05ac1bc8a6114be27fc52b437980360fd40fc816b0d1e14b48048c53188e2fc461e87e908421b4c3a887c1011a0de425583bd1e511ae63ab86b902da29345298a4f14a2292c0b58a00940f08240548115140b0bf404046b982d21d5c5028a0705fa40648a482530d71281e5038af9144a2bdc5798afb15c22abc34784db141d281e26a8a0714522bf457f8af515c62acc3458a0f85ca030c75d4a078d1e281c50f8a23141e0fa4172806b144e05a427d80c31f81281e0fd8269002e2a841fb90be940b281c5408a7b14fe2a0c53e8a0187ee27fe27d8bea93f72f245e88193178d27ce4ff89fb142e2b0c55f8ac1157a136c4f949fb940227ec1fa868b1f6e3ecc40e87e522e22b4427d8ac89403286c50c8b2d143927fe5368a6b140a29bc5388a7309f60f9c0b5875a93f72b3c5698acb15aa13544f949f989f62cca4f9c4fb1f1d05b64ff89f313f627e45968a0082b319542af815906fa190a0acc7690caa17449a2827b184a1864240930d05022c84163854705e205b408a8687041215a401680b904a6188c1ee81591552319e6c08c291e2631a44364aa991ca210447a886504be2aa2614cd811cf11da632a86410ed2157c5908c290632130c4094c2987564d147ac8b20984b19542af85d10c0a0e9a610c06b029d2dde0fe8b76874f0e741d38122983f2f2460a83bf18192fee4518bad112e223c44d85710a5a3b2a5f5c4830eb52ef602f8d109773122c7a94b9d8286113463480c710d92e5e456888f0f2a226a5c9c4d30c951d6e34584d30eb52e4610585b497171a245c3c5050d792e0e34583ed09ae1d6e3ad88170c952b160b584851589061617d818496ef09740c18fe096e73cc42da4b6b803604425afc4df02452d763778cbb18212d6e22a824912b52d2e634876b1b02) (q (ReplayFast.packedGroup 6 0x4547b08305115e402c100820d21ca02043db88b3107e018c677430583d21a2416e859302d628d4182883f0422233a283c5f70be208a412880bf054218ec2ec861d0a0e276c46d897d137a265c27f82db02020d4c242814b08c21eb438145078a0e1c5c29189690b9622f238bc8cb12e2172e08083c08a47121429188b9118a0b741a98acd0ce5148e24283c104320404414896d0f5a0d4c23042a18be208a42fb85d900121874320863f05d6094405f80dd09420a8483285230a16141c38b85cb132a276446b89bb090a0d4c56682188e2f222444f8507175a225c10c84851599142e08d87168a0f141c28545cb8a4600242f885f704521904175825101ba128415090650bb2187426d89f10a17142c27e85010b9626224f8c5f10c8217dc175822904a2037425082a10012419426d82bd02ce148c34480bf0bb2187435783c105d20864413882d102e1c1c0da8651029e16e402d861b214e03fc14e88130642016c2a392ed20aa066c29e879500be06bc01188508d5f232c462843b1179148e004863f0be217dc114864105d6094406e84a10542419405f85d913b6236c4f889bd09fe05943458523053a0b0c45684db132e10ee242835307ce10ea291c68b001241944de811b024622b44cb83e309b612141a9843ba18e1d62150c5f70be208a432082eb04a202fc31f85d90c3a19741508321053a03fc08d852308760f0448c88ad173627c2291c8c113520f065b282e916d10a8615085690be208a4320863f0bee0bac32e856704a2037425080090a4612d40f18b110d5e1edc091836107fa0d2c1e0860313e526be2a9855513d10f061a581b100521e0c1b7856f13520f044a7436f86de24923c1c8f5131a244c3c18948900b0ff401447b79dfe1da686985790ae227aa2e5c9af118a26f42428f52878323ec48c89f11cb2217a150c63f097a0a821c8c5a510090dbe470891b11fa211472c893286cf345463183911a010a862f886410bee0bac11482510c7e1974150897f0ace0374250836f06ce16e498a83c1053a0c8440285b707f6100c03e90a686cf08a4320863f0942002430d85cb06ce0c8440285a50245172e004834b08950dbe1a5836e871b1e6c6e7436f8be219042fb82eb045218fc32e82a112fe0dbc2dc838d053a0f0607f811b120a26545538896871b159c1618057120a265444b80450aaa32c21b7c5f10c8217dc175822904a218fc06e84a10012112c1b382bf058602f21b3c229045e27f2150c5f10bee08a432082eb04a202fc31f85d90c3a0f0415085b9262a0dbc1b388c116ca1da21b3c5b90cba159c1c6829d01fe046c02b84ab06ce172c21dc8b111ae2e6c444438d8b720d841a5856706420b0c0d8805709560d9c2e58343141622ba150c3c106c20d2c2f882290c8218fc2fb82eb0cba159c12880dd094202fc2ec80090c3a186c150844b098205cc1a180b101660a7402b83210552078c0d7843b0a7a0fec3df8c591c9e0dac768839119190a862f885f704521904175825101ba128430d83c1069618fc32e85670bb218743db853d15da27fc29181af1486008c727838d13460fcc150438d86760e344e782e7125127fe190871513fb0a7408d80bc8f6f002435785af02451abe829838287830d2c2f882290c8218fc2fb82eb0cba159c12880dd09421764004861d13fa0f0430186af022a148c25a88050552015c3db85a506ce10ec0b983ed067612ac22588c71ea6273a4fec34b0be208a4320863f0bee0bac12880dd09420dbc30d86af096a20142d281730a46128400489f3889602f2406c48b090a2702402c009255643940f087a787ae048a357c5a70a7a0804955436f8be208a4320863f0bee0bac32e825101ba02fc2ec931506dd197640982c102362c540e284ee86df16e41b0834b0c8218749bd865d16ca1da4357848513b2243c2aa8ea306de3aca3b4c9a9134e0ba488c8827105a205c38381b50296226407f871785860a72357c5cb09a2135c25580b1139919761a588b111ae232c46d88c10aaa121427e8bab17050f062f885f704521904175825101ba128430d85b906c2176430e83c1022a06c429184b505520b049bd8057087612ac1b385cb1162222446b8bf5008a15541b48cac8b970fb40b28b651ea624644f8855517050d9e1b08367090a2fd448744ab89ae1364455443b918226a4475893f121205945b282e904c607cc36243c18bee1904175832125fa0a72150c99d11822ee44d4427b8bb2041433c84ab205608a413d8361069e00b430e865905421abc2e592ab040200a41e0863b0876188c1c6899d1182213c4d489a109160fd42648f52887723ac477816d087623c447d83ed0e2d0f0681585cb255608040f486790bb20d3c30e865d0782188c1f688ef02da23c447d84d10e2f122c54246af8cf2045417990972555197633c902b0bb218740f485cb25560e3410083c08b9716a44fa43c19182267c4d4896b11d624fc0b284ff09c904162ec827b04620d841a78417001200b42dc861d0b960f0433d85eb0baa174413790710c72094406e834301e202bc0918a8707c604144c2884d131226444c5816b0d1a1aba082c12717de1974406810523690f061b084ab0e2e1da44e088c7133a273c27f8219071a20ac2d883fb0f1e0f044d647698676122c21088c1133e213c4d4816515211c5e76a83691d89) (ReplayFast.packedGroup 6 0xce64658255116e06562f08e44830b08547224105820a231c46d88cb09fa000430e80bf155a038406e88b3046209cc24f82e702b219043228f1f094a234c2ed84871e4220a440187ad08be3914207879f0e7e085c13385fd044a374a082c8db1196000420e8417030a041432288cd0812065412a82a1a06605620cac8cb01c222dc2f08e951c4e09046b9418591b6232c000861d0c82235c0c2822902b2038445b82e30bc228ec4138829102e1b940ca85b90b82491445a419582b222dc46b8483083a06542eb81b5111202bc83a8862830b235c20e88cb0ba2234c2dd85db030a06545b180e0832b3a6c71982551af2090445b418581ba218c12a8c691af10416465848311b61a2427e80010c3a18ec45c82dd020a234c2ed8f21104e20a44168f3f0f42200c37285bf116a061406e886304aa31a413680e6830b0b2c0048279015e08bc44485b90caa059c15784d50f823f6421583e3006a0e2c19c83b91181041646d863b11720b7434488cb000208a44fb88b5055604142f088b704aa094c06e8315063229042dc8655039222c401080ed006e08a40d788af02ea04d60ca8bf6820b27dc45a863b1172107420b88cb0002041407088b7042a358474a845306c23a4a082c61d11b6232c27e863b11720b74339882b0fca20b44fb88b50452120c344800104aa094c05f8aad01ba0c5418c88b31482128432a84b103922d4446281850af20e3445740018c3a17642fb85f104520a844fb8001020a232c46d84fd0d1204d44638483095e18ec45c82dd0ce620b46de84b18012419409188c107c60ff42688a21107d12be24188db09fa187432288cd058a0bac14e84c90812094407f84af017e46b43d94135820a236c46584fd00020a842f882290bee176409a8645058a0bac14e8251024202c406e4135893a1a244fb88b50012187431d90651172048c46082dd05560fec1fe8673119e20fc413882f03fa05ac79f901f026a099444480b110c50a3624184c90d1e3b6a082c5f10bee08a408282f304a2037425080010012048c13dc3cf07a20792082c0010be20a8411485f70012041418a865904a203742508b3902460fec29e80ed0c1904165b282a10be208a42fb85d90c3a041431d82eb053a094407f8121017e03741e089e5126a0b940a587010f6212c4264828c820b04142f882a100022d940b282290bb2002430e864504f6048c83283e307f60ff41a591290986139c2e585070a4e180c33485470ac6081c0e38a77006a005435d8219104e20ac3bf86b10fca1df48f889291602214a3bec9a30f86249235dc9eb132e26a44e7868f0d75141e000800902460fec1f190650be20a8411485f70bb2187430d86550a0e02fc06e824f022a081c4d884dd0efa276c4be89eb123226a44e788ad09061a3c72d477d87821df44b7810111391df63be8f530f37120c3cac80d13111df626a84d11131172e5b2816511ce23ec47888e111d223bc47a88eb05b6121426883ee8a0f0ff41fd822923e61e940d881c90052181a13dc9f71b79041600082a10be2141c00085f10bee08a413d80bf04a20bac1b082d523e60634150877d16ca05944fb85d90c3a14f43ca851d07f20ff430d8f87069600a432a81050e2e072434482190f063d842b785ca8f2b27d42f8427b80020d842f882a10efa09ec03d83fd13e91df6955850787f627d2146c0b1139d09ee2f882a100020a340c68b6502ca27dc11485d90c3a141c1c283e10c7614741fe853d0052186c7c387170d120ba410c827b105a3d8438385cb22ce15bc42c4717869626a44cb89cf0a470cec311450796ca059400085f1054227dc2fb85d90c3a0df432282eb053a03fc09083c1129e24d44f5826305ca1a3c0a5870721022464182c55d009e072a146c3fb1f9900060008386810f064466f400186c617c415089f70bee176430e863b060a0b5418a8319049e0bcc2c68081010e22e446588db118a22d445984fd0ce615e441587e5030a22bc0f684e500022eba0c2c2290362149c29b8257119d021e2c6822916ca021c0d781b1002a149c29b87b7030a0864414882b0eee1f941468927130226cc1f991e6851b148c4958923090a0f9c289418596ca276c4de8935132e27ac0358184810f2d940b2858d13ee141c4ed897d137a253c47d89350556098c0f6806b166e164c80f83131f761df43698f2b029e03fc08080c3115a22148d28abb016200d400a89cf010e217c7c98997051a26a2283c1650d1208647b085070a46172e48d88e10e2e07ec0f9892f051623f2291c06b0af233ba283c96d128223b449381ed0b250c16150863b0be227dc11485f70bb2187412880bf0a0e0c140b28b650a46172c34482e9043220b47b08707029e016c85381e5172e1efc168811503d21c5c3ca896d0b2623b238bc91f0b2623822e5c5d912fa26f44a788ad11f60b6c15582d104c6172c1458235126a02043cd806b1995172e4de816521ca27ac5b38fbb029e016c03581e51269148e18282a10be208a42fb861d0a4626f445682d1022a402c10090e50f6e24d4040806b19dd148e5b285f70452094405f85d900120ba410c882b105a1f94383814f00b63ddc5cb82d1022a402c1a181e9041a1edc0d985270c0619a42a3859710b201844d943058be20a844fb82290bee176430e88b91196236c44488c5116a0b7427e82d10ce6))) (q (ReplayFast.packedGroup 6 0x70601b822904a2256c634824110f236247218121015e02c42eb4177806e0414465800105e218f44e981350c72276400485b902ee256c6348241049221e46c48e45053217d411484a115762ce408a812302f306ac2d7853c82ef09548f985eb096a275c2de8944820b232c00082f10c7a274c09a84f90c722764266841b050a18746a48d431a4e347c09081770b7204120bbc9d9107235440bb895b04aa17ac7d641779aa2349c6a1803704620b84121814b1aa64b5c38085f50c06205c2fc8d4b0c96064c2c891150f7a14c209ac0ff02060a74161889e820b089477b89450e7a491478b8229081a16ec4eb4001820a04d44ed82e903b2089c5b281650002187401b824312b6095405f8aad01ba24ac139815904a619043228971063212941b08179128a0aac0bb873f1b8e040444f8343016206bc20b88f11b9207b427285791e5105e6139815912e2095405f9049015e173c44f89c109aa2e920bbc001026a089c0ec80370486256c12a80dd04e6094c18c831502b21904556892b020a276c1748b650c3a05e4112828b039227542c486550ade39ea09ac1d9044e04145b280010c3a00dc121850704aa2ab406e827302b2094c320864505aa0c5418c83610ae6070452089f70b7219540e48135095e05dc48d857b192905de05f8179106a24ec47f82ad0e7e041c10b873b068606bc47181770d4905e605f803702ca10ac110890310661cfc083817911be15ee1a181ae82f307b427281790aea404a215c21f0d12059415981eb08561d4c0eb9360895f371c2288dc8826b00dc0b28919129e0acc1a181af11f605d45ac8134838303741b080bf006e2d9400486bb0b2602bc25782ab0e7e03fc8d28343016200d40d785d50cd2151c3a0857b0b9607ac0e0872b1ec23eec0a7916700b6075c849911910bd15ee3a0828b1fee013c024853b0b1215ec383882d0cea1c5c47d46758bb619d42b789e68e8324d42ed89308af7053c0b2916703ae074c42f8853085615ea39fc14b208a0a5a2c9c6bb023e164c08088ad0bb6229a35dc97d0bb625da2c9cd8d08a2363a2b9d0e90002141c12a8aad03b2164c2ed893501ba09cc0ac897d0d1a105c3208c7f1e3e094c18c82d5020a059430e9049068612bc0d780b1055623ec2b988ac8b27000420b850704aa037413981590c8231fc78f825306320b5455681d9020a059430e897713de24c434490e920920d0c25781af01620aac47b88a70ae707b42c9810126e1141e0ec800101c2139c27182290ae6127430b83610c1a43a4283460d88a211546a34573882e141c228845506c2351a283cd4908b60d8472b44af929e176c4a542278002076411384af0a0e038406e827304a6056418c8573006e37141a181af1836064447d85db11ed172e48c85db122915ce320845109423c7c20b8e3a8a0f114422d82551ab6139c20b84e3093a08a4874861689cf176c2ef896489c727bc2f08960844f089c257c3611c710f066ac82491c15089e08289db05d207645b280010012187489484af044e02fc55680e101ba24ac139815904a619043228971062a0c6425281230782243c14581c9038e16244ea90bb0ade0f442718e0e87830ab41498e3b0e9e3ca43838c20844f276c174868916ca0594004861d04aa256c2ee89d70452185c2dc83c110f203f425889c1044e251480180af13b22a5444f81b50246207c1f187950f81089e01685b9043a096c2eb80bd0cb2139c11387410eaa07a40e4890f03ea07cc42a802311e1139e15582b312e2243c31d81cb009e0e12258c5b90b92173405889d9128a227c12d82b70e8606d2257c40f04aa256c2ee89d7093a12844e0887913120d340608d570f960da46af860f1ab9103e07880dc878303046a1438d84ee49120ecc00103b23912150c4030b0d086e6ed8013001e3a2c8a88c9c843302c444941d98002076410c821b0542105c12a8d5312b639a422983611cc1086e000821a8433000410c821b846203841c642198c8a076420b810516ca000430e8e69066e130c6cc83c1017e2ab407080dd04e6094c18a840f095e0b544b8897d12de086c10c84830e7a20a441687ad0e0e118486b814e895f103c2618d990c3a0b6c08384af029e33cc383808125be20b41dd837d1cc208647ae834f1352273c19d8e52895f103c2618dd3006e409434e821d044a3b8c7408f0d0c6202f473e85732349103e6e9800f0026394c78d8c96878309542578d5283b304145b280010c3a076425883c101c225944ad895105d2086441387491aa62e740598939055611240a28296878312c432284a50c82076420e81050002187412a80bf01ba09cc24f82531e3e0d8416a83c1006e374c7308335225239a420787970f3e3b8c39f8189042e086c0bc8107000d0f065b283c10296276c4be89ef0e021c0c24387490f5a117c207879f0e7e085c15582968963000425882a185420382258c1d9020a000412a895b1aa62e742588d99098602c409044b183b2000412a8105095f256c0a2844999e644a496f8e6908a63982215c21f04421b120ecc105000208c407081d913b6031c6a941d996ca187410c88271e7e354c20e80c1018e090443c8dc30166251411282211c6610f422480b1265a387444f81d91e821364098433985da416414e41058002236c08283391196095445b85e1071b354c1c5c241006d) (q (ReplayFast.packedGroup 6 0x174c22ec44b07830e6c1a541c1800217640e080e1169a03720e0c5d902e60d84082800104aa070420390990836105c31e845d046e116c05887430782367445b89510202224a3a1c245116e254444981011b1911762ec845d006e090c6a1473f87f20fec2af445d84aa22dc4a8845d12ae42d41fe891d109201ec39dc05f197d117645b82db08ba32fc035873a88bb22dc27f805b029e254c381848506a61eb422e41c18bb209541b0810508aa07043068d488e77018448e884905f61ce610181e083830d8439d810482e7041400081c101c205cc1b08df9094231fc2fa84550cea1ce439dcb5b16a91ce663f84550c2a254c24f834d09421ce46b58d6506d603e45f1473992b211442048d6312ba108c31b85d11add19d625085f506c219d46a9472b86d623a233ace6118fe114c7344455971a115471284531c4d115622a845b1c3d185612182491b7115ee5c68e971aa505ce1b0861502e607042bd8105046e03842578173038215ec082823701c235848948db88c2b0704436861512c209b40828489116e13fc4a981730a7e14e4107818d000215ec293823701c219d44ab90b50afe247434383e105ca0c5c02d81af029e00548ea87028ceb09b41a983e71ab234ac3f6822521e6002c7da464f8c961f2c21182431ad1192e6b982431ab518560b985af801216bc09145cb83c60794101807c8b5f08a42c9c49d0c1e40da2bdc0091ebe17d20b9c105038200240b982290af61646091860520c240da2bdc229046e038469a861906c212745c6834d269606cc258857b11d236945ee457b836612c4472886511d230ec1218bb306d635a20b9c105038208dc07085f50af605cc0d988e511ee177c6a94173806e07042fa8105046e03846a981c10af61644082823701c200041b0802b004e08340d882770b2635642288d5b083648840b94593848622dc436896112a624e411287ed0a52257c2a685810afe2474040895700d6291a2c8c0150bea041411b80e1000234cc6948d2f048622dc436896111ca13fc244826d0e7217ec3708d311f76164410681b106c209dc7fa85d31a5a18dc20d4591916e21248b3891d05f642d4100807d03c115ee0e08105046e03840c6802b096339e42c884b0846f2e7463488628383041400081c1064e0964114827104e6037412a85d90cf214fc2da8237005614c62bd85308b23064469e457b8cee00da2b9c8b3018621a2298c4b10ae6030c4698531119d15ce43f887d0a6314ac6e544b19cf234940ce8d2e846f22bc43280c310ca23dc3798b1c8383000417b8009046e0942082c009020a070411bc40f02450706000810501c20bdc06e827304a617ac4eb86790bb2070411b85070a7e12c40d74507806e06cc47884e58cee2fdc0ce8dca896f12dc0ce81a3199112de666819119b912c6190892b1196402c10682070366275442a807b121e1fc402f899f0ac601542a9803f18c108de1f1823103a2079457681e30406081402d807d11e207a442a89d513120eec13586d50922006c3ec81a6844f12c401b41c1868604120bbc22703c504d60f2892a820b232c00080090c3a04144b881c1026a19ec33c825112b617d40bb80c110f2128455d8123071608dc01b442b813201ea11bc8cb05b6059411b842b0146089c03d892b09630664671442b9c822dbc7a781e3055224ac14981d52075089e0518201005105de6a181350382000433d82510bea256c08289711196187410a894513ee27641138101006e227c1198176844f04d40e080010cf609442fa810512e2256c10a894513ee2764465861d006e347c119811f02ef0594164822f022a02d42dc81e91382134c7fc4135820a000430e825512b605dc4eb81350c6e089c21584af806e090c6a9442b8c3a04140bb89d7000204d431b8d43044f25c44ec82b104aa256c46580c110f229042dc8227096227042eb84d3015e193c44f881f02024422113c25503b30e2c4ad413584aa256c4b888cb13a6049c09a842b044d05de12a895b038204144b888cb000207640bb863713a6049c09a842b8216361a0bbc5f904aa256c4b889d9085625142e982150b7a05da215c9d9119609544ad80c110f217e44b880b3081a27042e8811f113e16ec0808d871b3d07662fc81c1020a25c44658001044e18dc21581d9081a047c651889e83b327642fc81d9128910ae12a895b12e2232c10a8945081a047c44f8101042d10361648fab045d089e12a895b12e2232c4e98127026a042c10bcd1d0486348a0e0c8cb020a25c416d816500020c5c193831f04b208a44eb81c110f2085c4a2826f04ee256c63485f511e20a6411382af055a0ac444f890f13b2071c024828b004a14ec6bf429983da07ec495861513a9089e24a868d22ed085e0e088790452275c3468327062e232c082897105b60004155821704aa09c42ec867911e2078c49581ed1f0614bc4c44217843a070443c822913ae04144b8800112b631a42fa8215026a18dc4ec81d98ba645120e0c22913ae04144b8800104e609e44ad85f5128a085409a863713b2174c2de8d5f02ef38441248e9a826b25c446589d3024e042c6d08d2104923612082c10511960004178863d13a604d431c89d9099a187401b81770382275c0ec895b23e6094413884b504b209cc47889450ba621e415b8dd1092a12da0ecc0370462090412485f51c89) (ReplayFast.packedGroup 6 0x40c12a86190c2e354c11b8abb002a14dc29e80230356079c17d90b50855079e1f1861d0c16079c33e8f05022a0fe41548659045a157c2eb80b100a6072c319883f11ae222483988b08c67059427f80c712be254c4aa8963090a1a42215c201035e408c0f041038a6208a4094817306c20414000867b0cf217ac21586dd020618cc35786eb8402078a357c3fd07f20f8c30e860b232618dc31e855f0d5e233c46088d70a9e3532357c6af0dd61d3c39d891e8e9f13fc0b28cbf00be248c4928933090a0ac434846eb8e7624ba357c4ff02ca213c426885d1096121415888590d23135c347854f21a21942319c5cb0c1618cc462892713661a3c0f886910e762142348c957124e0b7c0b2820d130206bc08a8485002a008c15488751e32097c8ba46338b96182c1f1863302ee08340d781b1022a0054011852705521a44035891d124621a424285130dd63c62348c8b71166233c43182df03e215c40b4825f1e7905de0bb88b300c620fa319ccc1197a330c1a986331245040e0b98361025214c400085eb08561b740828691020600a20bbc06b00c22112081c1290a6205cc0828361000219e42f5842b0cf61b74348802b02ee08a40e0851d08020ff4051809f0a7a1d5408a861b0cb208b42dc855f0bae072c05882d3068618f40b3874f0d5e1dac385810306a631cc76f81751a49040e4c5899512fe24140818aa68ed734e469581931ad91d3e47488f511da23ac34784ab08751a4655d869108020ff429e834b096223a455188ec8d2314f46148865108223a43a1801907f22f945f0834b0d211d0e3b5886488b308a422c4537880608a48aa8ffd0ec510ae00085310bd619e433d8229025205cc1b08105046e2aec00a817708561d0c01181e708b314dc3b141e78e9e22cc45e883f119e12140f388c50ae20d4c0318d0883cf1a3c0f7816b07c618741fc88c1232618dc31e88d71172135c2a782b10ca2207440f86b10fca1f040468d3b08b2079a3a7c3e302ca13fc063891d12be254c424868f090a017c7f486cb0d621e243dd874f12ae0fe44aa919309ae18dc4b1474f8ae214323a1c01507c61d3c8aa86af018e24744af802912a60ff4242852d12ae144c7ce82568d5f22dc78888b28a6304a40b98361020a00043a186af0efa19ec33c85f503ca094413882730a7e15cc0158797018622bc29883fb080623146c0883f117a1e961a98063179d1e5e015853f10ca14c41fd83ff080621d41a58d810cae21c41a98cbb18811df63578743025207040b983610a3a04140008255046e1df413e80fd002a008c3cb80c712a621243d283fb1572255a3d2c95312c214e44af85291ce51e5e28a88b711a622f413087a50a72233c29487971c5d1e961f183fb0ec62314293879586a63e7a3bec2550a7e1d3c3ca80150efa22dc46984870f4a22cc0c18e2f0a5e22f23d2c26105f607940f0858103d2233c29581a70f2f090474c477d802a14fc0638961090e1df43cb891d05f607940f090b50ad21604101895712be2124295806106211e5e00a879705521e7c343831922ae257c2958e728f3f19f408a80a300511e5e0f682e504d61a340b283e30d56407c358880b1602284c424840312bd1df60b28317064e0c7c13c8f710d0e24e43be891c8f2b09543a7853f0a3a03f418b8327063e09e47b886870ec20594063891d12c224e43bec2e50efa24040ba8dd28efb0f8c0e381c90a8e0ebc2d0855f12be18e47ca82ab12a11d8645b88b31e26060c6e181a31c5d1abe3a18129038205cc082800100b6182c17d86af205611223a7c8e5018e22ba3a1c129038205cc00087430c160bec357902b07ae160403e8539013235d425881b30de51d0e09481c100021d0c17d81e503c240ac2c28201040634cc6a08cc50a7e35d40c988af11da01844204743825207046a98129000219ec33c85f504a209c4139853f005612c4470872d806e18cc6a746af8d0e078c8f985f48c1701ec1fe8080825305cc09491928b3f00fc2aac01b0d91133e26784cb11311456243848513210d0e5fd888a8253000407082f701ba09cc12985eb0cf202fc0e0817307c6041430e86370c7a44a43a1877d0b3e0d0c094838304f622841fd83fd0e7e072c3a8851511ae25e44d38e5b122d14560948a430a2a13fc46388c1117a20fc458803d069114560b385151f661ad40cd872d0aaa1d822cfc77d07c60fe41ff84010b961d543a8859f0d5e05943ca860b13921d3c4db46af918e20fc269816b0d5d182e0b287950c1627143a789b28f2b26144918981109a134c1728eba8c170594294860b1252249c3a7c4d30875182e0b282e50c1626b442884d300be3f022cfc8d713da26544dd89e9126614a430543438efa038406e827307c60d0c46b89cd115627b44d3816509fe1344206868d0f72253440185be86871df407080dd04e61d3c1a184ff0eaa234c44488c107f6103446788bd116a153c294832a86871d3c345836107c60e0c13d83fb07fa14e41a1859f1182269449289a312d624fc0b282e504ce07c487d459f8e9e1a2c3ca87230b3e153c328881f00421f023cac68b1296250c45a893d0b761fca2cfc68b119e279c4c689c502ca16f435e43438ba2038406e8273081a1c547ab83431132225c7ed86b70b3d1df6243848313911d5627f84fb11891d3e26984d713391d0e28e80090166)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187442a885910b6121c32688430392071c2a383310abe213c31b885709e6132c18487e91a761fbc2ca830f108a14a47b890b51302016c04e43098452216c243875107c61f0468b8309107609cc13e853f0efa2102326c22910b6216418f856907c600240db81f70c9a217433485470ac616641fc87df0b16214442687891ee2016c286464d8aa20aec7bc87e1102e19343e985bd0b7620f442380b510a51ade20186b684571b74115457b90aa210c428884d05270d4c5fa422b8b72040c1148259063e0c9c00092e50ad20d841f1822b0c6e195420d81c90526215442c885b1086121c0fb82990a562104138827d1092037c41d80c50af50a6688086008527040c18f8327045619540e48637000228cc11487510b72096497285690c3a0a64293853b04e209f413b87b90e9227544b8890f12b60a4c4a24749890e180440388090fca1ba48b6895f20ea21f214cc103063e0c9c0e4841b04520004972856905fa0d8430e8749053209bc13c827701be00ac900805b07c90a6630e8569063e0c9c0e4874902d608a43a882590f661ee424387910532257c4ba89131292177c15582d703ea3e0214cc74904b208a43dc84870ea20f8c0fe87bf0bbe17f4403880b0fca166c29487c311fe0a6449d47c383fa05ac3e1890305560b5c80f47c3852625a23dfc8e50f7b09f43ddc02703651ee63a8896113ce25dc48a829312951e463c8895f12ea244c4a482150bbe05d46ed47b3863e0c9c0e4827104e600ac3d988f51226252443e8175002e2fda3d9c255017e09cc138831f064e072411482590ad207f43dc8791129625dc48a82ab02ea1eca3c8c4870a561e4430047b9805608a419383e311ee2194329860722d20fe402d92ee8f6709c4139802b045209642b487b310ca194c5fb47b38f6621fc24480171f451ece243852b1f221e4687f916c8e9305ac114875107c6275c4ea8971121e07f41568791128a0a4c4ad827104e623c401588790a5605d400b8bfe85270ab40fe816b05ae08545d1874905251e4611489d704b209bc13b895b11e20b5c3a7c52b1e7908ae08182290456174a1f2c0df038223dc47288650bbe03146a941c188aa12c40e0853112c21d3c4af420381be2154424884110760314258410380024b9417e825304061694081901922922c2429b87910a7907363c4850c82e720f4099885c82070004972820308ae16e417e85a50d6e149c129856906c2187407f909925fa0fe42c5853d040204540b881cd03c20aa432c811900b605440b98455020618541f247b1840e3ba23d6c133036a0dcc40e900d10b11ade1fe873b00e6162a357ca330c6e049222bc5a50a3a41721f2c893020a258a169c94d127e23fc5cd8890852b255c4d9896d12821a3c11fc2d70529080e00082fd04a64b9428e8619047e452490080ff01be080c1fd83ff080616842d48763022a05c409c812500a618dc0e582d30166290c22b89d710b626dc4d288a713da14540b584fb07c9115e014836107c61a34357849108ae1eb435b884e88af23c447688eb1116115c46f46af9312145435747ad80361adc34c46af930225fc44b890508af13ec871420380020bf4129823f2402037c8a490990a3a1864972836107c6080c39d845712be279c42c82610bbe1abc85a81e11366080447a898d090e0d4c00d852f1f3d1abe28e861913ce24bc4c686af11ea060c3cbc52f1c5d115e39d851d0c32094c2b4845712c2216c3cb858b12620fe43aa8991048e23dc10381b0848f07f40c1825d048d1e5e42d90b503c2080447b89910c3e00a4296801b18811d5648a885b134a01542b1803f0aa62fd465a845119551cee1fe87390b15115e28e861908ae14ac35786f288af147430c875104a615a41f1873b109205ac8b687e30fca200c3aa858b07f20d2c4aa895308ae09ac35788e488af121c00486010bfe16e4225895909a20cec3dd84571d411d5624381e120b247a4100890111ca09ac50986010b7208bc49c81751bce11446f2473b8bbe39ca101c7510002480406f895b13ae080c47886af81da06ca101c26113aa15a41f1852b03f6166c101858b12560ff40c1898910aa091e00d8b1684071f8440b87eb0002452417e81e123d2080c4878855048e25c414cc2d723b5091e000861d0c72045c4ec889f0aa21f4a11fc51d0c32000417e825325ca15a41b083e300b60f5c29b81b1022a0aa4319916b00e6091c4ad89d711e2275442a8261053214ac3a7816b047d091e3a886af0eaa25844db89e710b613ec123873a847f3cf4188823f18e1091e0b581fb04ba26dc1f18d670d56091c01b473b8e7600dc0b581fb04ba064c0ce8ddb14221dae11d91aa8eab0f8c3be875512ae1dac4d9477d84d6212442c85df0a5607ec5db8e2f1f423a623aac3e30eaa254c4c6876b8bbe1d3a3aac1f906a61b523a7c52b0e7738bc6f7819106211abe47288f711da177c357409d813a132c82146af91d21bcc1a98ece8d230054188463387ae01fc201858a8a6f0f5c0ee809b00fd14c61208ddb03263a620f3ce9308a63a520e0c0bf16b6116c30a8de31d86064c472417393aa21544ec916d113e1f8440b81b48253169429c41038b720aa4293853d035e00541168103020a27a4188885c820b06d426d910a820722544488893175a08547494001800204140b9851d06c2070409485310452) (ReplayFast.packedGroup 6 0x79403c85cf0ac204c42bd829504ae360483984db036a205c37c422b8eba041400082fd04de09440698027036616e40b9809d0bd61b7433c83610106072c2a386550e7e01fc1a1914901fe01044078d810c4a26ec33b8c1e82e71d7404e81050bd61b7433c800105fa0d8430e803500a2014c04183f90fe201fc1159149202e03fc01381b306861fbc2dc81331e0602e42e7817313d227b44dd893311f214ac18647ef9eae3c0a3f5c5bd02651f863f0803b0fd51f8641e803f11310416082863723251f2e424821510951f0e0b584f48c9b23d447288e711c61a3c8f24523869e213c426852310a5167e1b581911c41041604e85f5045219e400082fd020a091c8a4864d0eba002437d805502820c840f1859e8df700241fc807f03c60c841cf81408c9b00041239149013a19e417e8083059a0454104859f87a201fa123c1190c99068e1c4855f069614f40148247131a254c4ca89230a9e060c7158c13034636fa123c3890abe188c123859f10b224bc4af801b03062d722cfc52d0a9e0dce764836b1899091e4f4885d12c624cc296801b03063042082c09d0bea08a436e86790bb2000417e83610a3a1874082818d0f96091c1b98083039600d402983fd012a14f45fd92010c36059c05f85b90df627644f489a71376265434784ab0f850dce30e8001013a19e436e85f5020a091c3e5818d00ae1f841fe853d0b3e15541b987eb808a213a2aac18d005214f43f1830915b615544274309935e0c223f1cc8518f606445e1459f831a00a402b883d111a22642cf88968fc31874000809d0cf21b742fa8105048e0e0a022c373008a210a37dc4db057a4bda123c7cb031a08a41b0851d07f2100429e861b0b72091c028857b052a095c34584db036a207c40b86fb1fe61be648786f91215091e0c6853d05fa020c0e5807f17f600d48a480ff026605cc4f489bb132a258c4998571048d1f2e0c6822905fa0d8428e85470e7e157c2b08401010614f403f861b17f645242dc80ff101e27a442e899512c62ddc4994105820a18f48c947c389f610ea12bc1cb04ae26ea3d9c88b11f2237c1b982bd0f95041632186dd0002187408283f907fa1cfc02981cb0f66016c3e1884f1346269c44c918b0aa20dcc64847c380a6072c3e187e1111a29d4455803f0f951f860e584cb86e61f8426589168fc3072c1b982bd0f96244c2a78c908f9707d44d786cc8f87072c42c885d107a210c2a78aaa8f7f0dcc88346998d32213a3dcc8430032219a3d9c4c32291041604e85f504521b742ec8001020a10042af809b2402037c05f83b511ea23c447588ed11d2222c34784fb0956059c21d43b5841a0ed204dc3610136026404a81af03960c3a082c36100020bf404e86790dba04c403f914901fe00041b082fd013a19e436e813100fe480406f80ed0209144e24285128efb023c0fe81ef125d1be648284fb15890a564468bad17e904c60f181e50106080482d8561061d041604e85f504521b7400082fd06c214741f1861d00fe45243d9811503d204140d982070a4e180c56e85610e2a15ec0b5829504ae2b1c098877d1119095e4ec891705262652098c4db02621be437d86b10fca207c328819b00c6095c045803b12250416114853d111623e430d82bd02091ece1148321055206bc29e888b11f2186c082c5b902091b4e482897f112e2e6c4ca44cd8a5e308a187c8f111be23b414988e8849b08140f1422b85fa0c9c12681e3020701fc900409d8dba000417e92e50d6e08ac08183270a3a002404e805b229248040f090990b160fe4369409d820608a418789e7013a0c7c193800125ca15a426689150392071c2a3803523dd13360818229061e279c04e800105fa4b9435b85690f66269426687f122da26443de8ee10de51ece01f855323dd0c3e00082fd25ca1adc18783890f660f5c20247b3861e0e2400082fd25ca1adc11581030a3a00248a4920121321b4e1a5844b01de2cbc06f430f861e0274081800105fa4b9435b831f064e15a426686d31212268c0e481c70a8e157c01a8a330c6e47bc02d902122911b4e3f486d30fbe1e24114856907c60fe43f8858b1ee2016c3d987bd0f2223c23d9c31f064e07e4045808d006a006c0e38904899b1f8440b87e90da61f7c3c4809d00020bf497286b70456040c114831f0ad20d841f180090c3a06dc0fa84cd07f21fc42c58f7100b6022c0468035007600540d9877d0ac218dc20d87b90f6605440a0888b0036225a3dcc989003623c23d9c255036607043c8c8ed0a1a23a23bec001001219a45fa8bad0e9305048d3864d822e190a266c1b70012268c02a85630cd2269c2a882bb0fa6194444c84cd234e2682187c09d00024b942b4830f13aa45b42948988861f027400082fd25ca1adc1158103063e0c9c2b4851d061e19343a481c9038e151c198917113451d26489916d0a522412326c31f0ad20f8c00481f50c9a45b48b88f790a52151c33489948c9b08a41f189a307f21fc42c589b3131a3dc41a9805b0daa1ef447a430f813a040c00082fd25ca1adc115831f0ad20c3c3268389063e0c9c004874922e2153c2a381c90cd2245a3a4c31f064e244c4ee8b3d039119361c48009036e00fc02a85630cd2132e4d78c90861f12948c943099226153c48b409d820608a43a8800105fa4b9435b822b063e0c9c2b4851d07c6)) (q (ReplayFast.packedGroup 6 0x240918615018a184c6b8851b0e1513d60b4801504ee09c4114825913ae256c4a2890f12561a3415982df03d61aca1f2c96112ba255434684f512ad0ef61de831f064e072418b809b0002002439b8669013a091c0a0815f2032048c5848035208212045a2826f0d0e454c025802f1082219446f88e311d207d42b241c181be480402d901b0ad217d429d83e51fca00940e0820287cb016c80d85690bea14ec2c58073004a0f941014737813600243098122805f00ac6c0802e8e6b1cdc65d87348f6721f4433855111051bae03a919e82e705cc47543bd877a197613780b68c2f014447f889111c625244a68847007615443f143bd862e000458492b101be0c5c000816100b6026c00481231eaa0c7c19381c90452187403a8051004a184c05c8669088a14fc1dc85b7040601142aa87b311d50c3e4a28939020b185422a40a1804e0d8429f830f1b021b2204ec31f062e190431f811d0539026e36e809d0002041411483bd013627dc050853d076a08340d780990ab20e5e3e180b685270a4c43a40a1813602740008105072e0ef437583fd0f6e08a41b0851d0c32186c2fb86170cb20bd412880d3022a4d2c10480a1041a0674187409b813a00040828397077a1bac1fe87b7080208a4320863f0abe0f2404d8099031a181e29e819d8bce17146e0819d1bd90ef6000809d020a0e5c114851d077a149c30c861b0bee0bd412880d30c2e209c40f86410c7e2034285865d00a601149a585550366181c432481f8002027428e810504520ef429386190bee0bd412880d3103d209e000809d0a3a041411483bd0a4e18642fb82f504a2034c1cb83f9101a207e4fb8f8701752036320863f023a0f2484d807f0fc30c840f14617a6ae1f849bb43bd877a0e7430b47e18aba190431f82ef023a204a30bc3bd073e185a3cec29b040e190416781148df70c5497f4617877a0fe4000809d020a0e5c11483610a3a072c2bd86170df60be4098853d00520c3c30c861b0bee2074128829501a600ec6c089191226242c2b68c4e8df700041b0809d072e0ef41fc8617039615ec004807f0df600ec14a87c302820c540af46fb8f6e246448789131216241447e84fd03fa31cc031879c8c2f185c09887b71925185e0e5853d00520c3c63c8bc10322320a1dec001013a04141cb82290a3a187437d85f70c32185c9ab880d039620740228c93039601143f083e3103e324441389eb13aa21644c689a312be0ef4451868909fa05ac2428a3b09b23f7a413c553135215bc492481f8fe60e0a3f0c5f71232243c48989010bc232dc3ad856d0fe6242a022c7e1008a242240ec0090f86050432c82c30c81203602a8053059a0724103853c900f27dc05b47c38232045c32246fb8df60e0a3aac2d1016d1bee00082f507a24bf40af4397879e161a1a1c3fd00521f0c4324105813a0d8400085f1020a139c27183430b12161c1eb82f907f20ff40f091e9215614e410090991ce61bcc0d389e70eaa275a1a1c001013a17c408284e709c60d0c73e83970f6e04c429d82f903c60c9c04181e50a3a101401480fd20221bec4038e730de6069c4f7856d13cd201e028889b10a226044db89b3121600ec2948cae872f17c427384e3068639f41b083bb07f20e5c3f9c07903c90e5e29c834b09c617c41cb8e2f1c3a38941b487ef932e26343ddc56f12450e5e27185f10f760e5c6e947bb8a72138c2f88e72872f14e41a581930de609f40d8820700aa158c3ad8bf5072e394a3adc919122615bc47e44e785ea4292271c4e709c6275a1a1c3fd0dd61edc1a1827d07690d0e29c8343078239ba1a1c5390be21d6a082c09d0be20d84000810508020ff429c834b0b0e0d0c01586eb0f6e14543adc8fb11ee23c437985db1db91bae17c904c8a2b179c28a465781be14e42f888f710ca1bcc2738c771ae9145639b8dec8687058c10681b301be06c404c9256820b0d0c08244e789ce276c2ee895a82630be437541058056027408281310783069c4f3852d1321069e295852f131904c604e802b020a360429d8c22820b14ec2f888fb11ee210447888650de623a42ed801918a50276000800905fa02742ec86790dba04142f58131078240648a48a99017e410428a81a70776195c03f81e301060c840a0839f00a91be61368b1c8b8b300c2e28c148caf0eec6d84515868608347d743438a721eea0d3c1a700b60f8c29d802b0df20d0c03f851511ee210447a8b9f03fa45a21a1c0790685145602d836107c601fc1fc834b1bd6145442686ef00b60f8c6f58515109a1d6c33b8c108a2b09a40fc808d22d21b3c4eb86e50a2a03a20d3c87910fe21f443a848707fa14e4013883b036607f443286571b0209ac33b81a68f870fe4303cb9f0c0d1be629d83fd130226dc47684cd803a1332312c52b22050a4e43c88710526219a1e0c131000204648c94343936e21d44d988ed04d614ac58e430d91ee210443288eb11e612543e14131813a04142f586dd0a720f04098422d98e62412115c6370c7204920dac01722d105ce47a855311bd01163f08045111904c6894810500020bf428e80090262112c05e826f04a2034c81b4131813a04142f5800105fa04c42e986370c7202dc0928a98826316e40b9875d0dba027408285eb0ea219e400082fd06c20f8c30e826f04a2034c01381b3045608b408a82130172) (q (ReplayFast.packedGroup 6 0x23d447c85b5172a1c5447144f380b6275c4c8897713da0ac427980e70dc21b9c3c486b10a361fcc03a893110b60fd400c8a8c8a3726444db861f07ce13ec1e144f384ca09a44a588f7016a1c5432781b1002a149c29c90010ca1132614e82c3057e02da222c43b0e6602da21dc00905a202d408a8141129607a404980350aca216a214c00105fa0c1404e809b0012048c07d831d09ea17d454c85d9017e120481b85b90ba218dc70189df139213244eb84f3081210a2133c001060a027404d8009024603ec18e84f50bea176405f82668853117c21487a10f55099e17e8a9910fe1a3443c91490012048c24084a310e21114221851b0c9e009c9a580cd035619ec1448539022a099c43a8f3310d613ec20688830876136c430451b90e221fc015853f10ca14bc6f986230dde1b1c435822f248a02d47ab871505520b2c0f185b50a351b1e3b7822506d63b3233dc871002a009c9a580750a4e21d41f387948c9f06bc0d9820f0a71146e43f886910e22184432887d10de1ecc0b383f305b23e5227ac2fd094217ac58444498002027404d8009024603ec18e85f70be2034c1aac49d0f490c761ec859681f70c1404d80090246000480c815d25b6190417a85f701f63914000809b0012048c18292db203219040ae831506320bd432291290cf60d541be80fb0bee13d47f7834b0df60a2c9ab8037013a0004182815d062a08bc80c92db0c8a129417a85f70c82191c0ad805b0892146c6bc8d731272193c18e4449848211244ad44f580a6071c27a40fba03203ec36384e28cf740640ae82f50bee0be418c815b0012048c56c83831f263c943db8e7d01f61714271439792ae24742bc8964860b00041cb867b048e0c1497e46c7893a209a33dc80d072e026c0048123013a128424f86c71eae00b42e880f10f9e1bec115867b04a21dee27185308d8f026c00486c702450e5e04d800902460e5c078877a872f0e5c3bdc77b101b026c0048123013a02dc05c8443248a130c09243978ef6026c0048123013a0004250849f0cf60f643e7853101f60bf41cb453189421a5c29f867513ae256c4c488f11afe14bc2988e2e8cf702742f8867b04a217d23bdd2b101360024091809d00021f0c3bd82fd022a205c2508b5704a205842fa86870afe203440fc0f90d2d1cd639a8454902f00043e182fd013a1dec08a8247022e0464958809b0012048c1b0881702a201d41288027103e128c413c9f70175207e17e849d20c21a1c2bf85390366203240bc09d013600041f09201259a0f6406f480d80ea01e410947a58c0a40da3bdc2d1048d1cde10481ff00fd1cd630a872998d6090464e41e78482079a363c49f01791ace0ee90768d5f27b409988a68caf110c251465181ca1be437189ed114e205c26d86508ca7075c01b460d89923b6a2e2c49d0171165e07880de81f7176425084e709c5027604e809b001203ec091409d8452026c00481230946111404e43bd9b0221043298864813b026c0048123244202720e7cda518e223a204ec09d00020c5c18f909b161209bc11483bd039e026c0048123094613a420e82710a7e00ac1b0815d2082057c19390bb0dd60f74343906b0b6a191c3578d810e6a2ffc3b78bf918a2311c62986a9153a253a27ac045192d0e5e343860d24010706435887710c22a24441409d863e0c9c0e080df04de027478181c6813b08a41de81c101be09bc0e7809b001200040918481064e0e5c0a8919f062e078482080bf0a7e00ac1b084f50b6a02742c6859710ca23c447488ed11c2210400c87a48b2f073c07f80010d8e36042cb865706c218742ab8637069616744c4899112fe262c4c084fb0d1a1ca22cbc36118821dbc385409d800215fc97e8557013913d6004812309020c9c8cf831703c208a429f802b0a8e09643578d811e0e3c5407486e70fca13d42b491fb0f061cd42cb44f587c21a1c3db85c4838308a41cb853f00560d841de83270136002427a81230946070413782550cf216d40e78f03088a02b43578d810e6a308a357c53f0056219447188e90de6210400c876e8caf091c05b41cf8caa174a0e0c00109ea480418b82290bea1a1c2b483970506026c004812309461074240805b0a7e00ac84c83bd0a8e0c7c193861d088a02d435781cf1fca15fc1018561038e00d48f789d5038223d20e7c5f50a7e00ac1b08657039e219447888e911da31dc55141cf89623c4c6388245265a09047178e1d1b86389481c81ce8caf25844a9895b1126255c4b1868d13f113d61cb83bd062e026c000809d0f8619540b082290be2095405c84e30a7e00ac1b0844509ea01d435986571b021cd462944f5845217c412a84e30a7e0c9c18b84f500e6078c2c386b38516155c56e804518d632bc63e8c9d19724ae464344f5845214fc0158361064e163403f854d0cae1edc28a4397800209dc27a83968c1b0f7495844f580020c5c11482710bea1a1c06f92012036016c2b48277077a096418f937903661ef4886807500e610fc27a887910fe21c4433886b10ea21b4434868d0bbe0d4c28682b305be07ac5d8877a89eb0c7c1148001062e09c42fa8687077a4de43de80df240206cc886843f00e601d400a809b0012048c240901b00b615a413b909904b213d4359895312ae0d4c286878d0dca03a4224860d1cad1ace00083170d0e480480d84550136) (ReplayFast.packedGroup 6 0x6cc1de802f08ba19ec47486c1048d11761ff828b00a90c361de865080232bbc01382bd075e06cc1de80090022048c18686dd0ca110ee0048123156a026c972847502c10f9636e8122861b0d340048123005e06cc04e88e90d821b74123402f83662fe461a88e90de641f47114011804e0af41d781b3077a004401785d10c6e0c3460d43af8fae1c22186c4810a3a009c04e8c23061a16c42bf8386861b0f04123c1b310ca239447b86f304da1dac608402f8a3a014415e82c9013a0004004871520ce08bc936824704ee1f5c0a085b7075e00bc88d4011869a014415e82c9043a009c04e8001089a00242a3802d0e2a08bc13b87d7075e05048d380ff048e191c00887331b020f045fc8c5117fe30f462384230d510046240851d004e1fe4000844d0c3a155c2da86790afe16041af83e500fe10ec008830d1b022854386806310810c361af80271c1a28dc1868c0b181e306460b907f18190c361218193164e0c32008c1cf185e30c46198bbf187230d400884231b6d10ee013843b08ba073c5e6445d8486335c66d8cd917923324670836b0a9110ee0138d1b17aa34346828d0b19a63604703442998b6317c1218c64875f00d409b815d02be11b402d8687075e15fc32d43b38516155c02a43af804e1ccc6c083c1146e3c3a15ec2bd01750bbe29c87bc857b000402882bd0232067a15ec051057a0b44000800905de137405d8535075e0bf4322810f073e195437d8054875f000415e805105a2137405d8535092e0bbc004815d02be0ebc334810f06621ecc4f18645080a112c1eb847325c90ebe00082bd00a202ec29a815f0136057405f849705de009c04e85b90caa10f42e484770bb217cc33c83af036604c4993807e875f02ec01382830a7e0ebc6c08bf9076621b4437821510d50ece99b8991092610ea1d7c8651c0a23da15ec051004e000400482470176125c09182bd0ba608a4177864105fa452422485e90a6e18640d78ee885df0bbc26442bd8002002424b8123048e043c31f864305fa1322087c49708b9014605b810f00a2014c00482bd0aba146c7f642bd963200d400080090c3a0ebc07f84f3221e0bf405c849702460cc41fc82bd24da48048f48715017e162c2dc92e508521abc2ec8e04875f000453486410c86452415e81a101710af61d783f90e6e49b2087c00100120af405b8a69076640a424b8123021e190c22ec41308b9043e0008009057a02dc1d99029092e048c013809d13ee0b2c833822f0a8e0c5c0af87b30c3e1ccc1d68d81021e112a3d9c3fb0b421976126807e876702dc28d8001076606dc36482bd016e29a4013865d0c82190c17e91490f661f4c2e886dd03411f4e00484990892048c2c086328f6714f436385e926191dee11484990ef51eae114877b9bfe186a32dc58100fd0ece32d83b3057a009c04e80010012240448288430f72097c24983f50ef602dc32e88df03f240a47cd8497008a048c1ff86c70a7a46723bdc0270ef6237c32e80b68ef7151c421890507ea124c12f87b9000200240fc90291f3603ac24b80450dce048c3f283ff2012244a364c00100121954016937b0ac2125c064465b857a1b2405b43b3857a009c3fc809d0c3a21b4438883b10c20ecc43381cb0a8e1b24435825b056a1dec0e384bb063e196c43781af11060b5c432868b0fa607e484e477b83d2081c0ff820b10ca2dfc7f0887c8d93072c00482c7038e0c6438a81ff0416057c016935700fe110c83243b390e220ec1fa8861004e1fe401d80b70cba21946c0825d0765197600482770c9e06bc38a85cd20510af615e84f3016d0ece58986c8857b03fc013809d0c3a19741d982bd1eaa193a3b5c24104863f2215ec0270ff223dc47288e910ca2104445868d04da00641fa86c911be0af40e546c9857207d401d808f17761dac5df42bd8a8e0a2c2ad88f911d6135c15e87d3007a470a1d9c65d004e06346c0853f0d921dec3d5852f112e213401e803b12fe0ecc48247ab90b6229c01e803b134a0ecc48a479592c214bc4a9477b804e063429f8d8118451976013809d0a721b1c2a3865d0e67009c29c81b311ca23a443288410de623d400c8f97182230d43f482410dd23f3a363c0270a7206cc0e586c711d2219446f88410de6222c00c803b17811b1e29c867b804e19766c086518782308a30fc55f26ae158c32d81c70e2a02da2e7c1f103fa21122b2c90b122615b448c44f393ee08a4000910f09e6301a28dc5cf017113ce2e689f7048e02e2224c5e90d0d11164d288990fd6269a186c30d11d910a6441813310c10c760ad92011536424207dc2f903c5027600091a301b209542f787c305ea0944139865c81370f541af40018012000404d809d024603ec250849d063a0c1617a87a504a503ee07d830501360024091809d000240ac1ec831d01e203e480c877a863b03ec18280010ab2037c1ee8267a0322a940ae41a7a442048a07dc3610002027404d8009024603ec18e85d9017e0c14240844905fa452427a85f51532099c214844309e618dc0d384451321069e37c8527269606cc28d81a70de5146e2d88557070913ce182800108920bf430e809d0136002409180fb063a13d42fa8a990992099c21484432292176405f848109e609b437c80e70a4e1ba49a581b31012146c4ca88e9172a069c49e87150b69146e29385290a5e)))) (q (q (ReplayFast.packedGroup 6 0x23cc27c810b0f3104ce86a911911f5013e026828b11ea210400888af005a00d400085470386195402788e10106079418b805b0c361bcc867404f91ea210402f90cf00521dec379404d809e013204ec07d03ca06741e484b71795013e00483e4809b0024091802d006a0044000861d009a1bec04e804f07f201f48f4858b058e08a422486410f3a1edc40980290a7a03fc0ce861b11f2222c2dc8132858f0fe42c587f10a36068e10387bd03610276016804d0df6002409183e3006a0044000861d00a60b340e481e9064e081c0ff81a3056e1124206809c856f18fc2858640813b0b1c03d853b0ba60ea426582b7013a269449f852b09b90ade3a888cf13ce21644a489e902ca0b94135808b056e46aa04ec5d3013a25344a5854f0a56343a04ec4dd0a56216c04e89ec89bb33dc66682251a25132e48d892f1266211404e892487530c74329891b125e24cc492893112460f0426b854f0751068e008802d009a014c16681c903fe01ec103832703d21bec0048123006a000430e87b10b16162495583d30f3e094c7b9847d081a036c05882c70a4613cc0d188c100be2492163c8af1082238447c88eb11ea238c02f809d856e153c366404d8662157a016c0110012072c04e855b0aba0134163802d02461cfc03e858b0d7247a2016c1cb0002125c24d802d08ba02e438a882488bb48bc00042c7841210fc2658825058e1172026c09d000213742e6804d2486132a2e6c4dd013a072c2ae8011000200242e6837d0c7e190c1788687010601ec2cc44dd839602742ae84e11eb6137432145cd802201f40f2809d039615742ad80010a7a146c11484990c36186401685e90b9a137431f451b8a360c722ccc3f907c2152623481228a3700a429d807b079213cc47088f50ae223b226ec09d09ba130c3ab44f387820dca26ec45d013a0e9c0e544cb813a0024200812288bb000424b80bc813b072c0008009013a0a2c1058b150976209418a86430c82132c22e840316f6048c0d087ce89971604041445d8c820044000800900f60e0c39f857f02460f842348686887705dc462885100be249a04ec1cb0abe0b3c0e3832726ae0004004809d056b048c29a823f893640da04ec1cb26ae157c16781c70e2a081c0f4831900223f1c04e807b0a8e00241f1851d25fa204c0a080290876117423a84cb047e20fc4228859108e059416d86530d1e13ca11fc54702d608fc16d805f111e246c49782b504c63dec2968922847f0044000861d119e22d434780b7047e14cc45b44cb89ba05ac26588cf116622d4347865305b213ce13182ab1e76166226ec83f020220f2265c101103111d645c884b00be247a22ec207179614f425b443b915e210447088eb11ea238c473888b00be0aac08084d9007a441a1e4c1770ca6249a043c08717a50e6603d80290a7a186c18e90d507820dcc329891b1246211400d876e86e712dc5e8431d8a7a00a418e83c10bce37b218ec53d00f622bc42088e10de62ef2115c0110c7218dc0934097839602742af401186e60044004822b063a000424b849b012e070608c80b8825f290c0e080e50dc63cfc3bf812f112e22641cc889c812f000424d84990a3a0dcc04b831d0792004451f815f2292163418b83190c8202ac1c1934b1e4a14e21b9c0110512130c18ec011000200241c383fd0246125c24d80b9001200040088097070e0ff4169804b07090b4e091849b215d091e5bf8036812f025c00082470936125c00880750172012c1c140978002091c24b8499012e174424d82d3063e40da169c001048e125c04b849b017200243a44171839e306a04ec2cf087d025e0088075012e18dc1c340978002091c24d8499092e027401580970a72299a04bc011013a025c0008247093600ac03a80730b1a147424b85b50b6606b40169036813b004403a80730b1a0004123851d054e126c24c8497013a05c410885b5057b0ebc05d41718be616341af85390f6e05c2123c01100ea0024115cdb1024505c60d9851511f6239447b86f30bba39ca017c53907820dcc3114011813a0004004861d0022035424d812307c600bc0b8824700b6026c23c847d0be619e417e901901fe42a405982bd063a01fc1fc843b04fa06cc0d880b1205a0054103805304561a642b1804505a60c24222cc7b19360894659443b816603fc000849b0c3a00a407e80b1064e0c7c029822b038e159c1b78617008a1b4c59184450aaa132c420431d81f604c4193802901f90af61fd865c848f00bc00080110936035404e831d240217cc23d4171805e000400480110936048c06a85390a7e0fec2d2835f026211e403f831c805f000400480110936048c06a802f02b60f4456c4089908e433c4a4402f8002004406a849b011200bc4fb8abb005208a400487c3017a17247c381ab02e21914260847920ae112a017d10f005d022617e843b00a317a423e402fa0324b6c32040118002002402882bd059202d40088229093213cc4fb812314d2190417e8449229214dc08a4011804e0af41d781b3077a0144164809d00220c5c18c82fd045e17cc016881d0df60154843865111ca1bcc51b4011804e0af41d781b300a20b2404e800900221f0c534814102ba057c3208645006a02fc02d802f02461204044867b07660a2c389837d00a902261de886511d2210407283f51fa20222017c34d004e) (q (ReplayFast.packedGroup 6 0x15c447e88b31262247415681f702ca140c1708261042a0c4c7e1891b0e0e21a40a680af0202223a10fc975123e15c44b6410f802202040008229180e04ca017c32b0022000421d810f005e08a424c8c070c360bfc29e820d022900be087800900020cac008843b003614e4017820d036606c40118277043e19a42b18f93016d087e008800100360cac21d810f005e083429c81b104ee06cc0118643043e027c274421f834202ea017c53906be05ec21d80810012068c1e4821f0b8e1c5406d802b233e063c84982c720be419c49188e1033600ba087c0010656004421d835f0102006c18a8321063e043c16582c90ac2190c32084490a7206c40d183e508022d7c24d919e87cb015c737865311fa249c1df8bf4821f0c7c0048001065600440bd801b043e0f9424c8c0702461904322810f200d0f9618f83210a7206c40d183c98792194c73743c9923e325410a8dd8876348bc09143a98102015c125843b008a10a2195c32b002200041918383070e18f418e87b707fe2d7a195c011010200041c18323070e18f418e8b5f080210ec677431d8932126c2f980db0dbd087e48d894100d622d20e2c243048a34fa0bdc8b712ae01ac48e402d8932048a00dc02d003605ec04f80490002002409184970f9d05ee0e2801b0e2205ec016801b012a01240008009041505ee0bd81e4838b00b400d821f03890b1e329819d051723b403588ae843f00b400d804900220004004860b0417048c0ffc497204d07160248209114202aa027c1b314ee08a429c404d86be2f2c0268ce706d63392026c98d0ae2260200dc0110002006c28e84970932126c013804f009a0af40e8807b03662e440bbc31d0346194c675404d8022013c0e8807b0002006c24d80270932013429f83bd1846068c0bb81b988762f2a0bbc0010036126424d8027009a14fc24b851d005a0a2c10585b70afe17442ad863f0c82014c2858089862e40da027c0010036126c0138499092e14740088089037201340bb853f077a013c60841b9804e071429f83bd037230420e2c0270389022600080890035071610381b314ee3da429c8317051616cc12689330a8e2114491892910d2246c00c83b0837314fc09f81ff0b6a068e1e086f2809f013c09f83c10b0601f40bd41778002006c24c849b004e013429f8011077601f40bd88e102ee04fc1b9417ba3d21ae433e828b0b0d04fe49189310a5e2382044c49b004e14741538499090204fc02680890a7e0ef41dd8c1d06be10d209fc027027e081c0d98a771ed2149c29c831705161c3c2d9824d1266151c492891b1262135c195413f804e14fc1de8c2317ee30740c984350de6082c8ac40898936009c24c804d0a7e0ef4611804f0cee2fda027c8ed11c2160c379404d893206cc53b81970a720c7c0dc401b836e0044000844d00120134323828b059e006c027816d011207440ff91e90392206c32a83bb156a14f429c818d0bf2071401b86d11c7205ec72f40898012162c2c492ab02de41741fc87b126ae0722027c0110346022402781d10ca601ec665404f81120004026828b003600240278539059e14f410381c9045229dc00a854702460fe41f1818d0776149c0168035089a04fc0f2832d038b371c36880368113068c000804d0516006c004804f0a720b3c29e8207039219547c48229180e00b40e282d514ee00542a3812307f20f8c4fb85f9031a149c3238035036e0044163817b075204fc7b581e500b60224787821f042a08843e58f7b12e904fe4978845124a173c09f8feb0ef90ea60e8865300f633c2163c009058e147a186c8b3125e211449a8923124a24a4282868f09161f9a163c00900020eec008844d0c760bfc0e881e5065a00dc3688e3883470004026828b003600240278539059e14f410381c90caa3e241148c070a8e00b409181c513ee06341dd8527006a004422681a300b6182c196808903a2373c71882c70da23a42163c2251cf5068e008800903ca0bfc31d851e82f708942e1817a809f004403e81e508760134145804f02671edc677404f80120b1c026401b83460134145802d006a0004004804f0266006c18b86fb0a8e19542ae861b1eae0c3401483c107520bb417981e505f61914898805b065a022478784770ede104c6388523042a433c4ba43a98052067418b861b0782004403d839909e6308c31c82f70ca611d4638891d042a246a186c0110619006e099804f009a0a2c008808300360c36014809c8037004403d80090052048c0ce83f9061a0ea425b8653108a006c49143a98696308c1e082291f0e0de44678859134626344f589c50a0a1674344848b06a21f9a1bcc52d0f76265a186c009058f18dc28f4133809e0134145802d00220004004813302da47a42c58589255618dc0b78029156a0fe423b805308321afc058830c83870ef4611416d8f4e01f2099c569009e0134145802d006a004400080090c3a0b5418b867d0df616242a386550aba0bb4179861b0c8a17cc0148ab50782048c23b83e30826148c38b81f9011620ac35887e5011e0de400d898c8117446433888d30bba22da027c04d059e0a2c0168035002205b442088f503fa022c0ff81c90a8e19542ae804f11d615a469d91ef0fca016c8f48f7125da0bb47ab864c811723d41fb81fd002222bc30e88e100be022c3658f611f7604cc31c863711ce) (ReplayFast.packedGroup 6 0x47e424082b911f6259444280c109610ae60b282e92232053c41486e50572030464580ea85732194433886f03e60ab4362418f82ee002400082790056004404480db005e08a492082590ad2006c30e88b1115e234c46d88b710c607cc2ee82e302d212543628f4305760ab415c882911ae22e444488030dca419c31d80b51426039c8fc8419119e063c3b044c188ea05348b982e112c911d638187070dca20b488c89ef12ca2214060849501cd11762e08810838723f4159891a82ef00bc00081c309362ad40bb800902463ba459c924108930c8c23b44238052455404c873a875b16241fd858c856b00bc00d80090c8219a42d0858707f2158a0e1c1770022000406d81c3206e125c017800100122ad4091847d1dd219e4898428385a20ada0e1c2290505063e2c186de82ef00bc000800902ee0c5c33e82f305d619042c4858d07f60ad20bbc001031e1cc40bb80ba831f00ac817913682ef000424b80090a6602dc0bb8323089505de000802f02ee002482f834b031e17bc15b82d10cd20eb4153418f88ee00020bbcab508d211ac12a4093928215e448d402f8012024c017808908ba048a049c093064e0c5c0f1802f04e609c418f808900023e2400d8011001200ac29f860b02ee19a410f818f0ac60fec1de843b013a2f1c471810f11c1063e2ab83f90a3505de0498317000200bc139915d02ed024e000802f22ba02247c4801b002200240c78319064247cc12980d708da048c0e186690125070e18c85ad043e158c3f8802707f206cc2e5851a831f00bc00d80010012070c08a82eb0c82191433482b50846063c1af83f907f6158a211c51d0112006c00080090826130481b80bd02824984299418f8a3a063c1278476879314140a741c3805e0224000831504a2035c3aa802f062a000412880d702ef0224049c2b7016d0226000871504de412425a822f0bde0b2c320402f80360004004802f038605dc02a83fd0246125c24d8089017640dc38a8277233d0226000802f0012006c0e1817700aa0ff4091849b00ae02241648b70811305dc0048001005e006c0e1805507fa048c24d910d012605fc00880db0932015c1a58089022a0f241d78277026e463426485630346091c84686870bb211a423284230962102c45e80c112a5108e47288af11ee030437c440b803a1b6484a8c46879300bc00d81c302ee0154000800907fa0ec2044c17700120004017801b038601541fe81230936125c044417f80ee07920bbc17f02ee1c5423a81e30fae411a0bbc001003600bc0e1817702fe00241a58011016e02f424d844b0246104c88883fb0ac60f2432186450cd20bec3f043c985da1f8414e417f82ee0024000802f0386006c008817f002a082c1f183fd0c160114649821311fa223c42287791249084e3298c5c82ff05dc0e18001005e002400d817f079207fc09183fd07f6084a1e4c00907920fec8c68123093214fa1e4c5630a7a1dec1e481a307fa011464743c98012048c056849b0d8d05fe0bb817f1fb63d540d7417f8022070c0bb801b001200041a5831906420c9c10787150c9e158c24c8c070cd2190414e911113e505de0e180090002006c0bb817f0792193c0d78c0708b20c6419082b70ac619a2186c201035e0c5c0f1417f82ee070c017801b000200240bf83fb0ac6102c0d5830d0892078a186c00102ee0024017801b038605fc1fe802704fa0fec2058539180e147400a801101da02c4265835108460c32265c001064611e2211c3fd00f60fec2b18423192633bc2148dcf091706fc73b44299162017c421442387fa01ec32983cd19cd102e0bb8009000200bc0e1817f07fa009c13e842303610f9649189310a5224ba1b7c8fd108a00fc492417f8246125c24d8027041a05fc07b432b805200ac1fe8bd682ef0004017800907ca05dc24c861b02460fec29e41778012000401783e50816070c00d80110a7e10a423a807b06560b24168836f0ace414c0bb432b838600241954475838600bc00d80090faa078c2b18449862a19a435c44298012070c211c3210655102e1fe8123047f125c11f43e583860f26004831f06574bf40a041c3800200bc00483f90246125c24c849b065640dc05d832704ee1f5c2da802b034602b40e1432b87920004017800907f2048c24d8497009640dc0088317064e460c19543c9800200bc00483f904150cae00080090b320df41d5868720d100be00d80110002002401781e50b9601f418a831705da0bec35c86450cd2087c09181a1047d087e201908a821f484c113402fa56200440408001001200bc087843b08063c2c10881230b6a125c24c849b0a7e05fe0d69036821f00440408ce3065600440408cef021e05fc459891d042a246c01b8cc70482040465f888f015e036a0bfc011000211346788ccb198e08940c1817f0aee15044628ced06460e0c08591fb19d20e2467284230815060e19b832319d105fe01b8ccb21ea1f1c0c182411df632fc0bf80db001648ca087c837123e25b42bb8cf11df2332a017c32b0022020400d802f021e10a41f28cef043e0f244938957042a00dc4a0818304ee23b2214c0110102338a1f2c32b005e043c0088081003633bc10f83c9118a255c10a8cc71282040411782c911350f263a883c9119e279c489895f125e059428182e104c20ab40f58313006e1c1c120814e8793))) (q (ReplayFast.packedGroup 6 0x24bc4228553007e1f8a07bc089001e002407b8123079e073e1fd853d07fa00a41e881e511c224bc491852d06e503de07b81cf03e7022400780110012048c1c18401005214f403e809d03ca23820e7c0091de903de004838301920e0c1c4800f005e0044000844d001243942c381230cfa10041af84230a7a05b423b80e70872068c5e88d071ff633fa073c2291ee5026e46f890506e612dc2ce40898012074404d80891dea162a044c009024600440e8809b01020224665800f005e006c364838307fe100429e8029013a237c47688f5037615c418d8c62813702240e8800f005e006c00880010012048c364860b07f60fe429e83cf19d6068c19180f7079a11dc2f48cef06f24352044c1d1001e00bc00d801100021134004808902461b2404d83bb07a60ff41fd83f900523ba402a84290b124aac1a58bf50cd600dc1ad87710ff6039c0c1c4351839039e1a583bd039e0a040d1904b1ce5026e2c58403087502260f18653001e00bc00d80110012048c364808907fa0fe402a84290916324a044c03703c6194c0e8843b0516100c0c9853d1cdd003e04d81d101120044000844d0012048c30580e70646147c25284c3001e33bc2b581830f9a33a2007c3230002113432981e31b2a399c0198f8b001e004c64991511c9d078e3298dce837706fc676417786d60da418840e7805e006c36480090246026c044801100020c8c07b83ff20ca039a07bc1d10c160e0c1fe83fb06960154467891310b2268c02f803f04260d9a04dc02f00360004004809b0646048c36480f70dba24ba07bc009024623f407b892720ca0ff4492884500aa154c01f8c9081ef163c004812307760e0c073c40106be11dc23c91bf210606ca04dc089005e0044000800903ca080418681e3062e1ae40d886550246026c04c802700fa4c9c79740898022002404480e702460a5c1fe83fb0b1208047b88f6f036200bc0008ab5004e46fc79740e78112004400481230b0e1634004829717d23dc43b1408980220004004867d0cf22d140918089040242d40f0842b013609f406d847c8113002409180890b163c1420187bd0ec5022600880090002048c33c8b450cfa15a42bf83fd07f20f4c23b847d01b602240768fda8113006c02a802f00120c84044902d0281022619081e900222d1406d801b00aa002409183e3005e1b242dc861d008a444414e843d1fe203b431b81b30a4e0224458888d1206245c08087ac811306ec0738c9101120c2446040e792d225bc4bc834912d502260808a9f192100be0f980e702ee0224017801101ee07dc1054177862a0a0a07bc0010936039c044802f001205dc3348197036603dc2c3934b004e2e642c440f781120004017800902ee19a40cb81b3092e083c07b41778002126c24b80e7011219041c680ba81cf022401780110002002433e867901ce0c9c13e827702ed039e000802f0cf2022411f80e6831f117440885bb1295039e004812308ae039c2d481b30402063c2c542b5845240fa0bbc1770543449c09141f78012048c14b81f707590a5e1eb82a102d907de1768f7483e702240fb838d000207fc05b8297011200bc0088001001219f433c81f302450a5e044827d076a0024008802f000207fc0b6826b052e0ad42098b75089643941be834a856b00bc00880090c7e04841628f4d067219a48e59130852f0024008802f000207fc044827d076a05b413582970c7e0484162829d067219a418c91cb03610a5e79681a101da115c0d9426b817202f413c924483ef00040fb81ff0417022401780110002002409182b5062a0c8418f8177072206c20fbc011011200bc00080090cfa19e410581f38a3a05dc19385a90402115c2c581b3031f0f4c797934a82ef14749a680e704fa036c55a847c81cf115c0d84089805e006c0088001001218740bb808901ce08bc92282a905920b2c32186410cf2301c0c7849b0166048c0f988c7115e234c45b88d7091a134c2dd825d0576200429588ce83e70f8c08f856903ee0aec2b081f311be23dc473888b11f212a447781010b7636d20f9c2e102ca0a5c12e82b703e63c1c3a7891283e705940f986ab0ea61f943a3826b0a56166a135c8a304d625d215dc57f0b020ffc1d442b782ca0a5c4538915139225dc4f681f309a62cfa14bc68b0d1a27b2135c101052d07de0b2890112c223944a8889312b207cc346826b05b6135459f418f81b63cb481b40e782ee0224017801104b208a413c924101b600ac0c787d7056e039c472879510da322c61140e782ca006c17082b911d2237c47b886509221a3406080e70dd207dc18982bb055a23e41d9c63911cd07de0fb81eb11ea160447042b989623c4c0608c7110fe21c412282410f2d0ade13c80db115e22dc13c88630fae22f4258801d1e25063e0bb82790056004404480db005e08a492082590ad218740c78509056e22bc46988db116e218c2ee82e30ce220a4372842f11790ade13c850511f6259444280c10fae35fa0c7c1770012000413c802b0022022406d802f0452490412c83170e2a15a430e818f08ea0ae402d81e10b12163478583fb054e0ef43eb81230b6e125c0ff82b70766155c85680ff138600dc5bf8c3b11ca254c4ac833b0db10ae630e802f0ad205dc0448259045209e40c78475001200ac00880db063e0c5c00d84c101fe0a7415a908d0246) (q (ReplayFast.packedGroup 6 0x235445f85fb0a523a9c46885570ba1092619a83331b46358c00281431c2a3a1424682490de1091619a83331d560cdc74f84651d52119c6b18ba9174e126c24b8481089a3a94340866d137e27444cc888707ce0b2c46e91a312ce091474242cb866a140c06083c323821e243fb87591e72134c16544b3898212ca213c335066613046d183371d3e119475484671ac6125c24c84810a8e12dc213819707ba3a840ad8cfb028a232446188d5117e13441c985fb0f021e8c2124427866a0ccc19b8e9f092e2bbc75584651d52120475286810cda26ac4e8899907261344213878089830ccc19a83371d3e125c25f8418896f0df424b833506660cdc20c8e9e89670cd41998da3066e3a7c2338d6319f6056c0a2883089530ccc19b84631c9512462358122891f1a0c0f0858c88d311a489e448d9caa11d671b8d8a88d33f2c341858b0632421a22ecd891a3e363c0be8d82837731740dd8cca88af00ac05642998a52124414c444984da03a20d2c49510061b948e281a501d510be8a991c907ba137c57884c480e3075c974871900e110a60df8c92881703540ae43d389362d7a1e4c49906bb10045af4343890a0d72011c27d004603f20a6c5030299062e2498489157d0346138834280d310040534067866a019c3da80d120da1b6c03486a480cf0cd40c5877506b601ac033901483171ab48ee806503150ee69858d7c876747cc97643ad866e395a008c24100210ea629f93690a710e469b38538835306a467243798966048a1b9cc6f19120a3c64c43678ada3d121a4c16709aa1d621a1c201035d0ce62478fbe82d305a47e2432589061832191c25f23bd0c760b58b1e85630ac44114313888618c2087c10f19950b6e1fd8342842f0b6c10b426384c64202006c00d0d350c1e1ff84ea86030fd436a42db817e361a0c7c41d031d0b2e2a2862c85930ba41e442bb883a1e6a15cc2f5202d07ce1028bb483730b14192401f803e2df2017c301060d006e0e5820720c500461228e1c801f0be417980da800300440dc802f0002003c24c84970baa006c364851d0936184c11587110c9e0ef40f9422b804e4d2c0bf85830a7107ce1d7864f03e5022e00a8019003a1c443278840802306e40178001001e126400d86c90a3a0a9c24d84810012004447e893110d2248c136808b124a0ee41be80350e9a21141fa81f521cd022e000800f092e004449484d112460cec24d8869093224c4136802f0b72184c8eb8015003a193c4704011837200bc000800f0932125c2e886590022126c3c385d500361b2428e82a7090216e4004861d045609dc32781ff002a009c9a5820d0a4e14e482981150ad215fc16a82470516022c17582b9121223044d289a912d607ac88c868d05910ae615c899713de0aec4e742b98d120ae445e8905132225a488c81eb059309b41568f6285730ae446988c7057709b436b42b98d12141488c86bd10522724401826d0c010a2e3c3886310e221dc5318885170e21ca123c04b0771022e11f80eb0dc21ba47b08809011618044f7423f84be09b44b0422b80220004007849b0932006c29f802b045611a42358a3904aa07ac14581a3048e08fc457886511ca03046a5423f801e308c0f5800109361264008819d056e007411f42b784aa218c15c886c848f0a2c007800108d211ac12a849b0056126401784810b7200442b48247056e068c47488f711ea09b41f98298856f095429f8651003a322c14ec2b911790a2e007800108d211ac12a801b093214fc24d802b005e1b2428e85b704220ef4141c037184630ec3ca88e48457000400784990a7e00bc00d86c909361474008822b050616dc191828b24822de2145c32706320004007849923e64a8c12942838002003c24c802f092e17542e8849b00221624955867d0c6e106423f80db04de094a115c001001e126429f801109361e1c01784970ba2006c36484810a3a16e42d88751034608ac45788df11d223dc43288f505ca07ac136860107e6202c14c901f21aa0ab41d9422b801e14741918001093214fc017801b0d9216c40d1849b0056125c2e882a700221454141875b120a219c8ae822b01b6102a141c1ed0002003c24c81a3093600ac29f851d054e08fc311820b086908fe000800f09321d44008849b0f0e00bc24b85d1090216e445e898d132221c4172856f04da18044cb880b0c72407c15689688417188c2cf86ee837300bc000800f0932125c2ea801b0d92126c00881b90416016c11f82830a7e00ac785828b0b160b1a145c53f126221a449184cd11c10a0e11f80010022006c007802f0d92126424b85d50ba219640dc851d04ee08340d881150a723d449b2423f8002003c008801b005e1b2424c84970baa174432c81b90416016c0f28f710e72042433e823e84170004008801b001e00bc3648499092e17542e886590372147424d820b0a7214fc3eb820f26ca045433e858d046a08fe191831c841708743e281b3041602040e8913b0346372c01b872f1845082e0d98f0b034633aa0dcc49b093201f401383af03660ef40dc8499075e06cc28e81f3a27602260d18c22801f003c044838281ef266c4608061109d0326458890b00c2210a044c08900120322044c00f03e64394000835f0891003e07b805b0112003c017801b0012048c36483fd07f60fe402a8029079e079447088fd124a) (ReplayFast.packedGroup 6 0x9ec26283ad99aa048a1d4c1cb120637141d2ce3f037e322219bc00700020a944b6897106c225a41a98e388653072c481418180020a940038971123e25dc0c09307249616041b1896d12ea25a429c83530a523a3a0c0c001054a001c4b885f10d763912003c181000e0cdc1c140078302001c0ba8329000200241be84c5082e0e9449a862112660ea424e85c90246491c1fd81da8753060449580070be21d0472243a5800205d400484c504f6069a0c0c00702ea0ca40008009089a1314209834d08ea06041dd837d069209ec091905118fe118c233849900de09541a78e3d0faa0da41e0899712a6264436885dd1c250d3e29c853f0b060c340bf802683030ca40ba800900021314209834d08ea001c6e2838306be01bc0c0858d124e24d4491862106d224cc71e8b8111fa0cd424c8123074e0c6c1ff80050ed210a219ac5390aae0ea20c0c00102ea0e0c1af806f071237141948009098a104c1a68475002611340c08003001205d46e28007065200042628413069a11d41c183350246126471e853f031a0d3c1d580050a863cdc6fa434f801205d41e98001098a104c814433580020d7c03783830a3a0e7c1ce83ff08020cd41b981cb000a161c1b4836b037e244c42181e50aca016c18840079b8a05d41948001001213140038413069a11d41a7838306be01bc1d28fcb20a211942f483350fe20da471e43a582ea001c194800900021314209834d08ea0d3c1c184f7010222cc6c48ce3020210ec447840100960b4a1a7c00900021314209837d260e0d2649289290676248a003c0031b12000419b8383260e0e04459810706c201bc6fa83bb0cd63714194834b124611d41b480131c7a001c34e87dd26a2163c2bf857d1c810cde0008175001213141b0806f1b8a0df491083a706360cd40028373039606fc639433580020e9c18d800506e6072c3934333924e24ac1a9892282eb0ca400082a5070a011c19a8361066e0d244b989d31b8a38ec6fa84511c8a0ccc001800113ca17c42fb86270c4208c44f08b8113ee24444a38175201d0cce0008349066a0d8419b89d3008e38ec2298d43070e00242908381069e03742bf84a101e6306c29c83328693011c1a4438185fa45241bbc3dd0d090d2619483491b110d3e19a80010d021a149718317093a18142509036866b464c1948001054a00241a7833725be48d42a48334869f0e1c226804707760ca46c483491e4e38ea1a4c4ad1c750cde023832900020a946ce806f1d1a12b44b943358d02089c0f28935125a18a448f4333836631c447943298002391a165cc7f08ce067e2ac80dc828f002419440478832067c20d40059c7e4cd46c9400380060cd419b82cb1cad000e00283490006051c0008046828f4cfc1ed84130701011e00283491f1a051c1a78047066612341bb434f869248d40f2400386920d7c0018349079a49341bc4003800610521a4c333066a0e947244047875a011a122c3d10245011e1a48005048a051c023833722b60d3a1d6c245074b0014778434f9bf6075c674424586660cd41228e488493100c03f4245808e15a4002833322b606a2023c04704920ccc7274047800a0914023834e868f0e0c1c283cf06f109161228005028f051c2168346828f178c0a34245866e48d47334005800a000c1b1824487471ddc3c64245848a000c0028363074501be0378e3887470e8c1d283ac800b0b2c1998005066a0cdc74f837d0006106a1d6c33517ea072c419437f80ea009a002c2cb066e0cd4001837d000a395c21684148597000c1b0406fa5ce3632023c337066a3d22001c003069a125c037400386660cdc7258003048a11c41998d448007091419b8333084a0ccc7298001066639540238249048a118c05f92df06be0f3409183790596079400142cb86fe3e32001c37902461d140008681017e0ccc0ad83c5000619b40d48936800702fc0ad800306663ae46d38d010c920514165853511b10e8618b81ae86ff13b43b34249a46a0912037c34b000b0e84037400387860eb4124923500060e9c002846f06fe12f4577930f079a14d432143c380060e9c1e183ad049200141bf84bd079a14d431f43c3875a47ec199833715de392a002c33723f600121d6c00304920f0c1d38f8d22b648d48fd83ac87870f0c12492350bb21a048fd8333066e0f2a1e1c24923f60ccc19b83c3084b11bc72543c38492000c1d3915b246a47ec199833707863aba1e5cead1d6219b419b833325be33f491a8ead1c2e075c0f28936878b0ccc6d48ebd1d7e2db468143c39f1a0eb619981e5091a06a41bbc2a512410d2619a83ac85970ccc57782a5091a22ea124d1fb048b0cd41998e48828f10cc091412b970a480c06d4003892e0d342548002808f0cdc002c3331c95000e24d8497093212042a38333066e0cd42268e9f08ce11946b18ea90982368c2138387094a12f4259805b070609142b481971d42092416581470006264c4c389830bf60f2c753878b0f1217443d087df0aae1574212898f120e143c5c74003866a0ccc6d18147071242ec64f8ba9000a000c09585fb1102272c4dc80c107960f9c2f2878d0f121ff43bb83490d860ddc00c804682570cd419990bb193e368c5d48ba71d4e17442ab865f234a04ac29483f3139626e445483c50f120d22095c333114a26d44e3812b07ce3d9a165c333066a))))) (q (q (q (ReplayFast.packedGroup 6 0x1400683bf0a3a0ff41fd8213004e11cc1e28271035e0c649a643c5804e14f41de90b301110efe0028009001e003420a8123059611ac236849707c216245978009000213141c281230932125c129831506320e941b243738d2606221b2c00d0012009c0d7853f0b6e46c4814400f801a00140048f7104f6003c0af812301ba036c2368252845b25c406188b8837f21bc4b48019109501c61de808880bb00dc00283bb000e000414783c3079201c467a400d80ba4524002815b01aa0ae42fb90ab001a001c01b8cc71b3208b412183cf0796247202ec003001a001400081bf006e331c6be8d9b045a0ff41fc83cf079a0d2c6ca8d8d1b1615140eb801311662114292805d1f5108b61dd8009084e048c1c28389008e126c24f8361069a36346c5845d01e642dc5f641bf801a0014003800100120794983827b0b06048c24d84a10a7217c455683b3042e2584271895f12a614a46d9400d837e00dc00380010012084c2138385071208b41478cf51cd600cc091849b093e0d841a6806f091a05f400683c901e630b2116c1bf0426109c00082a5001225cc0918003037e007c01b800700020a9424d849f09420d844b8896f069a25a44bb84091c961a346748e57067e00cc86b836520de1cf478083248427000400484c5232506fe002800700020a940048c7f02460fec1fc834b045a129413d83cf06e625d44b4896b123e084c0d4833b12de06fc0f18cca837f08940df83bf087a39ea1dfc0030a8a15bc31a4373800e00041b9930a842700141e7827b07f20ff400082a5109625ac49d891f015e2254450803d0426324a1b9c003006e001c000828f091a0f0c67a80130ca600cc353869d26a239d2116c00918fe147a0dfc001087a3a0a0dbc225087a365a050c013091900160db80a1000e00041c18387045a109c1cf839d03960dcc002890b037e4c2c2634329878a33d2116c387014208b421341d9800e17dc07083c903b2114c22d8e68846b243c48080c7116108b61c38383036e028400080090a3a0e7c1ff8401073a13140e5837306be01bc11a81e520b23dc4855858702823f2c17d842b084603f4239857b175a00ec1164235846a072c0db858b11fa0f0c1df81ba846b072c0db81d10b160f0c1df85710376244a0dbc0a100020a944b68383070e08d448f83d3084e0e7c1ce81b70651109e0008009098a31fc09141b7836e0d8c1c1839f08020e74213857a87a70f4c24d83a7073e10040e5884b1206109e03181ba846b0e1c1c18001054a25b405081e520b2422448184270b0e08d41ff83d2884f000415290ab1172002417d84c50e7231fc425831b074e01840dd423580020a944b890ab1172001c11a89510bee038406384ae884b07940078b60882b00048a483db81ba2e1406d423583ca41647b882350b0d0f2e3298d948793001c0008d1f051e35521e2c28f198d0f0e00380011b2a0a3c73f43a98ae624aa149c4e31aa5028600080a124dd069e6348241046e292209ec7b708762f4a050c387070604f400481230802009c18d83a703960d7c8148413087a156414980dd014213a418a8321063e416412881af087631a40bac3bd17890286200802703960d7c1ff80b50e2a0a543d581cb08020d7c2bd802707fe1fc40d980a1077a068c01d822d188104f61c1800100121474165815b244207fc21890290176119424c813d08220eac0138663075e103423481b30b623dc428d41719682255a003c001001205d400381d102e2069c11383a90706162c1ff8123244213121d4c007034e089c0b88175000200241be84c524420d1a0d3c17102ea002400084c5034e0d769108244834f05c40ba80090002001c0e884c5070601fc0c0c401034d05c600381d102ea000400484c502e20df40c0808100fe0d74233815d062a0e9620881fe830305d40b8837d000e002400084c50302104c0e882270b1616341ff83d316be41443418315062e02ec11785d103fe155c37f417182ea002400084c508260d340038337024631fc23183a502e2299c0d94171805605c21d2c175001200042628007066e048c63f818108260af400082a502ea00242628413000e0cdc828812308ce09540e883a522a6056c1c181810a7215fc17f85a70a7e31fc0d68027022a0b4c09e81fe874b05d40048001098a104c003833720a2048c233825508c631fc1c1818103a20a941f08681074a0f048c6853f074201d417f83a902ea001c0048001098a06041c183a503a20cdc091846708c60f841e0918d18fe104c15e43a18c5e009c1d043c18632084431743a582ea002400084c50826001c19b90510d020e0c091846307c2119c12a8c7f030207441528539074a01d417f8e3d034606cc1d4cb0320510e9629c80270366068c1de8c34866f0e0c03683cf044d06060048499024606041a3806d044d06060048499024607441be83c907fe01fc2c58226800f0004152800703020cdc1c183a509320e9c18d83a8874b001c00082a502ea0cdc1c1896912ee0f041d38b5f06360ffc3f881cb12ea240c29483a51bb10f060ba81810012000426282a5000e247c23284671f9609544be89510bba391219bc001054a001c0ba818100121314209896f069a113448f83bb06fa4c1c13d896b12fa25a409190510676118c24c8e091d0a3a2c8e38976830300041528007123e05d40048181066e) (ReplayFast.packedGroup 6 0xa940068951006612bc00340c380020a9400789510066001c07180df095d00360198001054a003c4b88005000e030c03c807505ea028448f884b0d0a034c0f7897d10de1a24173800d04a64d34114826f11ce00944bb86bb1276005c7ea82211809003600082a5001e25c406180a101a621bc244800500f2247c17a868512fa0b9c27e8075109607bc019805b001217644b483f50032023436581691ec21ea4339845f080e129c00640c38002003c00280090186044c971822904a203742508244822740d412a40c380020a940078971117213fc019800500b60b5418a831706320bdc179814f123e3eec383882d0186095406e80f1000a002412240c392fa1a244b884ff02ca000400485d925c63d0c2b78975231a116498a88e7045e19940f6893b0e46107a050c25520320bd42f8822904a1019e050808080670004004803300ce13141c340a185e6172a033c0bf00020a9400380370482254412a800f000a002412292e30452128412882f5042500ce05f8001054a001c01b824112a2095400780050012105c0198245093a4b8a019c00500120e0c0c08ad8801f0004152800f123e0014004924b12fa00cc091806712da0284201809912ea0c342b6860711cd028600082a500ce25b4007891f249625f4002805b15b201f4425815702620354126802b11ce21bc045c975002e15b418885270339019e0048033048a0012019c001054a003c48f924b12fa001c240849b093221bc4bb896904da00cc4a882e300ba019c0bf87f3069e212c01388b90faa00640d980c103461dac5ec406780020a9424d886f001e247c925897d00662544171805d000a2b6451f85cb062a0e941c1403380020a94007891f05e6019a007c00500b6000415281d1001e2e148d1897d11720194240849b093221bc4bb826d0066095405f82c900db47343814033801e00140e891a300ca019c18a80010936125c03d80090065019e24b849b00ce2cbc1284067892e126c2368b3a806711942628385082202e2007c001054a0024007886f093600cc09140658012182c091400f80020a944a882df03a2001400480e3001e036c0ab868512fa0174018812280bb02fc0038001054a0024240846b08da119c24b8499098a0d344bb896912e6177402e806700ca36ac76084ad1d5d019e6d78ed3095a3b1a032c25f06d60da43b5405d864638741b58e24801f00041528951000e0e2c007403383a20014018c06d07a2100403f400f8006001400380011a9e347c6aa8d27095e151477c8d51001e119421c8d4521b2051c018400f8002355468f82a500123524256800d898a25ca002c001054a0034007815b00ba21bc45c806712a2030400281e500c900160068001054a0174437800f0066056c45c806712a20304002800912d20f3c09184990142247c7b893070456022c2f98c3b17b1028600082a500ba00cc0048005079e048c24b896f09320a9c91a800d10de003c0ad88b900ce25440608969000e028423f8d53008e090c1be8d37067625aa050c9770ad217642f9857f12ea07c411b4067801a0004152805d10de0014004803312d2124c007815b11722e141d982550bda25f448f85d912ee0b9c282826d00ce15a41e78f43024620a424b880312de17f42df85b916562c9449d406780ba0004152800f0766247c12a8005001200cc4b48599070a0d2c4b584c5082606a419d896e80bb003c1e48033089a00140038001001200dc12080c300ba07941e181d723ea24740378255079a152202ec05d1afa030c00783c9000e00dc1208005006611340009235079e01bc15380a100cd0176061800f0792001c01b82410066113400283bb000201741478145246a41b473140c3800e000419440658e5a247a019c00d000a000415285590f0e057c2038047094a0df41a5806512e222e44b5821312d213fc00183ed001a0004152886f0912003c0038037197e347c6a28b4700660cf438f86a10e7a1bb4780811309b246ba032c00502be105c000804706fa0d2c1b0800d0ab2003c00383c900de12340738231076609541d485d90512019446088bd067a0dac1b480c31afa2fb40db843681870034431803705b20004002804706fa003c003805d050e0a3c1a38ba119ea12740e98f8311a501960008005008e0df41a5848d001e0f240068007018621cc438833d00ca0a3c0a28cf480cb000c01b8007198e35f403281b726090a260068559001e0f240738231000a057c000804706fa0d2c246836100de232c4cf8989067a003c1e48005077600dc0338ae90ed9057e0018361001a156400283bb00020a9400484c502be084c037822d08a6274c465810b06b6366c773862b0f9108b600380012676363a109c22d10dd057e0078005001a0d8400482130246057c0cf83b300020f8415283c9123e21bc2ec8569042e17c44bb857f12ea07c44b4823787e614a4881421784520d520cfd0610bea08a43d2415f801200042628361001a15640078007054a095407383c912e625444b8821708aa192c12184ad1af5039e634823710f1003e006819f000a002400783cd0921003e0068005051200ac00783fd07f6084c1de853d08e6039c044400f8512001400683bf01b6057c18c83170012003c20a800102461bac1f082cb092e12642c484c506c90a26002800d077e036c0af8319062e06bc1448026877f)) (q (ReplayFast.packedGroup 6 0x2fc004800500ba048c00680cf089a114c1168c7f028a02040508956828b001405f83c1001e00041ee92e3231a095429f80e700ea0e82067c03706a2001c12080bf0012001402e8123001e0034000814506b641b40c6877102861b6c040807b00e6033c00b846518fe0a9c12a802b0a7e12344a98c8b185a2fba0a2c24106e5022e96f847e80e7001402e800f010201ec00b80010012048c2628497093608441ee8385168616ca00bc001002e15fc9718680802f0024091800d0be2005c63f80dd0792095407340178be20024091800d000a000400b83df00de07642078254802f002400084c50422048c00685b306c201bc0ec91b104aa2dec07980dc801f005c00684590452001402e80010012048c24e84990942003c1a6841706c200ac246822d098a01bc039845307920c1406f4073801a00041b0806f000e274c4ed89890c520dac6168bf280bb0fec1244017802e0014004808100f608442a6824500670034000849d09321284304868106c2105c06e806f04aa076200bc459000a005c0028633001a001c000800902461284015800f0b1a01d41de8025985a2fb2007c499000213d4901400d800a00041528009001a003c01980250cfe0174319812300e625d42bf8081203211b427a8a4480e70034002805d0b1e0f742c5405d800e0004152803312a2003400281dd001e009433f805d148a08a408a82a9029e16044ba868f028a022c039884b02d6016c2b4815b11ce0974355823b006d056e0d881af0a4e1a420a7c001054a0014006802500ba16144b6897109f616044ba83e90ad2016c6b3414580020a9400680250b0a25b402e897109f600cc4a88569000a016c45c82e1018e053c0a2870480bb0004152800d004a16144b6858112ea0fa4007803312a217642b4800500b617a44bb826100ba22e4281896923d64b643ff405d80020094006858509ee49ba012c001054a00cc4a8800f0bb200342b4800512fa17dc2f98689004a0b8c114891f03ba077c08a82a900ba01cc2058079109621bc4b685871e8a116447387f904be20bc0fc901e80bb0004152897d004a247c019800f0be617dc24c895105c617640068569000a016c0038009117205b428280771e8625b44168707006e09047e94033801e17640068569000a016c00082a500ba0c0c185803312ee056c5c291a312fa22e40128505123e3d0c0ef8829105a1c1c16480bf04a21d7c13988e7034a21ba019c00f00020a942f5803312f9056e02e800f001a000415285f90be2056c983857f123e07c44ba415b801e00342fc85f10cfe01740028001054a056c0508251010209c42c088e703f625d20adc001054a25b4007800d12e2121c2ec8569000a016c05f815e811700340028001054a1604039897503fa212a02ec00f00020a9402e897d170a17ac4b889770116406405f8487001e00342ec8569000a016c00082a502b625b40afc96909f60d4c28687af08c1056e006814787ba0012045c001054a003c02e897d0bd625dc5c28971090e0014006867f0012022c12880dd028e18cc5ab4147801e17640068569000a000415285850b0225b403e8975076a0fa44738a130a564402045c001054a22e4007805d12fa17ac4bb8b8512e217640068569000a016c12c827304e221bc10988e701160b9448f85850b0225b44ba83e90c49022e27f814f0e061b943ed405d801e17640068569000a016c0038001054a19ac3448025123e077c01989770be2468c45c81650a0a0ba47a18829105a3d844018707059202fc128825904e609bc3a9886f1276088c8b14033801e17b4335800d000a0024019841b082e1274122838306f20ffc2c34033800a00340008009098a4722012c66b001a00140e88032801f00340028001001e480c012803387ba1632012c00f05f2009405f815c804b0004152800f000a01e44b6807310960fac02d802509ce0f640b1886f0452239c4bb81f90369009600082a5001e001403c896d00e6480c4be800d0ad2016c004895115b200940918969006625c42a590b90a1900ce00082a5001e480c4be82e301aa017443740258002003c901800500f2003434f8586801f0004152800f12fa3f2c00680170009003e0068005001e005e1ee8080801f000415288b9000a016c007802512a2095405f82c90e061b9438382e90d12059400682f3155a0774129934d01ae0c7c114826f11ce21bc4bb893b092a11241318fd7002e240c44a884b0092071a012c001054a19ac0068005001217842ee897112ee126414b8122801f000415288b905d214140068569000a016c0038f43105a1c1c16480bf04aa0e2c4a8400d800a001c00082a5001e00cc0068025028e019c0458950828f000415280250d0225f40078971028e1aec2f0822907b225420a3c02500021a0400682a512da00140a381571cfa25f428b856d049a25d20a3c02500021a04152800d12da00cc6bb815d05f2145a045c0e1095d00962ec8001054a00344b6800f000a016c061897d0bee019c17a80a101a621bc0a38a3f15da093442588e7004a022a0a3c001054a001400680c312fa003c4b8896d09f6016c48f851705ce3d0c41581458f1e14344b440c380021a149258a04801b003c00280010012003406192e30bee4c1c34282fd0c16048c250819e81870004152800d018621bc0028009028a03c412241458002) (q (ReplayFast.packedGroup 6 0x125c24d8499003e0094009891f12a201dc00740138012048c24b801308fe1064002811b03fd004e0048123092e126c24c82a7003e009400085490be64c1c48f8923123a0d14009857f0a72312a00fc001001209541e88549003e0bac14f831f04a1009614292df004a0f4400fc07323e609542f6806f00022e1400481230902125c04980a101220bcc1a783bd03e6007a050c2550bb20014491893110d201ec422826d02aa0fd400c82511f3e09c409f409380b6001407f807700ea02b44918935116624a408f8035009645cc49283490e020fb4268877f072901ce8f982550bda01bc2ec8001170a016c00280ff06fe00ac01381270ebe09c40d883fd034224c443489351166149c6ee826d22e649242ff406f8012126c3988273024602641fd8faf005100960048025008f126c1224025a5be351c004802502460f5c1fd83f907fa0d2c01982411c7100ce013891d12a621b4424830d0032239429e859d1881009696f8d470932125c009891d12a621b403b834f004e21243ea81b30032007e0d18c408027003c03b807510d20304459400f804e001c1de800d857a06ca003cc3104822f82002c0010012001c002800d006e003c0e88013077601dc00f83c9048200cc22687d900de0cb41ea854909360954013884912a621b400c8024806700dc003800d003e0f241208005001e004c1dd81d1000200241b0806f0fb2114c1ae822c803f0014007801300ee0eec05081d1006e00340008b5300de007c22686d1031a06440148024803f0014007801300ee01e4000930703a2016c00480e101ba2ab42f884a1024605b457681ce802700dc02380130142064c019800f000a007c0ef800d00020d7c474806f06d20dc46fb848d004a108c1534025801a001c00080248067011c0078005003e077c0ee8037001a001c0d8827104fa01cc58480df006501ce00480730246003c002801f03ba011c0d8827d04ee449a039c00f000a007c0ee8047036209f40d98099004d011e0078005003e077c0ee80010012011c039812317d21a0c09482290bd617a421581af04ce03b45844073808e06340078005003e077c01b800d000e00041af806f00e6160422c8091269a024c0b882410b2e0f22049c001001a003c0e8803706be01bc0c3871d0ee6147400f8569089a0a9c24b83590da21234049846724dd024e00183e7089a00dc006800f03a2001402d8007079209043fa896512b2140c19f9309078e041c3c986b522e502462f885f308da1d7a039c0010b0e14e43048682808f011c114853e808f007c004804700e63ba40914073801e00140ef853f0932182425082531611011e0078005003e077c0048ee90246011c12986090a7d011e0078037001a001c29f84990c1212845568033834e0f2200fc00f000a002400f8205049a03ec18a831705e601f4201854d024600cc29f800f006e0034002800700120c341da801501b602441e481410482039c449886d12c222dc24b82af02021bd44ac401f801e00340028009008e019c2e5807d062e0c6400f830d03620ed406d80990792048c29c849901cd007e00280c3001a007c1e14047800a030c00683c3001e04c400fc017006e02840c9853d0025005e47a88fb0ada23b2009c00d000e00046c8828f1ce9003e0068005001e004c2c583c301861eda009c00d000a00040a28009000a011c0098001098a24b412284810142051c006822d0776003c01b8007002e24ac3ec86d1093612641198193032221a43b58930802f0004226840908a224a424e853907ca4b8c7394013800a0f7400682d9008e005c1e1856f0ad6024c00180a100120004262801f006e0034003822d07761a3c002805b06c201bc6d6848d070a0e241fc8123090205f400986a30a4a01cc2108341089e10241f989e51f820e0446640a1801a001c00083b881270eec22680738006003400280010f923b9c96f835b00dd011e0068001002e00140048245008e0df41a5848d00e610c41a44073801a00141ee83c307a200241228037000e00042b78073082e4144233868107920954120896480e7001400484310489005e007800d000a0004004801700e60914023837d131a268c1a5848d067610c44e24073806e003c497800d002e051c1e181d5003e0b6400280070002002426289dd048a0e1403989eb0d0a0e04340831505ee01ec467841120c2257c08588a3138a08cc5a782af09aa46ea039c00d000215d431484f11b36043486c8dad0919005e007800d000a162c4d983c301861da2007c00d000a0004004805d024602841e48073001e4884217400f801a005c039800500fe084404080a10792002402e8123001e030c2a685f10a7e058c06f80f5076901ce002801700fe084400680a1079202040ab800900ba048c00780070002126c24b846d2346480c2c683c30a9a0e5c29f821500e609dc934811480e7024c4a74017801a02841e48009000a0174091800f019e01ec0398467002d033e00283dd000a003405083c900ba003c0678009024603c400092e301be0f640b183270a7e4632067c00d000a01d405083c900120174091800f0002126c153846b08ce0dfc24684c5019e14fc1de8434819f4d9432791b1088d0286002800d0002033c1dd80a1028b4b7c03740cf806e001c12080bf001a00140408267203205741e182f5072d028601b80070482) (ReplayFast.packedGroup 6 0xac003800501fe002403c83fd00ea039c04984b110ca2394457818b0066022c2fb819f02dd022e00388f111d20d8406585df11ee022c08240cb9aea0dc46b84093800e01b403c807501ce1e1c03b83fd00b600ac1b0800501fe14fc03d810d1c52022c049845516fe192c30a825f09122d246b88d611a66113c11d819111d222bc1b685111f81024e4788879003a2622045c009075901ee00485f70c1205ba03cc0790a7e14f41fd85ae80f30ef4036805b0056001c00280010012080c03c807b02aa022c2fa85f704521a14319859081170ef4015809111ca24744a9886d03da09a424983f5217d01e6036802b000e000498380790faa17dc073809101162f92036c02b000e000403683bd0126079498383b30b0617dc29e80910116308a049c09307f6032c2d7853e821b039c5ed410b8b26048a065c0cb01260fec015806d077a001c1b080091846041c080809111ca1e544a98123093a0d342ce4107877a00ac5ed40cb81260fec00383610012095409183e10afe085c2f84093805601b41de800706c214f40678c230452024c28e83f90c320d2c06581010bd609442c482f5075210d40d441018bee480407340cb877a00ac6148be101962f7a049c02b00da0ef429e8c23019e001c1b080010012048c1f085891636067c048808a80db001c1b0800100120ff438880ab1e160c648f9812307c216240cf8682801f00041f08a450b11001e0028009000e024c091849b092e003c03680090126048c24d802b093214fc24b844d077a308c60d803717ee2f6c12092a90e421c6a067c3bd005614fc04440938a3a024a061c06f1cd901b6036849b012700240918005079a147c25f847880e7255449f918b1346213c12d82b31ef501be2b183090ec901b6003874b000a0004004806d02460fec1fe8027036614e411481af06320c840b0829f024e01bc20990a11e5901be0028161024e14e411490370c0612fc23d406d800e0014004851d0932125c93a80bb05a609dc013864e80cb001408f82ff01250176491886900322112007d27505a5001e0028001000e0744007825523e62e142f680470bb201bc02e8271035e0054066837f00ca049c240849706fa40dc2dc828b14f227bc469899113922e2c4d2405d801e09542f691f300de001c0e88005001201740918497224e09bc128815500f649d422b405d8a7e00ac1fd83fd00e1003e004800f0656003c00a806d0bb201cc00381d100b6001400080090186017422c92dd0ec6048c2f985270902126c24b857f06fe0d142d981270a8e0df481b85b9019e21c4436887f10ee09842ff880910e61e141c940cf800a03fc53c88d300662582061c00f00e600241e881230932126c29c934a801f002400784990489022e4a988e50a5a257a007c06d00e6001c0e885f30c9e14fc0078089000201742bf85b506324742007c0730c9e14fc007806d000e07443a58009077a38a41fe80750a92022c06188e9115e03043088c4a8187007425880c11179022e29f887110fe2dfc432852f1c320dac710406d80e6001c02d80090186048c24084990936022c327853f019e03a471482df00da0adc432406d8c9e38a429f800501fe08fc08088af018201b40a44101803a0a72074c53f0505033e03980090186048c24c808b0c9e126c003805b00ea0ef40678351012223940f680e8812330ec0488c0881d3254c4b088e506022122067c497000a11fc20c811903fd024e09d811481170024061812309361264039800703a200049a5837f0a72022c04982ff014315fc34040938012048c24c849b269614e40158527221a005424b848100b6001407f82f101260e342dc85d1060e0a2c11f80eb0dc21ba47dd88090c0227bc8b988d2812700241d8408b8012030c091849b005601cc9a581ab06fe001408a80930586022c09040938012030c091849b06fe0014093808b897e022a039c009062e08a403980930186048c24d8497225a00aa039c00f04520c9c00381d1000a0024039853f0142030c091849703fe49d422b807b077a046420c847f07be456404440c38a3a0f5423e40a184520c5c049c00106ee17ca048cc3b1d122f62039c00f0452001c0e88009036609dc29c805d0541001e0038036808f004c175825080670b840608ab71e31001e003844d07760024368818d065611341dd80070da206343ec8033124600240078869008e0ff403a812311661264060853f0961011e00e849304ba016c42283f503f2023436786e501d2090460d4033800e11341dd800100124c1c03b80370fb21b44118818d0052003c6c08c3b0be6126409183fb0a7a2fe412084b0804b06cc100834f003f08a40d7400f8e62003a003c007006d003e000800909362aec07e8123065a11f418b83d725e5001e96f8007002a009402d800501fe0004007891f1246007c434837f0056009c886849300ca22cc10684bb093223f44988bf504da004c9a58197065e24d48b990bd0e05004e0008012803f016c00280ff0002002424d812300ca0fec1fc83fd02aa047408b892f0052211414f892d111e133c13e829b05521efa007c00900ee011c0134007804a000400f800f0a3a0f5c1fd83f907aa0ff423e834b00e64c1c18685f3157600cc1de800680e7000448f8923123a21141a2800715760064434400fa5be003a009c317063e0a7a007c0090246)))) (q (q (ReplayFast.packedGroup 6 0xfb4242803f018e106c39a40c7800a03fc08e811b11b622b427f80c71652438a03dc4e10bee09f41da8361000a032c2f0807b023601143948c8680f7106c03d40cb89fa1a2400280ff12a62554480848507da438c449811b070901ee22a85e103ce354a01ec00900f60fe4091800f007a010a03dc00f008601ec002401b801e010c0028079003601ee09b84b880f3003c021800907f2048c01ec4a1103d006e012800700e617dc007804304fa0ed41b0834b003600f420e841700f2032c03d884d10920cec2f08e52819711544b289970c2a0cec74582411ad101ee15d85f706c2107420b845500f6254c2f08195018b09046a9407b89fa1a248b2877707e217dc19d807b09c6394a03dcabb05020054293837a80f3009400380730bee0d8420e841708aa003c00489551352178433a812304f624946a98241066d00f600d8025000e01cc2fb800f007a25544b5899d135217840598185127d00f600d800f008609f41da8025000a03fc01e884d10be212c429848507da1a2427e80b30162211c41e82ab02ce13648dc403d80e6003c012800501fe00240b5807b12ca273c4be849f016602c416b8123129e22b41fd821504b60aac01e84d913d62cc403c407b8036009400380730bee003c000807b09b203140658895095622740ca9005042a2242065c0af016225bc4a182150329031610c895880f7006c27e868900e6003c00280ff00f6254c4ac8ac501623cfc5c4889280f7006c27e83f102d6009400380730bee003c021800500121784171867502460fec03d896912ea25bc242834301620fbc2b4811f0fe6247a03dc195042a01ec05780b1128501ee13e80fd002a0fc403d80b31eb62434088889c80f713f434483f1127a224424282af1ec9006e012800700e617dc007804304fa0ed400280ff001221544ad89db133e25c40b5868905c6006c4e0849f0166048c4a280b107f6096c155889f13aa136403cc1fd2375006e42a898907ea267c1a5800501fe0aec268833b00f2243c103801b1eb6071c41282cf0a8e251444f8a8913b101e6344816b000200fc0fa82ad194a3204653866f047101ce007804304fa0ed40128007000a0004004825523e61d7c02382510bb217c40d781b105aa0c5417a84a108b200540668527237e048c08f914b0cca0f8c1fc80b1104a1cfc0378b35192201ec15d807900e6262203dc853007e243203cc48309a201cc4918997131a15bc542407387260cec96a4043804a003c003800900da01cc139804280e701e40128007001e01b40048073157501e601280070bee003c03680090a7e138c09183fb034639ca039c02907fa048a036c4a10be20954271806581f214c2012c00f000e00140128039062a0c6417b82fd05e2047c05780650942127c0008005024e00241be853f0bea02840d185d50cca157c0e4914b01850196003800f004a00e418b80090087048c40280fc807300043428039226e291201cc00909422aec2118122804b003c0038001001209f4012816f094200e41288a448073000418c82f7036217d40508538804b0194007827d076a00040038361000a0fec1fc802505aa0c6417b82fd0362049c08f914b0a4e129405880af104a105c2b186ff00de399464880731a9a08d45fa804300720a8a012c00100490196007827d076a000400380050012011c178829b148a474414f84a105860b140918add0ac20fe400cc04500de3242007c00700da003c00c83fd041a06c4032807b05e201e203dc065008e001c2fb800f00da006410681b107fa002409180c5153601ea062c065008e001c2fb800f00da006410681b1035e0dfc03dc0e70b260a4a032c00f00da006410681b1035e0ff400380050012048c03d921504aa031408a806506fe049c08f837d076e0b442c983dd0ace0e42032c20d02c247f40f08064818b0c5403d800900320ff4091800f00da08340d881af000e001412a80c5045614e425182ff02aa092c2218005045e3c0a062c00900320ff4091800f00da08342c981b080f7002400c83fd0246003c036820d0362001c000807905ee067c05085930a7101e60008251148a01ec3414019801e01b40038001004e06cc0d7864f063247cc00c85f700f600961e786848033003c0368027035e0c640008321053e47cc10781e90366149c3278a77004a01e40038361000a00243418019020a1c544fb8dad15ba16e4307856102460fe40378b35018a024462b8be71886116c4ad40c586c201740df8c911c9a0e3c0628997131226544a982df0bc20ac2062c7b906d62fd200cc027003202440df8215006e38ec7228b5b1a8500663fc891d12a621b44a889651092257c1fa826505b20aac2b78f3c801f01b40038001062e08a4138801304ee17d434184e3001e07cc06580270f7a149c0828c2b00ba03144a9886d00322122062c7f9018a21e441d887f10de07bc08640c58bea031400c81ef131226444b4810d85563e12062c8550f9603146b04105804e24e449e886b108e006404840cb80da09dc00280cb035a3c0c13f40cb801e004c036808b062e0c9c00285b507ba05848a5824a801f001c114806d011609c400083170bea1a0c27183610a7206cc3de8b99001e0dfc049c0e71aa5022e11483fb07fa0bba03cc007083612fc002406d800e01b403c82550002002412283dd042e4b8a03cc06d00b6) (q (ReplayFast.packedGroup 6 0xad4239844a808710f48bd84768083001409b800b00120034001849902460ff401383f907f608a40039037017627dc58a873f00de008429e91bf035e11dc18c841904a6046406d402180160ff401381b3077a0b6c6098c0103263132006c00b000608a400380050012037406f811907b2464c1aa81228017000c2508007000a0004004802101aa048c1fd83f907fa0034029811f00161cfc2b182c500f5002e003802101aa00140068121023e002400184a102460fe41fe805307f608a427781b9008a01bc2aa80ed00820f340054041800a03fc05e826b008616e418c81af008100360028139000a04dc000808b0dfe000c11480af000e008406a80090942048c1fc83fb039601bc07680b10bae2ce43bd8c070a7a08042c4800d0c160162045c00300121284010812307f20fec00380d50e96158c02b808b1f8e071c076860b040e14f414085e923a6162403b81a9011e10d42c4837506d63b2c10590d4811f162429e88e90fde0672045c1370009008600380ed06c2000c2508009001600844fb80af02460fec1fc83fd0e7e2ac40e580188017000c25080090162048c20e80030776000400483fb07f20ff46d6805300ae072c022800b00de1724330400b978631ec6508ca900164a3202bc3f907f6000c000873f0b92076a010c0030942002409180090006001405e81390002015c2eb86670b7208a400380bf07c60fec1fc83fd0ac629dc29e82810bb20084283803d11d223bc47a88eb00ea1a3c35e811909fe22ba03ac07511e501de1a6892311c20d24311407591de210447a88f102d60a3202bc003000a02f409c90ef0942001c00080091482199402b80e1049e0a7c093812306fa0fec39f8b1507a209ec1e7806f001a016601b8ced03ae39da02bc0030012001405e8a410942001c06981190a4217da006c34d06923932001c0570006003410880590902147400380bf000a03fc000800900ea00540158077063e09c413b81ad01b6037c2db8151092e0b4c2a385d5006a0eac8d88665023204ba03bc059000e01d40158003001a0844002800100ee054c0a891d1022a47f409d808b03fe037a01fc18f007e250a045d1250be2058a03bc003001a08440038075005606c42938059002a120405f80050002037406d849708da2e149a6815905aa049c1be80bb000a03fc82485b9051603943f686e113de234c7dd8505029501d6006800300b2001c0028f0b16f6283424b927480e709c4327400d80b201cc24d8497004e0034003805900e611b400080030142126c013846b092e1d2c24080bf0a7e1f5405d9269007a0ef429f802711d223dc432884111c223ec56b8bfd08920fd40f782e70dce3f54358808f006a06f457588de80e7000c02c84810a3a001c05f800506c2015c0138a0d01ba037c1f0857f0be2058c1ec83bd04de01c629f8c2318362fdc0388193006d01c647888f710ca238c47d82250bb6380a02bc05901e2001a001c059000e03c40388059000e00040018057093611b409540578006001c0008057227e480c0704057800201cc02c851d000e00142fa92e3049e0f74078802b233e0374053832104120a7c02b837d0096049202bc005070a046402b400380b2001c001846d0be1000e0018073034614e402c8007000a000404580751f7201dc5a980f10056283406d844d0e9608c406590d50fde082c62a932318a5032e0ce8c4f1d6a1cac765408b80b21474003808b093603cc1b087111ed9022e003805900e601e429c851d2696467c38883190b12094c1f0846b01bd01e628e832701ea467a039c53900b214740038005000206cc079923b004e4d2c5cc827101b6037c0a8846d07c2480c2c44059800e0014000800900b2054c09183fb07f20ff41a5807101aa034c1b08a450bea138c03c827d000e0024002805902460fec29c83fd00e20fe41a580d506c2034c2fa815300022914271807300f314e40d180291bde38bc75b8ecf18a6064439540718a72009c0d9807080b3001c004805902460fec1fe808b01de033a02cc0050012016408f812307f60ff429c8073019e04e400480590246001408f83fb0a7201cc0d181270d2a0004057914b01621754332873f162a030a039c0070c9e03b49a54059800e0004004807302460fec1fc83fd0a72016406d80790362031e18c8321053d01e629c80050002068c0148079058602bc08d80b1053e280c2ea82f10b120e6203cc00100a601e4160807b89760c6414f407980a601142b18bc1190631e4656819102e5016629c800101ae0bac013829f03660b0c160805903460ef40228bc080e7001c000800901c20bac0ac829f008617c4971832105860b04162816f23a21cfc2e983f907fa04a40298045036201bc2aa844511c5017e3a887f9000a02e481b81190b7201cc701887910fa21ec43b805f107501ce3a889d71392279c4ef885b00bf0fdc192404380020afc14f403f831e20442de89c8807b139401b402f8c52102476b4025800a045c05c401b83ce1152007c9d30cd617dc4ad8001001e25c43148e9d1c6a09046bd400f8cd617dc00281170125001e00280ff000e003c012804304fa0ed4039801b007a138403c807b10aa276c4cf890f07e21a2401f8385023a046c465889f16ca1364871802f0902016c02f81f7026901ee27085f704fa0ed41b0807b12ca26a44cb885f1232) (ReplayFast.packedGroup 6 0x24008802d01ba000c000803305ee0bec09180e7042e1a042c58459233e00ac21d817480670c640048011005a0374001803305e607942c3801108b217dc073919f00560ef400340338632001408f8003006610ec09b80a88067000c2c68319002208a400483830246164c677908f0f6d006e4a285bd1d0100661668049087d004600280110032046409b800f0006006c015801d00fa0ef45e5843b1ee2103405d85d3034203741d985f50479007600180a72146020200dc0050022006408c8137001e000c00d820d0152020400e81a10ba202ec13b9036803b000406e875f01ce17d46a98fcb09c5006e002801100320464001807d004e01cc7b7864f01b610ec13b80bb0342014a00cc003070d00460048123017202dc10e8003000207fc8af84430862110400c90490b2e006c18b87d704ee291401584e3006e0e0c008838906ad006e8248001045e0c5452284e3003600da008c003003a3a2c754801102e1007600183830712007474a8e9b1d26086c88b401d800609040be81711d8d006e6a98e451cd205f472940198e2a457c20e821d0006001400085f120c20bdc25a826f0d0a047c0928251045e12940a890590706162c1c480190b6e14fc0c6801b1dda39347258e552302394200dc0011ba237346ea91811b910066001858b26f242ec9a581b104960ef40c1400f800a000400489f50032015c00781230d06006c08f801d016e401405c401d893617d413980d304a1006e004812313ea000416886650036127c05785d480370024091800105a2199422189f500120064007812300021a0c16886650dfe120434285d50036065c00e8613022900be47788e9067623aa00ec0010032003c34289f50006001419386b30b464d2c93a81b3014e033a00dc5d9000600142fa826f04a2045405f8a0d01ba168c2c5873900bd003e4fa80330be6000c0078009003a048c24d800500c2006c0a884250b1a0d3405f802f1cfa27d4019800f003a018400180090246001424d801b02a210943db83830006003c004801d0246126c00289f50066018400d8151084a16342ab83350e2500be001858d0086089c0d4802f048600da017c003000200244ab886d12c225944ac8953072e0f9c11f868d0a020ce419d889312aa0b4437f855d0aae1994480895f0b7207ac14c401b800617cc00286df03821062007c065006627d42718061082e000c1b185f3003a006402b800500020024091806d017204646a9800f003625444b28959005e2572007c00f13b5019601980090b2e048a030c001200a00240918061093e1d54332406180120c4c09140599ae238941208e928067007400c89f5000a002402c827104e609bc01985350be2095405f8151024612040158079077a01c202cc25304a203642f840338002002418f826f0baa199200ec01900ae27d400280010012047c16886650246016429a85d5003a09bc129846d04a100760048001000a015c08f82d10cca175402c849b090216e437f800301b60194030807b006600744db85dd13790076001801d00b601ac02181e124aa0792019c8d30bba236a00ec2d70066001407f814d2492007203dc9770bba25f2019c9910bba265a00ec00306be001407f807b10fe00cc00a801d075e06cc47b407b800a03fc2ee82610c022214060803306e2351a030c787001200040028057023e0b4433285b90dfe000c07f895710da25844a88965116e25644a98501047e1a341f380611e561c0c7dd88030eb21804268852900f5018645b800312ae016c030817b0e722122032c0db0be60024000800500ae047c16886650f0e000c2dc86ff006e01944ab886d12c225444b2895912a61404346916305ba0f9c3ff88090f823d84268836700f725542ab895e80cb031472240598be2044c07084e300ca024a02bc0010a310066004801902450156001839719dd010e49a89310bba247200cc00900020c5433284430902010c00c800900020c543328319062e27d400180050baa49d425180550152009c0d783af077a015c17d8b85087627ec3a14057862e0c6401381af077a000c02b82f30b1a16d428d405781b617cc07440558032001418a831713ea0024000866524ea010c2dc831905aa000c07f805b00fa020405682f305f6077c00a934b0a4e0cd4145823f01d61b843748fbb101218044db814d11a5014e0738cbe808727d4021800900020c5409180190cae1992021c043000a055400c83190a6a009c93a80a880870bf400282f513ea054c0aa801906320c5c05581af0be60ef407440198012001400c82fd02a6048c24d806c8033002400083150cca27d400c404181f2048a00cc0050012048c24d849f0baa03c4057806d05e2047a006c43b0265002e2508122800f000c1af809102e22f82001c00b001a000c403800d0016000c0048019000e1cfc01040078016000c1148007000a00240e586fb0082048c24c8361141a037406f83e123d20f642f58609258e1622020c00d07f2205200cc0410e7e0062020c00d0016000c00480218b8a048a00cc00d07f60fe41fe8055003100360018009001a12640918021079a0102010c00b00120034001849902460ff401383f907f608a4002832102760b3416881af0ac601bc29e80208083002400680030932048c1fc83fb0e96001c0028001026e010405a80570dfe072c03780210086))) (q (ReplayFast.packedGroup 6 0x6600181d1000e00447828cee8023074400180110036162c00c401b800e100c8aa802704fa1d8a00cc227002207440078007000600040198401004e00a413e81b1063247cc0b0868508761edc65f8cdf04820152008c1d1005e006400881b3001e001c28e8003006610041de80fd15760c5c0b0851a803300440d9800f000e1474002800108060ffc1de80fd15760c5c009827302c21a1409385f300723cb400d40118366003c003851d0006162c2d085a90b1a100c1ff9201077a0d2c21d80fd0022006418f81c6805f07440038003005e309c2c583ff00060d7c1a58182801f000c003869f001d00be3298bca801f001c0018db1001d00ae0018007080214f429c820d045206bc04c809f03ca1edc00e821f0043000473b806f13ee1bfc05b401d800e100404b400f804200740078003000a40740f287b7005600bc013804f0a7900be0f28003004e06cc0ce83bd108223b4470806317a500ae0018021000a40740f2801d0f6e003c0158027184d00b618b8319004e06ba00ec0010d0a0bf400e402b8042000c002901d03ca1edc67780030042001480e81e50f6e00ac00a81b3001e001c01787f1045206bc190839f005a078c0008009007e15844fb88210cc900fe649848b010a210a017c00700061012016c1e500b900ae00783bd001e00ac0108003000a40740f2802d02a6007409e402d83ca000c00086850f6e309a010c0030706000c00080070b0e162c0078005080240740138f6f0a7a0ef401080df16360222010c0070802003c0018005203a162c0138f6f077a14f42c380011f9617a4044401d801e00041ed400f81da001c001869f001d006e001807d06960d7c04e8077005e06a200cc00306be00b2007c00700660e6c00c801b03ca003c00180070066100421d851d06be0c6c1d381cb037623f448288431226013467381770351006e0038003003a001200cc019001e001c0018005003600766d8901c8037000c2c380010b160bec00386830bd2147400281e11ede04a4010811f015e02c41c183a70baa1bfc0d1803f1ce1006600780e104e6000c1b18001008200642ec8113155a007489f831901021edc7ed801b199e34240438df68083000c34f80068073000c21d807d06c602746fb8ce6805b06ec04d4019801e0384139800700060d8c00280010012006400e85870b16093c58d80d10252068c01c92ed20b247a439c802d00422b7420280c9023e02bc05885d5069a19943c1839d04ae00fc2a88ed88073000c2c58007000a14dc80e81150802025409c8fc7023e048456f81b9018500b60d1800306c613cc6fb8d068033003c07082730006000403381e50032093c34287b719de006e001843b076a14f4163819d11c10066001806703ca00140008159022644fc8a583190f6e029421d8d18801f02fc0038003000a00040a880d302a60354076801906421b7400d9203003a07943db8e7d000607943db802d044e003c66f824300a9003e00183631cba003c01b401b800e000c00085d90bee17d434286b70b163dbc8f4801a8067000c1c1401b800a2b7400383e30a7a2ce42dc801b0162046401e80748037000c00384050a7a0d8c00280ff000200241ce8667052a095c407803d2235006600180d5000a054c0698151000e00040f080190bee1a1434f858a803300140a880d301aa03b47ed815303c200049018033006e006400d8e7d005a06640f18243184e0644472402d926a09d448e401b8006006c00340198006001c00c801b8d3e1eda00ccbd31a32333c67c819104862392007c00302e20ccc1218198801705e4003c00900160104003400b8036001c0058019157617c42fa82f7226d002e00380090fa2000c00d83630016001c0078001082e006412a8abb0ba200b407e85310d2e138c01c92031f960c5418c822f015600fc187843b24b23342016c00f000e006455d85d104aa006c18b8279005a00fc2718e808067000c002800102a6123a00ec0030002162c2c392031559006e0048bd7000d002e003800917ae002a008c00501fa004c8a5400b800e00240058011000e000c0028009003617d42f8827305ee09440a88af1203a047c0848123027603cc00e401b80060014019801b02aa020200dc03305e60bec00d4033800e00b400d827307b2044a00dc4e3003500b600086828037003c0029011005a001c01989d7003602cc2e889c10b763a0200dc9d70ba6006a019c0052022001c0048675024500b60018363137627644ca896313da0d4c2ef8058804b008400182ed01f6172a008c0110032011c2fa8025000e00240368122804b000c00092032282280c0404019800e00245ab40118012002c003c009002208a400c80070042042c0d840218002031a003c019002208a4001800902461274012802101021e940034021804a00140008a03023602e2003c0110012048c24c80190452056406f849d0056001454d80e7000e29941de401980060e1c00880050012006408c8020803300cc0048011005a0374114801904a2039c00180010246085c1c186830b1a161c2c98459040a421c9a584b1217602b43a1403380120044016800501ba08a400c825101ce047c00185cb0102048c2c98383269606cc083804b00d10066002811f00060c64019808103be000c03e801900120044114800f024612741a68593070644cc12340338632) (q (ReplayFast.packedGroup 5 0x1f407d85690b0e01440168311109a21440118854805b004c0038527002a0f8c001898d13662754011c50d0746144a00fc00707fe004c006800b0006007c0098007001a100401383ff0016149c01a80110006000449788450b16006c16a8315038e23f401d888f015e246c0e180210f6e0074340843b237e49646654021802221140b585cf0026005400383e300060c4479e843b04b60ae448e401b8006001c1ff858b08020044422892f00260054007800102c21a1421d87b706210036009800f000e000c000801b002e1004013802904fa06c418c820100fe162c0b086850019005e0108035002600440038003002e24947e380230146026400f402592f60792011c0350396000c0028001008a1bfc4d3802300fa045c08c86f712d5008e8c58011124a003c001925301ee06ea010c00323fd007e0f2897b03c1005e01a8013001e001c00280010012151c0e5806f0cce1bfc1628315008a047c04c81608027001c001869f002e000c2c58013036608040d782290e4a001a009c003000e36c4003800f0a3a007c07e8abb0042004c13c8273007a1d4400280ff11ea210447288e711c605ac0fe82d7055608541488ba2803f000c00b858b001e007c92983b300461d0a00fc01f004714f401e401f800e005c02d80030b0e15a4007851d07c623d442081fd077a0c4404686cb0f120d7c0d1879100a223c200bc017008214f402080170042149c186801f002224bc0078003000a03fc000802d108a01fc0b08685116610ec3db8fbd1269005e00380030d3e005a00cc0070806000c00281e5049a055403e40178366004400780070a3a000c00280010032005c0ce88e1108223b447a81e5004a492c03e815511ce23ec07d808305ba0c9c8f988df01fa2394156886504be0c741de81c5186d005e0d980110006000401e88e12496005a00ec00f0006040c3db40198eba001a008c00703a200c40e8800700060044782801d0046309c00c8021001e000c017801f087600b40b0401f800e100c106801f0a7100be003853d08060ef200cc023003100ae001835e8047004400e8021000607440038f05001e00043298cbf00821edc90086810d0a0c5c18c82f7035e039c2f4853e8043003c003851d01fa2aec13e853e803b000c003869f000600441af800703a23c14007851d000214f429c802f0802008c015809f0d02014458d801d0202087c65f8653004100be00880070a7a063429c800306be0744782800f0a3a000401380e3005e1edc3298ce70d021a140288603062a171c087870a805f000c0e8800700223c1400780190876050c6a780370006074400380111e0a089c1208f350311) (ReplayFast.packedGroup 4 0xc00383e30a3a003c009801500660ffc200835f004e00a413e8001000a016c03f807d002e080409881b10ad2161c9bc852700a200b41888595109a214442a81cd0fbd00160008013000e00cc200802907fe002c008800f0006001418c820102c224bc2c58845001a10ec8f74005800e00cc28e8005066200640098401004e00a413e83ff0022000c0d88115038e149c3f882d5103615840f289f7125e003448d81c30041001600c80010026001c01984010052002c0028c9125362b72000c013000e00cc200802907fe004400080090a8e005c00c866700360804103819a803700242a38001002e00643338013000e00cc2008027005209f41ff8011000604540e4802503350066009800700661004013802904fa0c5419090590362149c00d40178026001c0198401004e003c28e802904fa000c1af83ff0016005400280ff0002002402d807f00fa080417c8131036204542b485870a4e1fc415481391f960144301802d0cc21a3c188884d10a2217441e885509b6059c09686fd23410036008892f0b9e211400189270016001c1f1800501fe00043db801d065e22cc21d891f0a0641e2005c011000e00d4006800b002e100c2d285ab0032072c1b7400b8026001c006800b0056149c00a800f0a3a0f8c00183ff08021fc400f805b00fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40935 : (runProg 6 (evenMask 217) (s40935,get4 s40935 0) p40935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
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
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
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
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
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
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h66 h67 h69 h73 h74 h82 h83 h85 h89 h100 h101 h111 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z830 81)
  have u121 := (R u113 (R u81 Z2519 81) 113)
  have good : Claims4 f s40935 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1232 96),Z4749,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),(R Z6801 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3078,(R (R (R Z7574 u21 21) u83 83) u85 85),Z3078,Z3078⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4111,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1458 96),(R Z5153 u100 100),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,(R Z6961 u83 83),Z2242,Z2242⟩,⟨(R Z3258 u111 111),(R (R Z7685 u21 21) u85 85),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z621,(R u81 Z4322 81),Z621,Z621⟩,⟨(R u32 Z1627 32),Z5797,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2409 48),Z7133,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3462⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R u81 Z4558 81) u100 100),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R (R Z6468 u21 21) u85 85),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2822,(R Z7410 u82 82),Z2822,Z2822⟩,Z3674⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3879,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1312,Z4819,Z1312,Z1312⟩,⟨Z2141,(R (R Z6822 u21 21) u85 85),Z2141,Z2141⟩,⟨Z3109,(R Z7599 u83 83),Z3109,Z3109⟩⟩,⟨⟨Z395,(R u81 Z4170 81),Z395,Z395⟩,⟨(R Z1515 u89 89),(R Z5225 u100 100),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2287 112),Z6996,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3321,Z7735,Z3321,Z3321⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4379,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),(R (R Z5983 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2485 112),(R Z7296 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3509⟩,⟨⟨Z1004,(R u81 Z4602 81),Z1004,Z1004⟩,⟨(R u101 Z1955 101),(R (R Z6491 u21 21) u85 85),(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2869,(R Z7442 u89 89),Z2869,Z2869⟩,Z3708⟩⟩,⟨⟨⟨Z264,(R u81 Z3986 81),Z264,Z264⟩,⟨Z1374,Z4946,Z1374,Z1374⟩,⟨(R u74 Z2177 74),Z6850,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R (R Z7639 u21 21) u85 85) u89 89),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z518,(R u81 Z4218 81),Z518,Z518⟩,⟨(R u96 Z1547 96),(R Z5378 u100 100),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,Z7059,Z2340,Z2340⟩,⟨Z3372,Z7768,Z3372,Z3372⟩⟩,⟨⟨Z721,(R u81 Z4438 81),Z721,Z721⟩,⟨(R Z1735 u50 50),Z6162,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u49 Z2682 49),(R Z7330 u83 83),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3564⟩,⟨⟨(R Z1119 u21 21),(R u81 Z4650 81),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1998 u37 37),Z6725,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2965,(R (R Z7497 u82 82) u83 83),Z2965,Z2965⟩,Z3762⟩⟩,⟨⟨⟨Z309,(R u81 Z4050 81),Z309,Z309⟩,⟨(R u32 Z1420 32),Z5052,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2214,Z6896,Z2214,Z2214⟩,⟨Z3205,(R (R Z7658 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u81 Z4258 81),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1578 32),(R Z5544 u100 100),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),(R Z7104 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3432⟩,⟨⟨(R Z775 u111 111),(R u81 Z4502 81),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R (R Z6402 u21 21) u83 83) u85 85),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7351 u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3632⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R u81 Z4702 81),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z2028 u111 111),Z6770,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3018,(R Z7527 u82 82),Z3018,Z3018⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1241 96),Z4768,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,(R (R Z6807 u83 83) u89 89),Z2084,Z2084⟩,⟨Z3086,(R (R Z7578 u83 83) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z375,(R u81 Z4122 81),Z375,Z375⟩,⟨Z1473,Z5163,Z1473,Z1473⟩,⟨(R u48 Z2249 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7692 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z633,(R u81 Z4334 81),Z633,Z633⟩,⟨(R u32 Z1634 32),Z5837,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2457 48),Z7141,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3467⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R u81 Z4566 81) u100 100),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R (R Z6476 u21 21) u85 85),Z1924,Z1924⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R Z7423 u21 21) u85 85) u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3680⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3883,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R Z1333 u10 10),(R Z4864 u100 100),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2159 u10 10),(R (R Z6826 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3121,(R Z7617 u83 83),Z3121,Z3121⟩⟩,⟨⟨Z403,Z4179,Z403,Z403⟩,⟨Z1519,(R Z5248 u100 100),Z1519,Z1519⟩,⟨Z2307,Z7004,Z2307,Z2307⟩,⟨Z3326,Z7739,Z3326,Z3326⟩⟩,⟨⟨Z671,(R u81 Z4394 81),Z671,Z671⟩,⟨(R u96 Z1653 96),Z6039,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2645,(R (R Z7309 u82 82) u89 89),Z2645,Z2645⟩,Z3515⟩,⟨⟨Z1015,(R u81 Z4618 81),Z1015,Z1015⟩,⟨(R u101 Z1959 101),Z6535,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2876,Z7450,Z2876,Z2876⟩,Z3716⟩⟩,⟨⟨⟨Z287,(R u81 Z4002 81),Z287,Z287⟩,⟨Z1380,Z4996,Z1380,Z1380⟩,⟨(R u74 Z2182 74),Z6865,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3163,(R (R Z7643 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4227,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z5393,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),(R (R Z7082 u82 82) u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,Z7782,Z3385,Z3385⟩⟩,⟨⟨Z745,(R u81 Z4454 81),Z745,Z745⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z6287,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨Z2742,(R (R Z7336 u21 21) u85 85),Z2742,Z2742⟩,Z3591⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R u81 Z4662 81),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2002,(R Z6735 u83 83),Z2002,Z2002⟩,⟨Z2984,(R (R (R Z7505 u21 21) u82 82) u85 85),Z2984,Z2984⟩,Z3767⟩⟩,⟨⟨⟨Z316,(R u81 Z4066 81),Z316,Z316⟩,⟨(R u32 Z1430 32),Z5064,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,Z6927,Z2223,Z2223⟩,⟨Z3210,(R (R Z7671 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z590,(R (R u81 Z4274 81) u100 100),Z590,Z590⟩,⟨(R u32 Z1582 32),Z5592,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3437⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R u81 Z4514 81) u100 100),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1821,(R Z6434 u83 83),Z1821,Z1821⟩,⟨Z2787,Z7360,Z2787,Z2787⟩,Z3641⟩,⟨⟨Z1201,(R u81 Z4714 81),Z1201,Z1201⟩,⟨(R u48 Z2038 48),Z6776,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3031,(R Z7548 u82 82),Z3031,Z3031⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3869,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1247 96),Z4775,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6812 u83 83),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3093,(R (R Z7585 u83 83) u89 89),Z3093,Z3093⟩⟩,⟨⟨Z380,(R u81 Z4138 81),Z380,Z380⟩,⟨(R Z1487 u21 21),Z5176,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2259 48),(R (R Z6977 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7701 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z640 u9 9),(R u81 Z4350 81),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1640 32),Z5864,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2464 48),Z7159,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3495⟩,⟨⟨Z992,(R (R u81 Z4578 81) u100 100),Z992,Z992⟩,⟨Z1943,(R (R Z6481 u21 21) u85 85),Z1943,Z1943⟩,⟨Z2841,(R (R Z7428 u21 21) u85 85),Z2841,Z2841⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z199 1),(R u81 Z3907 81),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1360,Z4921,Z1360,Z1360⟩,⟨(R u74 Z2166 74),(R Z6830 u89 89),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3128 u57 57),(R Z7627 u83 83),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u74 Z498 74),(R u81 Z4194 81),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1523 32),(R Z5271 u100 100),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2319 u37 37),Z7027,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3335,Z7753,Z3335,Z3335⟩⟩,⟨⟨(R Z694 u10 10),(R u81 Z4410 81),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1658 96),(R Z6059 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7317 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3534⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R u81 Z4630 81),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1967,Z6593,Z1967,Z1967⟩,⟨Z2887,Z7469,Z2887,Z2887⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R u81 Z4018 81),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z5017 u100 100),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2203,Z6871,Z2203,Z2203⟩,⟨Z3182,(R (R Z7649 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4239,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),Z5404,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),(R Z7092 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3395,Z7787,Z3395,Z3395⟩⟩,⟨⟨Z761,(R u81 Z4470 81),Z761,Z761⟩,⟨Z1765,(R (R Z6304 u21 21) u85 85),Z1765,Z1765⟩,⟨Z2749,(R (R Z7340 u21 21) u85 85),Z2749,Z2749⟩,Z3613⟩,⟨⟨Z1148,Z4671,Z1148,Z1148⟩,⟨(R u101 Z2007 101),Z6742,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R (R Z7509 u21 21) u82 82) u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3774⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R u81 Z4082 81) u100 100),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1444 96),Z5082,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2230,Z6936,Z2230,Z2230⟩,⟨Z3233,(R (R Z7675 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u74 Z595 74),(R u81 Z4290 81),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1602 96),(R Z5759 u100 100),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2399,(R (R Z7115 u21 21) u85 85),Z2399,Z2399⟩,Z3447⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R u81 Z4530 81),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1828,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1828,Z1828⟩,⟨Z2797,Z7368,Z2797,Z2797⟩,Z3647⟩,⟨⟨(R u32 Z1210 32),(R u81 Z4730 81),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),Z6787,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7561 u82 82),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨Z159,Z3875,Z159,Z159⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4791,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6816 u83 83),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3103,(R Z7591 u83 83),Z3103,Z3103⟩⟩,⟨⟨Z386,(R u81 Z4154 81),Z386,Z386⟩,⟨Z1502,Z5196,Z1502,Z1502⟩,⟨(R u112 Z2274 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3317,(R Z7721 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z648,(R u81 Z4366 81),Z648,Z648⟩,⟨(R u96 Z1645 96),(R Z5977 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2478 112),Z7168,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3501⟩,⟨⟨Z997,(R Z4587 u100 100),Z997,Z997⟩,⟨Z1950,(R (R Z6486 u21 21) u85 85),Z1950,Z1950⟩,⟨Z2864,(R (R Z7432 u21 21) u85 85),Z2864,Z2864⟩,Z3701⟩⟩,⟨⟨⟨Z257,(R u81 Z3951 81),Z257,Z257⟩,⟨Z1369,Z4938,Z1369,Z1369⟩,⟨Z2170,(R Z6836 u89 89),Z2170,Z2170⟩,⟨Z3135,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3135,Z3135⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u81 Z4210 81),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1533 32),Z5333,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u101 Z2329 101),Z7034,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3352,Z7759,Z3352,Z3352⟩⟩,⟨⟨(R u74 Z703 74),(R u81 Z4422 81),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1712,(R (R Z6124 u21 21) u85 85),Z1712,Z1712⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R Z7323 u83 83),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,Z3557⟩,⟨⟨Z1107,Z4639,Z1107,Z1107⟩,⟨Z1976,(R Z6717 u82 82),Z1976,Z1976⟩,⟨Z2946,(R (R (R Z7490 u82 82) u83 83) u89 89),Z2946,Z2946⟩,Z3758⟩⟩,⟨⟨⟨(R Z299 u66 66),(R u81 Z4034 81),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1413,Z5036,Z1413,Z1413⟩,⟨Z2207,Z6878,Z2207,Z2207⟩,⟨Z3191,(R (R Z7654 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z557,Z4247,Z557,Z557⟩,⟨(R u32 Z1574 32),Z5432,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),(R Z7098 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3425,Z7834,Z3425,Z3425⟩⟩,⟨⟨Z771,(R u81 Z4486 81),Z771,Z771⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R (R Z6355 u21 21) u82 82) u85 85),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2775,(R Z7344 u89 89),Z2775,Z2775⟩,Z3617⟩,⟨⟨Z1168,(R u81 Z4686 81),Z1168,Z1168⟩,⟨(R u101 Z2015 101),(R Z6766 u83 83),(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2999,(R (R Z7516 u82 82) u89 89),Z2999,Z2999⟩,Z3821⟩⟩,⟨⟨⟨Z346,(R u81 Z4098 81),Z346,Z346⟩,⟨(R u96 Z1451 96),Z5146,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2237 u111 111),(R Z6953 u82 82),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3248,(R (R Z7681 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨(R u74 Z606 74),(R u81 Z4306 81),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1606 96),(R Z5770 u100 100),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R Z7124 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3455⟩,⟨⟨Z897,(R u81 Z4546 81),Z897,Z897⟩,⟨Z1843,(R (R Z6458 u21 21) u85 85),Z1843,Z1843⟩,⟨Z2807,Z7395,Z2807,Z2807⟩,Z3656⟩,⟨⟨(R u32 Z1218 32),(R Z4741 u100 100),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),(R (R Z6795 u82 82) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3052,(R (R (R Z7569 u21 21) u83 83) u85 85),Z3052,Z3052⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1235 96),Z4751,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),(R Z6802 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3080,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z353,(R u81 Z4114 81),Z353,Z353⟩,⟨Z1463,(R Z5155 u100 100),Z1463,Z1463⟩,⟨(R u48 Z2243 48),(R Z6965 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3260 u111 111),(R (R Z7686 u21 21) u85 85),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z622,(R u81 Z4326 81),Z622,Z622⟩,⟨(R u32 Z1629 32),Z5800,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),Z7134,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3463⟩,⟨⟨Z941,(R Z4559 u100 100),Z941,Z941⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R Z6469 u21 21) u85 85),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2823,(R (R (R Z7411 u21 21) u83 83) u85 85),Z2823,Z2823⟩,Z3675⟩⟩,⟨⟨⟨Z184,Z3880,Z184,Z184⟩,⟨Z1314,(R Z4860 u100 100),Z1314,Z1314⟩,⟨Z2144,(R (R Z6823 u21 21) u85 85),Z2144,Z2144⟩,⟨Z3113,(R Z7602 u83 83),Z3113,Z3113⟩⟩,⟨⟨Z398,(R u81 Z4174 81),Z398,Z398⟩,⟨(R Z1516 u85 85),Z5228,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2292 u100 100),Z6998,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3322,Z7736,Z3322,Z3322⟩⟩,⟨⟨(R Z667 u73 73),(R (R u81 Z4382 81) u100 100),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1650 96),(R Z5986 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 (R Z2487 u111 111) 112),Z7305,(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,Z3510⟩,⟨⟨Z1005,(R u81 Z4606 81),Z1005,Z1005⟩,⟨(R u101 Z1956 101),(R (R Z6492 u21 21) u85 85),(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨Z2870,Z7444,Z2870,Z2870⟩,Z3710⟩⟩,⟨⟨⟨Z266,(R u81 Z3990 81),Z266,Z266⟩,⟨Z1375,Z4972,Z1375,Z1375⟩,⟨(R u74 Z2178 74),Z6851,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R (R Z7640 u21 21) u85 85) u89 89),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z519,Z4219,Z519,Z519⟩,⟨(R u96 Z1548 96),(R Z5380 u100 100),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u101 Z2341 101),Z7064,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3378,Z7776,Z3378,Z3378⟩⟩,⟨⟨Z724,(R u81 Z4442 81),Z724,Z724⟩,⟨(R Z1736 u50 50),(R (R Z6245 u21 21) u85 85),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u49 Z2686 49),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3566⟩,⟨⟨Z1137,(R u81 Z4654 81),Z1137,Z1137⟩,⟨(R Z1999 u37 37),Z6726,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7499 u82 82) u83 83),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3763⟩⟩,⟨⟨⟨Z310,(R u81 Z4054 81),Z310,Z310⟩,⟨(R u32 Z1424 32),Z5055,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,Z6897,Z2217,Z2217⟩,⟨Z3206,(R (R Z7659 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z565,(R u81 Z4262 81),Z565,Z565⟩,⟨(R u32 Z1579 32),(R Z5547 u100 100),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3433⟩,⟨⟨Z777,(R u81 Z4506 81),Z777,Z777⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z6403 u21 21) u83 83) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2783 u114 114) u117 117),Z7353,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3633⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4703,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2030,Z6772,Z2030,Z2030⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7532 u82 82),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1242 96),Z4769,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2105 u9 9),(R Z6808 u83 83),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3087,(R (R Z7579 u83 83) u89 89),Z3087,Z3087⟩⟩,⟨⟨Z377,(R u81 Z4126 81),Z377,Z377⟩,⟨Z1478,Z5168,Z1478,Z1478⟩,⟨(R u48 Z2253 48),(R (R Z6972 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7695 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z634,(R u81 Z4338 81),Z634,Z634⟩,⟨(R u32 Z1636 32),Z5839,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2458 48),Z7143,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3488⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R u81 Z4570 81) u100 100),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1937,(R (R Z6477 u21 21) u85 85),Z1937,Z1937⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7424 u21 21) u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3682⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3884,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u74 Z1349 74),Z4885,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2162 u10 10),(R (R Z6827 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3125,(R Z7618 u83 83),Z3125,Z3125⟩⟩,⟨⟨Z404,(R u81 Z4182 81),Z404,Z404⟩,⟨(R u32 Z1520 32),Z5250,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2308,Z7017,Z2308,Z2308⟩,⟨Z3327,Z7740,Z3327,Z3327⟩⟩,⟨⟨Z680,(R u81 Z4398 81),Z680,Z680⟩,⟨(R u96 Z1654 96),(R Z6046 u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2646,(R Z7311 u82 82),Z2646,Z2646⟩,Z3527⟩,⟨⟨Z1034,Z4619,Z1034,Z1034⟩,⟨(R u101 Z1960 101),Z6549,(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨Z2878,Z7451,Z2878,Z2878⟩,Z3718⟩⟩,⟨⟨⟨Z288,(R u81 Z4006 81),Z288,Z288⟩,⟨Z1385,(R Z5013 u100 100),Z1385,Z1385⟩,⟨Z2183,Z6868,Z2183,Z2183⟩,⟨Z3179,(R (R Z7645 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R u81 Z4230 81),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z5395,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3392,Z7783,Z3392,Z3392⟩⟩,⟨⟨Z747,(R u81 Z4458 81),Z747,Z747⟩,⟨(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),(R (R Z6301 u21 21) u85 85),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114)⟩,⟨Z2743,(R (R Z7337 u21 21) u85 85),Z2743,Z2743⟩,Z3593⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4663,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z2003 u37 37),(R (R Z6736 u21 21) u85 85),(R Z2003 u37 37),(R Z2003 u37 37)⟩,⟨Z2985,(R (R (R Z7506 u21 21) u82 82) u85 85),Z2985,Z2985⟩,Z3769⟩⟩,⟨⟨⟨Z320,(R u81 Z4070 81),Z320,Z320⟩,⟨(R u32 Z1431 32),(R Z5078 u100 100),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2224,Z6930,Z2224,Z2224⟩,⟨Z3211,(R (R Z7672 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R Z591 u10 10),(R u81 Z4278 81),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1599 96),(R Z5666 u100 100),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R (R Z7112 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3439⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R u81 Z4518 81),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1822,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1822,Z1822⟩,⟨Z2791,Z7363,Z2791,Z2791⟩,Z3642⟩,⟨⟨(R u32 Z1203 32),(R u81 Z4718 81),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),Z6777,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3032,(R Z7551 u82 82),Z3032,Z3032⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3872,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1250,Z4778,Z1250,Z1250⟩,⟨Z2110,(R Z6813 u83 83),Z2110,Z2110⟩,⟨Z3094,(R (R Z7586 u83 83) u89 89),Z3094,Z3094⟩⟩,⟨⟨Z382,(R u81 Z4142 81),Z382,Z382⟩,⟨(R Z1488 u21 21),Z5179,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2260 48),(R (R Z6978 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7703 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z643 u9 9),(R u81 Z4354 81),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1642 32),Z5955,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2469 48),Z7160,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3496⟩,⟨⟨Z993,(R Z4579 u100 100),Z993,Z993⟩,⟨(R Z1945 u37 37),(R (R Z6482 u21 21) u85 85),(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2847,(R (R Z7429 u21 21) u85 85),Z2847,Z2847⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u81 Z3915 81),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1362,Z4924,Z1362,Z1362⟩,⟨Z2167,(R Z6832 u89 89),Z2167,Z2167⟩,⟨(R Z3130 u57 57),(R Z7630 u83 83),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u74 Z501 74),(R u81 Z4198 81),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1530 32),(R Z5273 u100 100),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u101 Z2326 101),Z7028,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3337,Z7754,Z3337,Z3337⟩⟩,⟨⟨Z695,(R u81 Z4414 81),Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6121 u21 21) u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7318 u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3536⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R u81 Z4634 81),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1968,Z6638,Z1968,Z1968⟩,⟨Z2890,Z7477,Z2890,Z2890⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R u81 Z4022 81),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z5019 u100 100),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2204,Z6872,Z2204,Z2204⟩,⟨Z3184,(R (R Z7650 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z544,(R u81 Z4242 81),Z544,Z544⟩,⟨Z1570,Z5406,Z1570,Z1570⟩,⟨(R u48 Z2360 48),(R Z7093 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3397,Z7796,Z3397,Z3397⟩⟩,⟨⟨Z762,(R (R u81 Z4474 81) u100 100),Z762,Z762⟩,⟨Z1770,(R (R Z6349 u82 82) u83 83),Z1770,Z1770⟩,⟨Z2750,(R (R Z7341 u21 21) u85 85),Z2750,Z2750⟩,Z3614⟩,⟨⟨Z1154,(R u81 Z4674 81),Z1154,Z1154⟩,⟨Z2009,Z6744,Z2009,Z2009⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R (R Z7510 u21 21) u82 82) u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3793⟩⟩,⟨⟨⟨Z334,(R u81 Z4086 81),Z334,Z334⟩,⟨(R u96 Z1445 96),Z5086,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2231,Z6939,Z2231,Z2231⟩,⟨Z3234,(R (R Z7676 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z600,(R u81 Z4294 81),Z600,Z600⟩,⟨(R u96 Z1603 96),(R Z5761 u100 100),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3451⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R u81 Z4534 81),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1830,(R (R Z6453 u21 21) u85 85),Z1830,Z1830⟩,⟨Z2801,Z7381,Z2801,Z2801⟩,Z3649⟩,⟨⟨(R u32 Z1212 32),Z4733,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),Z6792,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7565 u82 82),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨Z160,Z3876,Z160,Z160⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4793,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3104,(R Z7593 u83 83),Z3104,Z3104⟩⟩,⟨⟨Z389,(R u81 Z4158 81),Z389,Z389⟩,⟨Z1508,Z5202,Z1508,Z1508⟩,⟨(R u112 Z2275 112),(R Z6987 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3318,(R Z7730 u89 89),Z3318,Z3318⟩⟩,⟨⟨Z654,(R u81 Z4370 81),Z654,Z654⟩,⟨(R u96 Z1646 96),(R Z5979 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2480 112),Z7170,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3503⟩,⟨⟨Z998,(R u81 Z4590 81),Z998,Z998⟩,⟨(R u101 Z1951 101),(R (R Z6488 u21 21) u85 85),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2865,(R (R Z7433 u21 21) u85 85),Z2865,Z2865⟩,Z3703⟩⟩,⟨⟨⟨Z261,(R u81 Z3974 81),Z261,Z261⟩,⟨Z1371,Z4940,Z1371,Z1371⟩,⟨(R u74 Z2171 74),(R Z6837 u89 89),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3141,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3141,Z3141⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4211,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1534 32),Z5357,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2330 101),Z7035,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3353,Z7762,Z3353,Z3353⟩⟩,⟨⟨Z705,(R u81 Z4426 81),Z705,Z705⟩,⟨Z1723,Z6130,Z1723,Z1723⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7325 u83 83),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3559⟩,⟨⟨Z1108,(R u81 Z4642 81),Z1108,Z1108⟩,⟨Z1977,(R Z6718 u83 83),Z1977,Z1977⟩,⟨Z2958,(R (R Z7491 u82 82) u83 83),Z2958,Z2958⟩,Z3759⟩⟩,⟨⟨⟨Z300,(R u81 Z4038 81),Z300,Z300⟩,⟨(R u32 Z1414 32),Z5038,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2209,(R Z6888 u83 83),Z2209,Z2209⟩,⟨Z3193,(R (R Z7655 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u81 Z4250 81),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1575 32),(R Z5464 u100 100),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R Z7100 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3427,Z7835,Z3427,Z3427⟩⟩,⟨⟨(R Z772 u111 111),(R u81 Z4490 81),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6365 u82 82),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2776,(R Z7346 u89 89),Z2776,Z2776⟩,Z3618⟩,⟨⟨(R Z1172 u21 21),(R u81 Z4690 81),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u101 Z2016 101),(R (R Z6767 u21 21) u85 85),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3005,(R (R Z7520 u82 82) u89 89),Z3005,Z3005⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R u81 Z4102 81),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),(R Z5149 u100 100),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2238 u111 111),(R Z6954 u82 82),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3250,(R (R Z7682 u21 21) u85 85),Z3250,Z3250⟩⟩,⟨⟨(R u74 Z607 74),(R u81 Z4310 81),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1607 96),(R Z5772 u100 100),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),Z7128,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3456⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4547,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1844,(R (R Z6460 u21 21) u85 85),Z1844,Z1844⟩,⟨(R Z2810 u51 51),Z7397,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3658⟩,⟨⟨(R u32 Z1219 32),Z4743,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),(R Z6796 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3054,(R (R (R Z7571 u21 21) u83 83) u85 85),Z3054,Z3054⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1236 96),Z4752,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2079 u100 100),(R Z6804 u82 82),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3081,(R (R (R Z7576 u21 21) u83 83) u85 85),Z3081,Z3081⟩⟩,⟨⟨Z354,(R u81 Z4118 81),Z354,Z354⟩,⟨Z1466,Z5158,Z1466,Z1466⟩,⟨(R u48 Z2247 48),(R Z6966 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3261 u111 111),(R Z7688 u89 89),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z628,(R (R u81 Z4330 81) u100 100),Z628,Z628⟩,⟨(R u32 Z1630 32),Z5819,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2411 48),Z7135,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3464⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R u81 Z4562 81) u100 100),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R Z6472 u21 21) u85 85),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2833,(R (R Z7412 u83 83) u89 89),Z2833,Z2833⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3881,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1316,(R Z4861 u100 100),Z1316,Z1316⟩,⟨Z2157,(R (R Z6824 u21 21) u85 85),Z2157,Z2157⟩,⟨Z3115,(R Z7603 u83 83),Z3115,Z3115⟩⟩,⟨⟨Z400,Z4175,Z400,Z400⟩,⟨(R (R Z1517 u85 85) u89 89),Z5235,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2295,Z6999,Z2295,Z2295⟩,⟨Z3323,Z7737,Z3323,Z3323⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u81 Z4386 81),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1651 96),Z6005,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z7307 u82 82) u83 83),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3512⟩,⟨⟨Z1008,(R u81 Z4610 81),Z1008,Z1008⟩,⟨(R u101 Z1957 101),(R Z6518 u89 89),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2872,Z7448,Z2872,Z2872⟩,Z3712⟩⟩,⟨⟨⟨Z267,(R u81 Z3994 81),Z267,Z267⟩,⟨Z1376,Z4979,Z1376,Z1376⟩,⟨(R u74 Z2180 74),Z6852,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7641 u21 21) u85 85) u89 89),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z522,(R u81 Z4222 81),Z522,Z522⟩,⟨(R u96 Z1549 96),Z5383,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2344 u111 111),Z7066,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3380,Z7778,Z3380,Z3380⟩⟩,⟨⟨Z735,(R u81 Z4446 81),Z735,Z735⟩,⟨(R Z1737 u50 50),(R (R Z6246 u21 21) u85 85),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u49 Z2692 49),(R (R Z7333 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3572⟩,⟨⟨Z1141,(R u81 Z4658 81),Z1141,Z1141⟩,⟨(R Z2000 u37 37),Z6732,(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3764⟩⟩,⟨⟨⟨Z314,(R u81 Z4058 81),Z314,Z314⟩,⟨(R u32 Z1425 32),Z5058,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,Z6899,Z2218,Z2218⟩,⟨Z3207,(R (R Z7668 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨(R Z587 u10 10),(R u81 Z4266 81),(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u32 Z1580 32),Z5582,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),(R (R Z7108 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3434⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R u81 Z4510 81),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1819,(R (R (R Z6404 u21 21) u83 83) u85 85),Z1819,Z1819⟩,⟨(R Z2784 u117 117),Z7355,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3637⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R u81 Z4706 81),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),Z6773,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7533 u82 82),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1244 96),Z4770,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6809 u83 83),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3088,(R (R Z7582 u83 83) u89 89),Z3088,Z3088⟩⟩,⟨⟨Z378,(R u81 Z4130 81),Z378,Z378⟩,⟨Z1479,Z5173,Z1479,Z1479⟩,⟨(R u48 Z2254 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7698 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z638,(R u81 Z4342 81),Z638,Z638⟩,⟨(R u32 Z1638 32),Z5848,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2460 48),Z7156,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3489⟩,⟨⟨Z989,(R (R u81 Z4574 81) u100 100),Z989,Z989⟩,⟨Z1941,(R (R Z6478 u21 21) u85 85),Z1941,Z1941⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7425 u21 21) u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3683⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3885,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u74 Z1352 74),Z4899,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2164,(R (R Z6828 u21 21) u85 85),Z2164,Z2164⟩,⟨(R Z3126 u57 57),(R Z7619 u83 83),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z405,(R u81 Z4186 81),Z405,Z405⟩,⟨(R u32 Z1521 32),(R Z5269 u100 100),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,Z7022,Z2314,Z2314⟩,⟨Z3328,Z7750,Z3328,Z3328⟩⟩,⟨⟨(R Z692 u10 10),(R u81 Z4402 81),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1655 96),(R (R Z6053 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2647,(R Z7313 u82 82),Z2647,Z2647⟩,Z3528⟩,⟨⟨Z1035,(R u81 Z4622 81),Z1035,Z1035⟩,⟨Z1962,Z6574,Z1962,Z1962⟩,⟨Z2882,Z7455,Z2882,Z2882⟩,Z3719⟩⟩,⟨⟨⟨Z289,(R (R u81 Z4010 81) u100 100),Z289,Z289⟩,⟨Z1396,(R Z5014 u100 100),Z1396,Z1396⟩,⟨Z2189,Z6869,Z2189,Z2189⟩,⟨Z3180,(R (R Z7647 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R Z535 u9 9),(R u81 Z4234 81),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1559 96),Z5398,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),(R Z7089 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3393,Z7784,Z3393,Z3393⟩⟩,⟨⟨Z748,(R u81 Z4462 81),Z748,Z748⟩,⟨(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),(R (R Z6302 u21 21) u85 85),(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114)⟩,⟨Z2744,(R (R Z7338 u21 21) u85 85),Z2744,Z2744⟩,Z3594⟩,⟨⟨(R Z1145 u85 85),(R u81 Z4666 81),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z2004 101),(R Z6737 u89 89),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2988,(R (R (R Z7507 u21 21) u82 82) u85 85),Z2988,Z2988⟩,Z3771⟩⟩,⟨⟨⟨(R Z322 u3 3),(R u81 Z4074 81),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1432 32),Z5080,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2225,(R Z6932 u82 82),Z2225,Z2225⟩,⟨Z3222,(R (R Z7673 u21 21) u85 85),Z3222,Z3222⟩⟩,⟨⟨(R u74 Z593 74),(R u81 Z4282 81),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1600 96),Z5743,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R (R Z7113 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3445⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R u81 Z4522 81),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1825,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1825,Z1825⟩,⟨Z2795,Z7364,Z2795,Z2795⟩,Z3644⟩,⟨⟨(R u32 Z1206 32),(R u81 Z4722 81),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2041 48),(R (R Z6781 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3035,(R Z7553 u82 82),Z3035,Z3035⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨Z1255,Z4785,Z1255,Z1255⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6814 u83 83),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3099,(R Z7588 u83 83),Z3099,Z3099⟩⟩,⟨⟨Z383,(R u81 Z4146 81),Z383,Z383⟩,⟨Z1489,Z5181,Z1489,Z1489⟩,⟨(R u48 Z2261 48),(R (R Z6979 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7716 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z644 u9 9),(R u81 Z4358 81),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1643 96),Z5958,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),Z7163,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3498⟩,⟨⟨Z995,(R (R u81 Z4582 81) u100 100),Z995,Z995⟩,⟨(R Z1946 u37 37),(R (R Z6484 u21 21) u85 85),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2861,(R (R Z7430 u21 21) u85 85),Z2861,Z2861⟩,Z3697⟩⟩,⟨⟨⟨Z247,(R u81 Z3923 81),Z247,Z247⟩,⟨Z1363,Z4929,Z1363,Z1363⟩,⟨Z2168,(R Z6833 u89 89),Z2168,Z2168⟩,⟨(R Z3131 u57 57),(R Z7632 u83 83),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u74 Z504 74),(R u81 Z4202 81),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1531 32),Z5286,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2327,Z7029,Z2327,Z2327⟩,⟨Z3339,Z7755,Z3339,Z3339⟩⟩,⟨⟨(R Z697 u10 10),(R u81 Z4418 81),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6122 u21 21) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7320 u21 21) u83 83) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3553⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4635,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1969,Z6646,Z1969,Z1969⟩,⟨Z2891,Z7480,Z2891,Z2891⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u81 Z4026 81),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5029,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2205,Z6873,Z2205,Z2205⟩,⟨Z3189,(R (R Z7651 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z545,Z4243,Z545,Z545⟩,⟨Z1572,Z5413,Z1572,Z1572⟩,⟨(R u48 Z2361 48),(R (R (R Z7095 u21 21) u83 83) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3399,Z7819,Z3399,Z3399⟩⟩,⟨⟨Z764,(R u81 Z4478 81),Z764,Z764⟩,⟨(R Z1787 u3 3),(R (R (R Z6353 u21 21) u82 82) u85 85),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2754,(R (R Z7342 u21 21) u85 85),Z2754,Z2754⟩,Z3615⟩,⟨⟨Z1155,(R u81 Z4678 81),Z1155,Z1155⟩,⟨Z2010,Z6746,Z2010,Z2010⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R (R Z7511 u21 21) u82 82) u85 85),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3799⟩⟩,⟨⟨⟨Z335,(R u81 Z4090 81),Z335,Z335⟩,⟨(R u96 Z1446 96),Z5091,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2235,Z6942,Z2235,Z2235⟩,⟨Z3235,(R (R Z7677 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z601,(R u81 Z4298 81),Z601,Z601⟩,⟨(R u96 Z1604 96),(R Z5764 u100 100),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3452⟩,⟨⟨Z894,(R u81 Z4538 81),Z894,Z894⟩,⟨Z1834,(R (R Z6454 u21 21) u85 85),Z1834,Z1834⟩,⟨Z2802,Z7386,Z2802,Z2802⟩,Z3651⟩,⟨⟨(R u32 Z1215 32),Z4736,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),(R (R Z6793 u82 82) u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨Z161,Z3877,Z161,Z161⟩,⟨Z1307,Z4797,Z1307,Z1307⟩,⟨Z2136,(R (R Z6819 u21 21) u85 85),Z2136,Z2136⟩,⟨Z3105,(R Z7595 u83 83),Z3105,Z3105⟩⟩,⟨⟨Z391,(R u81 Z4162 81),Z391,Z391⟩,⟨(R (R Z1513 u85 85) u89 89),Z5208,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R Z6990 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3319,(R Z7732 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z660,(R u81 Z4374 81),Z660,Z660⟩,⟨(R u96 Z1647 96),(R (R Z5981 u21 21) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2481 112),(R Z7294 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3505⟩,⟨⟨Z999,(R u81 Z4594 81),Z999,Z999⟩,⟨(R u101 Z1953 101),(R (R Z6489 u21 21) u85 85),(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨Z2866,(R Z7435 u89 89),Z2866,Z2866⟩,Z3704⟩⟩,⟨⟨⟨Z262,(R u81 Z3978 81),Z262,Z262⟩,⟨Z1372,Z4944,Z1372,Z1372⟩,⟨(R u74 Z2172 74),Z6842,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3147,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3147,Z3147⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R u81 Z4214 81) u100 100),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1535 32),(R Z5374 u100 100),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u101 Z2338 101),(R Z7055 u83 83),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3357,Z7763,Z3357,Z3357⟩⟩,⟨⟨(R u74 Z714 74),(R (R u81 Z4430 81) u100 100),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1725,Z6134,Z1725,Z1725⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R Z7326 u83 83),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,Z3560⟩,⟨⟨Z1112,(R u81 Z4646 81),Z1112,Z1112⟩,⟨Z1995,(R (R Z6719 u21 21) u85 85),Z1995,Z1995⟩,⟨Z2959,(R (R Z7492 u82 82) u83 83),Z2959,Z2959⟩,Z3760⟩⟩,⟨⟨⟨Z302,(R u81 Z4042 81),Z302,Z302⟩,⟨(R u32 Z1418 32),Z5040,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2211,(R (R Z6889 u21 21) u85 85),Z2211,Z2211⟩,⟨Z3201,(R (R Z7656 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4251,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1576 32),Z5525,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),(R Z7101 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3428,Z7838,Z3428,Z3428⟩⟩,⟨⟨(R Z773 u111 111),(R u81 Z4494 81),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),(R Z6377 u82 82),(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,⟨Z2780,(R Z7347 u89 89),Z2780,Z2780⟩,Z3619⟩,⟨⟨Z1184,(R u81 Z4694 81),Z1184,Z1184⟩,⟨(R u101 Z2019 101),(R Z6768 u89 89),(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z3006,(R (R Z7521 u82 82) u89 89),Z3006,Z3006⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R u81 Z4106 81),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),(R Z5150 u100 100),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2240 u111 111),(R Z6957 u82 82),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3252,(R (R Z7683 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z616,(R u81 Z4314 81),Z616,Z616⟩,⟨(R u96 Z1608 96),(R Z5775 u100 100),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),Z7130,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3458⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R u81 Z4550 81),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u101 Z1899 101),(R (R Z6465 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2812 u51 51),(R (R (R Z7399 u21 21) u82 82) u85 85),(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3660⟩,⟨⟨(R u32 Z1221 32),Z4744,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),(R Z6797 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3075,(R (R (R Z7572 u21 21) u83 83) u85 85),Z3075,Z3075⟩,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3862,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1238 96),(R Z4758 u100 100),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,(R (R (R Z6806 u21 21) u83 83) u85 85),Z2083,Z2083⟩,⟨Z3082,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3082,Z3082⟩⟩,⟨⟨Z374,Z4119,Z374,Z374⟩,⟨Z1472,Z5160,Z1472,Z1472⟩,⟨(R u48 Z2248 48),(R Z6969 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3262 u111 111),(R Z7691 u89 89),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z632,(R Z4331 u100 100),Z632,Z632⟩,⟨(R u32 Z1633 32),Z5833,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2456 48),Z7139,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3465⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z4563 u100 100),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R Z6473 u21 21) u85 85),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7421 u83 83),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3679⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3882,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R Z1330 u10 10),(R Z4862 u100 100),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2158 u10 10),(R (R Z6825 u21 21) u85 85),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3120,(R Z7616 u83 83),Z3120,Z3120⟩⟩,⟨⟨Z401,(R u81 Z4178 81),Z401,Z401⟩,⟨(R (R Z1518 u85 85) u89 89),Z5241,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2301,Z7000,Z2301,Z2301⟩,⟨Z3325,Z7738,Z3325,Z3325⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R u81 Z4390 81),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1652 96),Z6023,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2628,(R (R (R Z7308 u21 21) u82 82) u85 85),Z2628,Z2628⟩,Z3514⟩,⟨⟨Z1014,(R u81 Z4614 81),Z1014,Z1014⟩,⟨(R u101 Z1958 101),Z6533,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z2873,Z7449,Z2873,Z2873⟩,Z3715⟩⟩,⟨⟨⟨Z269,(R u81 Z3998 81),Z269,Z269⟩,⟨Z1378,Z4985,Z1378,Z1378⟩,⟨(R u74 Z2181 74),Z6863,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3158,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z531,(R u81 Z4226 81),Z531,Z531⟩,⟨(R u96 Z1556 96),Z5385,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,(R (R Z7070 u21 21) u85 85),Z2348,Z2348⟩,⟨Z3384,Z7780,Z3384,Z3384⟩⟩,⟨⟨Z737,(R u81 Z4450 81),Z737,Z737⟩,⟨(R (R (R Z1759 u97 97) u100 100) u114 114),(R (R Z6247 u21 21) u85 85),(R (R (R Z1759 u97 97) u100 100) u114 114),(R (R (R Z1759 u97 97) u100 100) u114 114)⟩,⟨Z2734,(R (R Z7334 u21 21) u85 85),Z2734,Z2734⟩,Z3589⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4659,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z2001 u37 37),(R Z6734 u82 82),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7503 u21 21) u82 82) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3765⟩⟩,⟨⟨⟨Z315,(R u81 Z4062 81),Z315,Z315⟩,⟨(R u32 Z1426 32),Z5059,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2219,(R (R Z6920 u21 21) u85 85),Z2219,Z2219⟩,⟨Z3208,(R (R Z7669 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨(R Z588 u10 10),(R u81 Z4270 81),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1581 32),Z5583,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3436⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4511,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1820,(R Z6425 u83 83),Z1820,Z1820⟩,⟨(R (R Z2785 u114 114) u117 117),Z7356,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3639⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R u81 Z4710 81),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2035 48),Z6774,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7546 u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1245 96),(R Z4774 u100 100),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6811 u83 83),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3092,(R (R Z7584 u83 83) u89 89),Z3092,Z3092⟩⟩,⟨⟨Z379,(R u81 Z4134 81),Z379,Z379⟩,⟨Z1485,Z5174,Z1485,Z1485⟩,⟨(R u48 Z2255 48),(R (R Z6976 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7699 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z639 u9 9),(R u81 Z4346 81),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1639 32),Z5858,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2462 48),Z7158,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3493⟩,⟨⟨Z991,(R Z4575 u100 100),Z991,Z991⟩,⟨Z1942,(R (R Z6480 u21 21) u85 85),Z1942,Z1942⟩,⟨Z2840,(R (R Z7427 u21 21) u85 85),Z2840,Z2840⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4914,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2165,(R Z6829 u89 89),Z2165,Z2165⟩,⟨(R Z3127 u57 57),(R Z7621 u83 83),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u74 Z497 74),(R u81 Z4190 81),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1522 32),(R Z5270 u100 100),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2318,Z7025,Z2318,Z2318⟩,⟨Z3333,Z7752,Z3333,Z3333⟩⟩,⟨⟨(R Z693 u10 10),(R u81 Z4406 81),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1656 96),(R (R Z6054 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2648,(R Z7314 u82 82),Z2648,Z2648⟩,Z3531⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R u81 Z4626 81),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1966,Z6585,Z1966,Z1966⟩,⟨Z2885,Z7459,Z2885,Z2885⟩,Z3721⟩⟩,⟨⟨⟨Z293,(R u81 Z4014 81),Z293,Z293⟩,⟨Z1405,(R Z5015 u100 100),Z1405,Z1405⟩,⟨Z2200,Z6870,Z2200,Z2200⟩,⟨Z3181,(R (R Z7648 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R u81 Z4238 81),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),Z5401,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),(R Z7091 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,Z7785,Z3394,Z3394⟩⟩,⟨⟨Z749,(R u81 Z4466 81),Z749,Z749⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z6303 u21 21) u85 85),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2748,(R (R Z7339 u21 21) u85 85),Z2748,Z2748⟩,Z3595⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R u81 Z4670 81),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z2006 101),Z6739,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2991,(R (R (R Z7508 u21 21) u82 82) u85 85),Z2991,Z2991⟩,Z3773⟩⟩,⟨⟨⟨(R Z325 u3 3),(R u81 Z4078 81),(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u96 Z1440 96),Z5081,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2229,(R (R Z6934 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3223,(R (R Z7674 u21 21) u85 85),Z3223,Z3223⟩⟩,⟨⟨(R u74 Z594 74),(R u81 Z4286 81),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1601 96),(R Z5757 u100 100),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R (R Z7114 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3446⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R u81 Z4526 81),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1826,(R (R (R Z6451 u21 21) u85 85) u89 89),Z1826,Z1826⟩,⟨Z2796,Z7367,Z2796,Z2796⟩,Z3645⟩,⟨⟨(R u32 Z1209 32),(R u81 Z4726 81),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),Z6784,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3044,(R Z7555 u82 82),Z3044,Z3044⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨Z158,Z3874,Z158,Z158⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z4789 u100 100),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6815 u83 83),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3101,(R Z7590 u83 83),Z3101,Z3101⟩⟩,⟨⟨Z385,(R (R u81 Z4150 81) u100 100),Z385,Z385⟩,⟨(R Z1490 u21 21),Z5188,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2269 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7718 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z647,(R u81 Z4362 81),Z647,Z647⟩,⟨(R u96 Z1644 96),(R Z5973 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),Z7167,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3500⟩,⟨⟨Z996,(R (R u81 Z4586 81) u100 100),Z996,Z996⟩,⟨(R Z1948 u37 37),(R (R Z6485 u21 21) u85 85),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2862,(R (R Z7431 u21 21) u85 85),Z2862,Z2862⟩,Z3699⟩⟩,⟨⟨⟨Z249,(R u81 Z3931 81),Z249,Z249⟩,⟨Z1368,Z4931,Z1368,Z1368⟩,⟨(R u74 Z2169 74),(R Z6835 u89 89),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3134,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3134,Z3134⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u81 Z4206 81),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1532 32),(R Z5330 u100 100),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2328,Z7032,Z2328,Z2328⟩,⟨Z3351,Z7757,Z3351,Z3351⟩⟩,⟨⟨(R u74 Z702 74),Z4419,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6123 u21 21) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2672,(R Z7322 u83 83),Z2672,Z2672⟩,Z3555⟩,⟨⟨Z1095,(R u81 Z4638 81),Z1095,Z1095⟩,⟨Z1970,Z6665,Z1970,Z1970⟩,⟨Z2892,(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),Z2892,Z2892⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u81 Z4030 81),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5032,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2206,Z6876,Z2206,Z2206⟩,⟨Z3190,(R (R Z7653 u21 21) u85 85),Z3190,Z3190⟩⟩,⟨⟨Z548,(R u81 Z4246 81),Z548,Z548⟩,⟨(R u32 Z1573 32),Z5416,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),(R Z7097 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3424,Z7832,Z3424,Z3424⟩⟩,⟨⟨Z767,(R u81 Z4482 81),Z767,Z767⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R (R Z6354 u21 21) u82 82) u85 85),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2774,(R Z7343 u89 89),Z2774,Z2774⟩,Z3616⟩,⟨⟨Z1167,(R u81 Z4682 81),Z1167,Z1167⟩,⟨Z2013,(R Z6765 u82 82),Z2013,Z2013⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7513 u82 82) u89 89),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z3800⟩⟩,⟨⟨⟨Z336,(R u81 Z4094 81),Z336,Z336⟩,⟨(R u96 Z1450 96),Z5100,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2236 u111 111),(R (R (R Z6947 u21 21) u82 82) u85 85),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3236,(R (R Z7678 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R u74 Z605 74),(R u81 Z4302 81),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1605 96),(R Z5768 u100 100),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),(R Z7122 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3454⟩,⟨⟨Z895,(R u81 Z4542 81),Z895,Z895⟩,⟨Z1840,(R (R Z6457 u21 21) u85 85),Z1840,Z1840⟩,⟨Z2803,Z7393,Z2803,Z2803⟩,Z3654⟩,⟨⟨(R u32 Z1216 32),Z4738,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R (R Z7568 u21 21) u83 83) u85 85),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z3853⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z3878,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1309,(R Z4816 u100 100),Z1309,Z1309⟩,⟨Z2138,(R (R Z6820 u21 21) u85 85),Z2138,Z2138⟩,⟨Z3108,(R Z7598 u83 83),Z3108,Z3108⟩⟩,⟨⟨Z392,(R u81 Z4166 81),Z392,Z392⟩,⟨(R (R Z1514 u85 85) u89 89),Z5213,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),Z6992,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3320,Z7734,Z3320,Z3320⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u81 Z4378 81),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),(R (R Z5982 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2483 112),(R (R Z7295 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3506⟩,⟨⟨Z1002,(R u81 Z4598 81),Z1002,Z1002⟩,⟨(R u101 Z1954 101),(R (R Z6490 u21 21) u85 85),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2867,(R Z7441 u89 89),Z2867,Z2867⟩,Z3706⟩⟩,⟨⟨⟨Z263,(R u81 Z3982 81),Z263,Z263⟩,⟨Z1373,Z4945,Z1373,Z1373⟩,⟨Z2176,Z6844,Z2176,Z2176⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R (R Z7638 u21 21) u85 85) u89 89),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z512,(R Z4215 u100 100),Z512,Z512⟩,⟨(R u96 Z1546 96),(R Z5376 u100 100),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u101 Z2339 101),(R (R Z7056 u21 21) u85 85),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3359,Z7767,Z3359,Z3359⟩⟩,⟨⟨(R u74 Z715 74),(R u81 Z4434 81),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1727,Z6142,Z1727,Z1727⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R Z7328 u83 83),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,Z3561⟩,⟨⟨Z1114,Z4647,Z1114,Z1114⟩,⟨Z1996,(R Z6720 u89 89),Z1996,Z1996⟩,⟨Z2962,(R (R Z7496 u82 82) u83 83),Z2962,Z2962⟩,Z3761⟩⟩,⟨⟨⟨Z308,(R u81 Z4046 81),Z308,Z308⟩,⟨(R u32 Z1419 32),Z5043,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2212,(R Z6890 u89 89),Z2212,Z2212⟩,⟨Z3202,(R (R Z7657 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u81 Z4254 81),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1577 32),(R Z5543 u100 100),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),(R Z7103 u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3430,Z7847,Z3430,Z3430⟩⟩,⟨⟨(R Z774 u111 111),(R u81 Z4498 81),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R Z6401 u21 21) u83 83) u85 85),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7350 u89 89),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3620⟩,⟨⟨Z1194,(R u81 Z4698 81),Z1194,Z1194⟩,⟨Z2022,Z6769,Z2022,Z2022⟩,⟨Z3009,(R Z7525 u82 82),Z3009,Z3009⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R u81 Z4110 81),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),(R Z5151 u100 100),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2241 u111 111),(R (R (R Z6959 u21 21) u83 83) u85 85),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3255,(R (R Z7684 u21 21) u85 85),Z3255,Z3255⟩⟩,⟨⟨Z618,(R u81 Z4318 81),Z618,Z618⟩,⟨Z1624,(R Z5784 u100 100),Z1624,Z1624⟩,⟨(R u48 Z2408 48),Z7131,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3460⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R u81 Z4554 81) u100 100),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R Z6466 u21 21) u85 85),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2821,(R Z7406 u82 82),Z2821,Z2821⟩,Z3672⟩,⟨⟨(R u96 Z1229 96),Z4745,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R Z6800 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3077,(R (R (R Z7573 u21 21) u83 83) u85 85),Z3077,Z3077⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40935 ok40935)
