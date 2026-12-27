import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s22388 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 1080980469741125716) (lf 1204363) (lf 1204363)) (node (lf 65424633258007) (lf 129749620129812) (lf 65424633258007) (lf 65424633258007)) (node (lf 2089179) (lf 1099008059235991602) (lf 2089179) (lf 2089179)) (lf 3490121)) (node (node (lf 9731956877) (lf 8043537107742221467678) (lf 9731956877) (lf 9731956877)) (node (lf 12684992669) (lf 7748326147769501958166) (lf 12684992669) (lf 12684992669)) (lf 1135039063399415980) (lf 3441021)) (node (node (lf 8043618172539877081226) (lf 78074720927756) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12101532535098593321028) (lf 882790193923768346) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 136905708339384) (lf 918823944650850332)) (node (node (lf 130304812884109) (lf 9224047654872394416142) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762089264516544363790356) (lf 1062964968028782628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3277079) (lf 927837191689322542))) (node (node (node (lf 13423018128) (lf 1144052854756982908) (lf 13423018128) (lf 13423018128)) (node (lf 8120639543) (lf 108856349179924) (lf 8120639543) (lf 8120639543)) (node (lf 1990887) (lf 127556503011396) (lf 1990887) (lf 1990887)) (lf 3293523)) (node (node (lf 1237015) (lf 6862999537914772619308) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 945838390623125526) (lf 17114325179) (lf 17114325179)) (lf 16846348531) (lf 756694357259911184)) (node (node (lf 10551816850933027127318) (lf 84671790792716) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8634058124478159274122) (lf 9076689881661633511450) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 9372081034555501002938) (lf 837759151492251678)) (node (node (lf 1450033) (lf 1098956382188912654) (lf 1450033) (lf 1450033)) (node (lf 14430134471) (lf 409638) (lf 14430134471) (lf 14430134471)) (lf 3408159) (lf 1080962877555081268))) (node (node (node (lf 42334217805837) (lf 7526974227183351070744) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622809) (lf 909835981346619412) (lf 16711622809) (lf 16711622809)) (node (lf 1621357445551554600) (lf 134153975529546) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3514795)) (node (node (lf 963870386419851410) (lf 8657354772) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548473) (lf 9076689879462610255894) (lf 1548473) (lf 1548473)) (lf 1135043461982863540) (lf 878288798956634136)) (node (node (lf 3557105701) (lf 1062926485121548300) (lf 3557105701) (lf 3557105701)) (node (lf 43435743043599) (lf 115454224154660) (lf 43435743043599) (lf 43435743043599)) (lf 139105000128748) (lf 810740302842593320)) (node (node (lf 11879686289) (lf 127552879132686) (lf 11879686289) (lf 11879686289)) (node (lf 5973385241) (lf 14093533222) (lf 5973385241) (lf 5973385241)) (lf 3260715) (lf 954865386523361338))) (node (node (node (lf 43433863667727) (lf 7379409283991684235292) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124077) (lf 1098993765584617492) (lf 4094124077) (lf 4094124077)) (lf 16846266603) (lf 3482023)) (node (node (lf 87421711769747) (lf 134148203511841) (lf 87421711769747) (lf 87421711769747)) (node (lf 1630279) (lf 9076897045045469675542) (lf 1630279) (lf 1630279)) (lf 140204310192311) (lf 963859940656201752)) (node (node (lf 127555698294953) (lf 78068681179150) (lf 127555698294953) (lf 127555698294953)) (node (lf 50033618231379) (lf 945863679390810148) (lf 50033618231379) (lf 50033618231379)) (lf 1056893) (lf 837764099630121004)) (node (node (lf 29140480991253) (lf 1125982378402168852) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698504347) (lf 1126007667169984562) (lf 14698504347) (lf 14698504347)) (lf 3391803) (lf 927853684363739212)))) (node (node (node (node (lf 106663500726410) (lf 981902377450422358) (lf 106663500726410) (lf 106663500726410)) (node (lf 93696104730989123407757334) (lf 137447141048340) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761439) (lf 16778215474) (lf 1761439) (lf 1761439)) (lf 3260747)) (node (node (lf 10403111059) (lf 7379481342685233922078) (lf 10403111059) (lf 10403111059)) (node (lf 4228341815) (lf 82465922514966) (lf 4228341815) (lf 4228341815)) (lf 13577380161132188991536) (lf 3359103)) (node (node (lf 85837127663781805736280084) (lf 76968364245004) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15638012101) (lf 1062934181702942746) (lf 15638012101) (lf 15638012101)) (lf 69827377979451) (lf 981874339434151964)) (node (node (lf 129754989961356) (lf 9076491716680959082510) (lf 129754989961356) (lf 129754989961356)) (node (lf 134154714497220) (lf 1126015363751493668) (lf 134154714497220) (lf 134154714497220)) (lf 3424537) (lf 1080959579020197934))) (node (node (node (lf 9597722763) (lf 6420151563962208682000) (lf 9597722763) (lf 9597722763)) (node (lf 3825541145) (lf 129749620244500) (lf 3825541145) (lf 3825541145)) (node (lf 1925283) (lf 7748542346939895201862) (lf 1925283) (lf 1925283)) (lf 3539285)) (node (node (lf 47832447049751) (lf 9150422830154240180278) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 891795194289471510) (lf 12819226783) (lf 12819226783)) (lf 68727597867093) (lf 819744752043212816)) (node (node (lf 10671579287) (lf 76969169682444) (lf 10671579287) (lf 10671579287)) (node (lf 59928551710733) (lf 9224281848650087874586) (lf 59928551710733) (lf 59928551710733)) (lf 2072701) (lf 927831144039825438)) (node (node (lf 7583703087) (lf 9529868302) (lf 7583703087) (lf 7583703087)) (node (lf 118211661586583) (lf 909834881834975270) (lf 118211661586583) (lf 118211661586583)) (lf 3522847) (lf 837769597188259894))) (node (node (node (lf 95118293082253) (lf 6198817661073102192664) (lf 95118293082253) (lf 95118293082253)) (node (lf 8254873651) (lf 1098987168514752532) (lf 8254873651) (lf 8254873651)) (node (lf 136904835670185) (lf 9224480033421971603530) (lf 136904835670185) (lf 136904835670185)) (lf 3228003)) (node (node (lf 10330573028833030774804) (lf 1107967979624341526) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1614019) (lf 9076707893861119770646) (lf 1614019) (lf 1614019)) (lf 69827109511255) (lf 783715955561054232)) (node (node (lf 161631296618535) (lf 8707745985290935238668) (lf 161631296618535) (lf 161631296618535)) (node (lf 13893197967) (lf 137447141064740) (lf 13893197967) (lf 13893197967)) (lf 2089087) (lf 918826693899681832)) (node (node (lf 16174686353) (lf 137448483930126) (lf 16174686353) (lf 16174686353)) (node (lf 51133398278219) (lf 15570108454) (lf 51133398278219) (lf 51133398278219)) (lf 3162419) (lf 1116994973108994106))) (node (node (node (lf 113809185431691) (lf 9150296715071022415900) (lf 113809185431691) (lf 113809185431691)) (node (lf 4094074909) (lf 15570108436) (lf 4094074909) (lf 4094074909)) (lf 68727060930637) (lf 3211639)) (node (node (lf 120407060603027) (lf 311329) (lf 120407060603027) (lf 120407060603027)) (node (lf 179226167328839) (lf 909811792090529818) (lf 179226167328839) (lf 179226167328839)) (lf 9372058511608756486326) (lf 1134996726496591896)) (node (node (lf 163834346553388) (lf 945833992576466958) (lf 163834346553388) (lf 163834346553388)) (node (lf 185823505596499) (lf 1107993268392067108) (lf 185823505596499) (lf 185823505596499)) (lf 3252619) (lf 954857689941966892)) (node (node (lf 93089501971846011145191444) (lf 891797393312530452) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 138003407790235) (lf 1126008766681628722) (lf 138003407790235) (lf 138003407790235)) (lf 3375425) (lf 1080976071694614604)))) (node (node (node (node (lf 303125) (lf 1144031964036055126) (lf 303125) (lf 303125)) (node (lf 1107989974287310998) (lf 111055640772628) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1144034166482518174) (lf 8707755023276515573828) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3457357)) (node (node (lf 29139004497941) (lf 6862999530218191224862) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309023) (lf 909809593067274262) (lf 4228309023) (lf 4228309023)) (lf 132507057856689) (lf 3473791)) (node (node (lf 10537353356) (lf 945832893064839180) (lf 10537353356) (lf 10537353356)) (node (lf 1486246156383649867) (lf 7453367395972985421850) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 13946297033705294348346) (lf 756694358199435294)) (node (node (lf 4228243495) (lf 882783596853886990) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 16375513124) (lf 1761367) (lf 1761367)) (lf 3277083) (lf 819754099167117364))) (node (node (node (lf 13624270987) (lf 6346391609265000529936) (lf 13624270987) (lf 13624270987)) (node (lf 12416639145) (lf 137447141163028) (lf 12416639145) (lf 12416639145)) (node (lf 15638257863) (lf 9224317901636362715206) (lf 15638257863) (lf 15638257863)) (lf 3359067)) (node (node (lf 100615582834835) (lf 891789696731193356) (lf 100615582834835) (lf 100615582834835)) (node (lf 499769) (lf 10066739222) (lf 499769) (lf 499769)) (lf 1675405039931916340) (lf 927831143100301328)) (node (node (lf 10671546511) (lf 1062926485121433612) (lf 10671546511) (lf 10671546511)) (node (lf 112713566560397) (lf 9224434971037418749978) (lf 112713566560397) (lf 112713566560397)) (lf 114852675792889672658419772) (lf 981874339568369694)) (node (node (lf 3288670225) (lf 7748524301755060109326) (lf 3288670225) (lf 3288670225)) (node (lf 135804116066455) (lf 1107993268392067110) (lf 135804116066455) (lf 135804116066455)) (lf 3309863) (lf 963870386754863158))) (node (node (node (lf 774704907479523466) (lf 6862900447727854010392) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 138001394393243) (lf 1062960569982205972) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117020816129196200) (lf 135255500439656) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3178857)) (node (node (lf 32437673631771) (lf 10335035418) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 9002956946363166375958) (lf 1613893) (lf 1613893)) (lf 1684415537923154006) (lf 837759151089598488)) (node (node (lf 26940786663461) (lf 111060070252556) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465225) (lf 115454224252964) (lf 5436465225) (lf 5436465225)) (lf 1720445434923532350) (lf 981877088682983464)) (node (node (lf 168228903354419) (lf 882787994900283412) (lf 168228903354419) (lf 168228903354419)) (node (lf 67626072694811) (lf 16509747238) (lf 67626072694811) (lf 67626072694811)) (lf 3309875) (lf 918844288233209928))) (node (node (node (lf 783713206245908618) (lf 7822338307344378200092) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107741) (lf 16509747220) (lf 8389107741) (lf 8389107741)) (lf 13429788193594314407980) (lf 3449251)) (node (node (lf 102815008776339) (lf 1062957271447273505) (lf 102815008776339) (lf 102815008776339)) (node (lf 1035941177416278210) (lf 1107970178647621658) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 113643749955258445145505848) (lf 878288799225069596)) (node (node (lf 7315267629) (lf 1098956382188765198) (lf 7315267629) (lf 7315267629)) (node (lf 8929206032956583854226) (lf 13288128548) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3482023) (lf 1116987276527599660)) (node (node (lf 134153036562613) (lf 10334978068) (lf 134153036562613) (lf 134153036562613)) (node (lf 6241820749) (lf 1126010965704917042) (lf 6241820749) (lf 6241820749)) (lf 3506497) (lf 963883580894396494)))) (node (node (node (node (lf 13490135185) (lf 1135039058432458864) (lf 13490135185) (lf 13490135185)) (node (lf 1515577) (lf 134148203528212) (lf 1515577) (lf 1515577)) (node (lf 663585) (lf 9224281871739832057924) (lf 663585) (lf 663585)) (lf 3457359)) (node (node (lf 46732801155093) (lf 8043591150937750011934) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341855) (lf 1125982378402283542) (lf 8523341855) (lf 8523341855)) (lf 132506990739632) (lf 878285499884830736)) (node (node (lf 1302559) (lf 1107962482066096140) (lf 1302559) (lf 1302559)) (node (lf 8634058124478226456770) (lf 9224254827052323602458) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 139105067032763) (lf 783715955963707422)) (node (node (lf 11812593806) (lf 1107963581577854990) (lf 11812593806) (lf 11812593806)) (node (lf 65426781003799) (lf 107756703334438) (lf 65426781003799) (lf 65426781003799)) (lf 3440925) (lf 927840490224205876))) (node (node (node (lf 24740957921293) (lf 5829873772398985314328) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622745) (lf 1044942872669356052) (lf 12416622745) (lf 12416622745)) (node (lf 66528037642281) (lf 127556905664586) (lf 66528037642281) (lf 66528037642281)) (lf 3375457)) (node (node (lf 100615985488019) (lf 891790796242821134) (lf 100615985488019) (lf 100615985488019)) (node (lf 96718788214909369626001440) (lf 7748515298953851863062) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 139104933028021) (lf 1144003925214478352)) (node (node (lf 270361) (lf 1062926485121449996) (lf 270361) (lf 270361)) (node (lf 112713499443340) (lf 9224480007033692536858) (lf 112713499443340) (lf 112713499443340)) (lf 139105067245805) (lf 1135014319085289502)) (node (node (lf 11879702697) (lf 9076707889463073259534) (lf 11879702697) (lf 11879702697)) (node (lf 8120901719) (lf 945866977925742630) (lf 8120901719) (lf 8120901719)) (lf 3522857) (lf 1135007172595253302))) (node (node (node (lf 1171471) (lf 6198817663272125448220) (lf 1171471) (lf 1171471)) (node (lf 137451571470490) (lf 1126010965704917012) (lf 137451571470490) (lf 137451571470490)) (lf 893035) (lf 3285391)) (node (node (lf 1270046982769180699) (lf 108856349065249) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 117111747322053) (lf 9076861016248450646038) (lf 117111747322053) (lf 117111747322053)) (lf 136905775538391) (lf 918841536568459288)) (node (node (lf 10920940896786848227366) (lf 129751768203276) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7583965261) (lf 135247849472036) (lf 7583965261) (lf 7583965261)) (lf 17114816703) (lf 1144006675268616232)) (node (node (lf 31339638579237) (lf 1044917583901540372) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569931) (lf 909834881834975282) (lf 14698569931) (lf 14698569931)) (lf 3424565) (lf 1080973872671359048))) (node (node (node (lf 10035244966473436872716) (lf 6862945487022662680606) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16980091067) (lf 693636808537489430) (lf 16980091067) (lf 16980091067)) (lf 139104396091597) (lf 3277179)) (node (node (lf 8043492070650799079562) (lf 1062960569982205985) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 48933166964805) (lf 945840589646381082) (lf 48933166964805) (lf 48933166964805)) (lf 136905641238713) (lf 810737553593761820)) (node (node (lf 7315365933) (lf 675618012786769934) (lf 7315365933) (lf 7315365933)) (node (lf 64327135158341) (lf 1044946171204288548) (lf 64327135158341) (lf 64327135158341)) (lf 3375377) (lf 819750800632234030)) (node (node (lf 31339772796967) (lf 107756703219732) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241755165) (lf 1108000964973576242) (lf 6241755165) (lf 6241755165)) (lf 3227975) (lf 1135020366734786638))))) (node (node (node (node (node (lf 1335435) (lf 1117009266760155220) (lf 1335435) (lf 1335435)) (node (lf 65425170161703) (lf 294932) (lf 65425170161703) (lf 65425170161703)) (node (lf 1794207) (lf 1126029657402867762) (lf 1794207) (lf 1794207)) (lf 3162443)) (node (node (lf 11879456911) (lf 9297915704756752678942) (lf 11879456911) (lf 11879456911)) (node (lf 16980091053) (lf 84672461881366) (lf 16980091053) (lf 16980091053)) (lf 1080994218401956012) (lf 3473789)) (node (node (lf 1286173) (lf 675616911396077580) (lf 1286173) (lf 1286173)) (node (lf 128106595147973) (lf 891797393312727066) (lf 128106595147973) (lf 128106595147973)) (lf 136905574121656) (lf 927831143905607708)) (node (node (lf 103365905588364) (lf 7453178238191565750286) (lf 103365905588364) (lf 103365905588364)) (node (lf 102762974726248130400632852) (lf 14093533220) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293463) (lf 954858789453594670))) (node (node (node (lf 13423149200) (lf 5756068777307456864272) (lf 13423149200) (lf 13423149200)) (node (lf 3825639465) (lf 111055640870932) (lf 3825639465) (lf 3825639465)) (node (lf 1892515) (lf 9076843027138708570180) (lf 1892515) (lf 1892515)) (lf 3342675)) (node (node (lf 30238650343447) (lf 8855256905078282829868) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292335) (lf 10066640918) (lf 12819292335) (lf 12819292335)) (lf 16577880275) (lf 774708755769425936)) (node (node (lf 10551816850933027127310) (lf 9076491715581447454732) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1679437) (lf 9224263834251578359834) (lf 1679437) (lf 1679437)) (lf 9372081034554964132026) (lf 878304192522305566)) (node (node (lf 3288719405) (lf 1107963581577871374) (lf 3288719405) (lf 3288719405)) (node (lf 16577650899) (lf 134148203626534) (lf 16577650899) (lf 16577650899)) (lf 3440927) (lf 1116991674574110772))) (node (node (node (lf 86321394720907) (lf 7600761203478323494936) (lf 86321394720907) (lf 86321394720907)) (node (lf 1531963) (lf 945864778902454292) (lf 1531963) (lf 1531963)) (node (lf 1621361843598065704) (lf 135253487173706) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3539297)) (node (node (lf 1253401) (lf 135248588226580) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 7748542320551616135190) (lf 1548465) (lf 1548465)) (lf 1117027414004367540) (lf 756694357796782104)) (node (node (lf 3557138469) (lf 1098955282677383180) (lf 3557138469) (lf 3557138469)) (node (lf 1504246261309030414) (lf 311332) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 139105000128700) (lf 819747502097350696)) (node (node (lf 16174686381) (lf 129751902421006) (lf 16174686381) (lf 16174686381)) (node (lf 8120901705) (lf 1098993765584617510) (lf 8120901705) (lf 8120901705)) (lf 3309867) (lf 963872585778118714))) (node (node (node (lf 1215997190170869775) (lf 7600770212876601507868) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 4094124061) (lf 1108000964973576212) (lf 4094124061) (lf 4094124061)) (lf 15906726091) (lf 3506545)) (node (node (lf 87421711769739) (lf 135247849357345) (lf 87421711769739) (lf 87421711769739)) (node (lf 47834058006599) (lf 9224480004834669281302) (lf 47834058006599) (lf 47834058006599)) (lf 9372063017957968363734) (lf 981874339165716504)) (node (node (lf 3959808045) (lf 882783596853755918) (lf 3959808045) (lf 3959808045)) (node (lf 1522266157846528083) (lf 1044942872669356068) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1056889) (lf 900814494413422636)) (node (node (lf 64324987412517) (lf 84664811470868) (lf 64324987412517) (lf 64324987412517)) (node (lf 16846119067) (lf 1044943972181000242) (lf 16846119067) (lf 16846119067)) (lf 3506491) (lf 954875282128011340)))) (node (node (node (node (lf 172045) (lf 1080981569252753494) (lf 172045) (lf 172045)) (node (lf 135802505322647) (lf 3355754516) (lf 135802505322647) (lf 135802505322647)) (node (lf 2089167) (lf 1108019656671526962) (lf 2089167) (lf 2089167)) (lf 3293515)) (node (node (lf 14161207443) (lf 7527055295275178770462) (lf 14161207443) (lf 14161207443)) (node (lf 4228341791) (lf 82466727821334) (lf 4228341791) (lf 4228341791)) (lf 13577380161132188794928) (lf 3383707)) (node (node (lf 85837127663781805736280076) (lf 76969169551372) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127556839325892) (lf 10335174682) (lf 127556839325892) (lf 127556839325892)) (lf 68727731871803) (lf 1080953531236483100)) (node (node (lf 1433647) (lf 9224065669270903930894) (lf 1433647) (lf 1433647)) (node (lf 14295908548) (lf 15570108452) (lf 14295908548) (lf 14295908548)) (lf 3490073) (lf 1116988376039227438))) (node (node (node (lf 10403029131) (lf 6862873421732043227152) (lf 10403029131) (lf 10403029131)) (node (lf 8120639529) (lf 409620) (lf 8120639529) (lf 8120639529)) (node (lf 1990819) (lf 8707773038774536716358) (lf 1990819) (lf 1990819)) (lf 3359063)) (node (node (lf 1252030385236410391) (lf 9298113888429124780108) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 17114325167) (lf 909809593067388950) (lf 17114325167) (lf 17114325167)) (lf 68727597867061) (lf 837759150552727568)) (node (node (lf 105014032031887) (lf 882782497342259212) (lf 105014032031887) (lf 105014032031887)) (node (lf 59929625468997) (lf 115459056353306) (lf 59929625468997) (lf 59929625468997)) (lf 68727732084845) (lf 954852741804097566)) (node (node (lf 3288703017) (lf 1098956382189010958) (lf 3288703017) (lf 3288703017)) (node (lf 16577650887) (lf 945863679390810150) (lf 16577650887) (lf 16577650887)) (lf 3178789) (lf 918834390481076278))) (node (node (node (lf 112710479126669) (lf 6346391613663047041048) (lf 112710479126669) (lf 112710479126669)) (node (lf 67623924949019) (lf 1126008766681628692) (lf 67623924949019) (lf 67623924949019)) (node (lf 1117024664621465800) (lf 135254024044626) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260771)) (node (node (lf 12416393367) (lf 1107967980363235350) (lf 12416393367) (lf 12416393367)) (node (lf 1630403) (lf 9224281846451064619030) (lf 1630403) (lf 1630403)) (lf 69827109511223) (lf 878297595049787416)) (node (node (lf 161631833489447) (lf 107761535320076) (lf 161631833489447) (lf 161631833489447)) (node (lf 13893165199) (lf 107756703334436) (lf 13893165199) (lf 13893165199)) (lf 1720445434923532406) (lf 927833893154439208)) (node (node (lf 8855234388183685070992) (lf 82465788182548) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51133398212635) (lf 15838576678) (lf 51133398212635) (lf 51133398212635)) (lf 3195187) (lf 1135009371618508858))) (node (node (node (lf 96217938927759) (lf 9371657643955939688476) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107765) (lf 1099005860212703252) (lf 8389107765) (lf 8389107765)) (lf 68727060930605) (lf 3252619)) (node (node (lf 102814874558603) (lf 108856349179937) (lf 102814874558603) (lf 102814874558603)) (node (lf 127007486189767) (lf 945840589646364698) (lf 127007486189767) (lf 127007486189767)) (lf 2039929) (lf 1135014318682636312)) (node (node (lf 163834346553390) (lf 1044913185855012878) (lf 163834346553390) (lf 163834346553390)) (node (lf 120410953392339) (lf 1126007667169984548) (lf 120410953392339) (lf 120410953392339)) (lf 3350935) (lf 963864889196724268)) (node (node (lf 93091568025198314593337364) (lf 909811792090447892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1126020317460381850) (lf 945866977925742642) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3408193) (lf 1135019267223158860)))) (node (node (node (node (lf 565269) (lf 1135026963804553306) (lf 565269) (lf 565269)) (node (lf 135252279746710) (lf 115454224154644) (lf 135252279746710) (lf 135252279746710)) (node (lf 1056861) (lf 108864805060676) (lf 1056861) (lf 1056861)) (lf 3490125)) (node (node (lf 46731190542357) (lf 7379508364282998194206) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341879) (lf 945838390623109142) (lf 8523341879) (lf 8523341879)) (lf 16175169768) (lf 3506559)) (node (node (lf 12617752730) (lf 1044912086343385100) (lf 12617752730) (lf 12617752730)) (node (lf 1486246157188956235) (lf 7748515301152875118618) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 13946306040904549089338) (lf 878294296917508126)) (node (node (lf 3154436111) (lf 909805195020763150) (lf 3154436111) (lf 3154436111)) (node (lf 65426915254355) (lf 16509747236) (lf 65426915254355) (lf 65426915254355)) (lf 3293467) (lf 837768497676632116))) (node (node (node (lf 13624369291) (lf 6420178585559972954128) (lf 13624369291) (lf 13624369291)) (node (lf 12416639129) (lf 891820483057057812) (lf 12416639129) (lf 12416639129)) (node (lf 16577781959) (lf 135253218738246) (lf 16577781959) (lf 16577781959)) (lf 3391835)) (node (node (lf 100615985504407) (lf 9395511308) (lf 100615985504407) (lf 100615985504407)) (node (lf 499745) (lf 1098960780235522070) (lf 499745) (lf 499745)) (lf 1675407238955171892) (lf 954852740864573456)) (node (node (lf 855771350710796430) (lf 9395535884) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 130305886871693) (lf 134150754304026) (lf 130305886871693) (lf 130305886871693)) (lf 114852675792889672658288700) (lf 1080953531370700830)) (node (node (lf 7583703081) (lf 108861181181966) (lf 7583703081) (lf 7583703081)) (node (lf 1108003719927611542) (lf 945864778902454310) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326247) (lf 981884785264377910))) (node (node (node (lf 918820095555379338) (lf 9297870665461944008728) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 138001528610971) (lf 13556596756) (lf 138001528610971) (lf 138001528610971)) (node (lf 1925227) (lf 137454792163436) (lf 1925227) (lf 1925227)) (lf 3211625)) (node (node (lf 50029859676187) (lf 8657354788) (lf 50029859676187) (lf 50029859676187)) (node (lf 46734412161093) (lf 9076743922658138800150) (lf 46734412161093) (lf 46734412161093)) (lf 1684415537923153974) (lf 878304192119652376)) (node (node (lf 57727112241189) (lf 9076707888363561631756) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965263) (lf 129749620244516) (lf 7583965263) (lf 7583965263)) (lf 1720445434923499582) (lf 1080956280485314600)) (node (node (lf 168229171789875) (lf 891795194289242132) (lf 168229171789875) (lf 168229171789875)) (node (lf 67626072629275) (lf 16778215462) (lf 67626072629275) (lf 67626072629275)) (lf 3326259) (lf 927851485340483656))) (node (node (node (lf 927828394321764490) (lf 9298077833243826683932) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107381) (lf 1108019656671526932) (lf 12685107381) (lf 12685107381)) (lf 13429734148749316948012) (lf 3187075)) (node (node (lf 102815008776331) (lf 13153894433) (lf 102815008776331) (lf 102815008776331)) (node (lf 1035945575462789314) (lf 1125984577425539098) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 136905775554793) (lf 756694358065217564)) (node (node (lf 4094009381) (lf 1125977980355641358) (lf 4094009381) (lf 4094009381)) (node (lf 8929206034056095482002) (lf 1098987168514752548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3547567) (lf 1135001675037114412)) (node (node (lf 16376070325) (lf 1125984577425457172) (lf 16376070325) (lf 16376070325)) (node (lf 8389369941) (lf 1062964968028782642) (lf 8389369941) (lf 8389369941)) (lf 3522881) (lf 981897979403911246)))) (node (node (node (node (lf 13490266257) (lf 1144046257687216240) (lf 13490266257) (lf 13490266257)) (node (lf 3825655861) (lf 135247849373716) (lf 3825655861) (lf 3825655861)) (node (lf 12987084339227268874272) (lf 115461874925636) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3195219)) (node (node (lf 5704491029) (lf 7379535385880762466334) (lf 5704491029) (lf 5704491029)) (node (lf 12819325111) (lf 82466727837718) (lf 12819325111) (lf 12819325111)) (lf 16577896691) (lf 734172510832263184)) (node (node (lf 17044242358287) (lf 1125976880844013580) (lf 17044242358287) (lf 17044242358287)) (node (lf 8043708269824413548682) (lf 7453376403172240179226) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140204578660539) (lf 878297595452440606)) (node (node (lf 104465417232526) (lf 1125977980355772430) (lf 104465417232526) (lf 104465417232526)) (node (lf 65426780905495) (lf 108856349179942) (lf 65426780905495) (lf 65426780905495)) (lf 3490077) (lf 954862087988478004))) (node (node (node (lf 42333143965709) (lf 6346382606463792283672) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622837) (lf 13153894420) (lf 16711622837) (lf 16711622837)) (node (lf 62129453998121) (lf 129755928952906) (lf 62129453998121) (lf 62129453998121)) (lf 3408225)) (node (node (lf 819742003801809042) (lf 9529729038) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564861) (lf 107762206408726) (lf 1564861) (lf 1564861)) (lf 136905641074869) (lf 734172511369134104)) (node (node (lf 270353) (lf 9395552268) (lf 270353) (lf 270353)) (node (lf 129756131049612) (lf 107756703236132) (lf 129756131049612) (lf 129756131049612)) (lf 139105067245757) (lf 1144003926154002462)) (node (node (lf 11879702673) (lf 9224281842053018107918) (lf 11879702673) (lf 11879702673)) (node (lf 5973401625) (lf 13556596774) (lf 5973401625) (lf 5973401625)) (lf 3162411) (lf 1144014371850010678))) (node (node (node (lf 25840603766799) (lf 6346391615862070296604) (lf 25840603766799) (lf 25840603766799)) (node (lf 137451705688218) (lf 1044950569250865172) (lf 137451705688218) (lf 137451705688218)) (lf 8255266891) (lf 3375473)) (node (node (lf 1270064574955225115) (lf 129749620129825) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 112163609419970) (lf 134150485868566) (lf 112163609419970) (lf 112163609419970)) (lf 140204444672215) (lf 927831143637172248)) (node (node (lf 10920940896786848227364) (lf 675618010907705358) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 7583965257) (lf 137447141163044) (lf 7583965257) (lf 7583965257)) (lf 17114783935) (lf 783720904101576748)) (node (node (lf 64325255864371) (lf 10066509844) (lf 64325255864371) (lf 64325255864371)) (node (lf 16846119123) (lf 945863679390810162) (lf 16846119123) (lf 16846119123)) (lf 3359031) (lf 1117002669690388552))) (node (node (node (lf 82209907429036952849072140) (lf 7379454321087469649950) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058221) (lf 693636809342795798) (lf 12685058221) (lf 12685058221)) (lf 139104396091565) (lf 3375485)) (node (node (lf 8043618172539944263826) (lf 13556596769) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 57730333745223) (lf 10335076378) (lf 57730333745223) (lf 57730333745223)) (lf 136905708437736) (lf 819744752848519196)) (node (node (lf 7315234829) (lf 7748308128972945932302) (lf 7315234829) (lf 7315234829)) (node (lf 46734814781461) (lf 13556596772) (lf 46734814781461) (lf 46734814781461)) (lf 3457297) (lf 837765199141748782)) (node (node (lf 65424767508519) (lf 108856349065236) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369885) (lf 1126015363751493682) (lf 8389369885) (lf 8389369885)) (lf 3293511) (lf 1144027565989544014))))) (node (node (node (node (node (lf 1335443) (lf 1135023665269669972) (lf 1335443) (lf 1335443)) (node (lf 65424633159703) (lf 134148203511828) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761487) (lf 16375513138) (lf 1761487) (lf 1761487)) (lf 3195211)) (node (node (lf 11879456909) (lf 6420241643651337650206) (lf 11879456909) (lf 11879456909)) (node (lf 16980091037) (lf 9076491721079005593622) (lf 16980091037) (lf 16980091037)) (lf 1135037413930401964) (lf 3506557)) (node (node (lf 15944730714125) (lf 693631310173995020) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490512069) (lf 909811792090644506) (lf 13490512069) (lf 13490512069)) (lf 2056315) (lf 954852741669879836)) (node (node (lf 129754989985965) (lf 7748326143371455447054) (lf 129754989985965) (lf 129754989985965)) (node (lf 102762974726248130400518164) (lf 1098993765584617508) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3375385) (lf 963865988708352046))) (node (node (node (lf 13423149208) (lf 5829855753602429288464) (lf 13423149208) (lf 13423149208)) (node (lf 3825639449) (lf 115454224252948) (lf 3825639449) (lf 3825639449)) (node (lf 1990891) (lf 134153572876356) (lf 1990891) (lf 1990891)) (lf 3375445)) (node (node (lf 47830836387863) (lf 8855401020266358947884) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292319) (lf 1107967979624382486) (lf 12819292319) (lf 12819292319)) (lf 16846315731) (lf 783715955024183312)) (node (node (lf 10551816850933027094542) (lf 9224065668171392303116) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 59928820162635) (lf 111061009776666) (lf 59928820162635) (lf 59928820162635)) (lf 9298289549712696230074) (lf 900809546275553310)) (node (node (lf 3288719401) (lf 1125977980355788814) (lf 3288719401) (lf 3288719401)) (node (lf 14430134423) (lf 135247849472038) (lf 14430134423) (lf 14430134423)) (lf 3473695) (lf 1135006073083625524))) (node (node (node (lf 95117487743115) (lf 7895909108658213191704) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228341811) (lf 1044943972181000212) (lf 4228341811) (lf 4228341811)) (node (lf 136905372803273) (lf 137452510462026) (lf 136905372803273) (lf 136905372803273)) (lf 3162467)) (node (node (lf 84628054252200188107210772) (lf 891795194289332246) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1515697) (lf 111060741341206) (lf 1515697) (lf 1515697)) (lf 1135041812513849524) (lf 774708756306296856)) (node (node (lf 1315079681447624741) (lf 1125976880844259340) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13893198023) (lf 134148203528228) (lf 13893198023) (lf 13893198023)) (lf 139105000063164) (lf 837761900606865448)) (node (node (lf 11879653521) (lf 134149948997646) (lf 11879653521) (lf 11879653521)) (node (lf 8120901657) (lf 1108000964973576230) (lf 8120901657) (lf 8120901657)) (lf 3326251) (lf 981886984287633466))) (node (node (node (lf 1216014783430770703) (lf 7895918118056491204636) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8389107771) (lf 1126015363751493652) (lf 8389107771) (lf 8389107771)) (lf 16846250187) (lf 3539313)) (node (node (lf 102815008792731) (lf 137447141048353) (lf 102815008792731) (lf 102815008792731)) (node (lf 179225630408775) (lf 84665751076890) (lf 179225630408775) (lf 179225630408775)) (lf 9372063017957968363702) (lf 981891931351760920)) (node (node (lf 7181033517) (lf 891790796242714638) (lf 7181033517) (lf 7181033517)) (node (lf 185823237144659) (lf 13153894436) (lf 185823237144659) (lf 185823237144659)) (lf 1056881) (lf 918828892922937388)) (node (node (lf 64324987412501) (lf 84664945688596) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 13288128562) (lf 138003407855819) (lf 138003407855819)) (lf 3522875) (lf 963882481382768716)))) (node (node (node (node (lf 303117) (lf 1117010366271782998) (lf 303117) (lf 303117)) (node (lf 104465954168982) (lf 107756703236116) (lf 104465954168982) (lf 104465954168982)) (node (lf 1695903) (lf 1126035154961088562) (lf 1695903) (lf 1695903)) (lf 3342667)) (node (node (lf 14161240211) (lf 9297942726354516951070) (lf 14161240211) (lf 14161240211)) (node (lf 8523341883) (lf 882787994900398102) (lf 8523341883) (lf 8523341883)) (lf 13577380161131920359472) (lf 3408255)) (node (node (lf 85837127663781805736230924) (lf 882782497342128140) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663051) (lf 1107970178647736346) (lf 1663051) (lf 1663051)) (lf 69827243630651) (lf 1134996726765027356)) (node (node (lf 3288719399) (lf 78067876003854) (lf 3288719399) (lf 3288719399)) (node (lf 16376307922) (lf 15838576676) (lf 16376307922) (lf 16376307922)) (lf 3522841) (lf 1135002774548742190))) (node (node (node (lf 13624254603) (lf 5829873768000938803216) (lf 13624254603) (lf 13624254603)) (node (lf 8120639513) (lf 134148203626516) (lf 8120639513) (lf 8120639513)) (node (lf 1089999768120737954) (lf 9224281872839343685702) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3424599)) (node (node (lf 1252047979033067543) (lf 639588115115261964) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 9371806279240076607646) (lf 945838390623223830) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 66528305913909) (lf 900809545336029200)) (node (node (lf 10671579279) (lf 891789696731217932) (lf 10671579279) (lf 10671579279)) (node (lf 100344827939109294114897932) (lf 9076743924857162055706) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727732084797) (lf 954870333990141982)) (node (node (lf 3288702993) (lf 1107963581577969678) (lf 3288702993) (lf 3288702993)) (node (lf 14430036119) (lf 13153894438) (lf 14430036119) (lf 14430036119)) (lf 3211559) (lf 927841589735833654))) (node (node (node (lf 112711552868493) (lf 6420178589958019465240) (lf 112711552868493) (lf 112711552868493)) (node (lf 8254873627) (lf 945866977925742612) (lf 8254873627) (lf 8254873627)) (node (lf 1117024664621465768) (lf 137453047332946) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3309923)) (node (node (lf 12349284502) (lf 84664811528218) (lf 12349284502) (lf 12349284502)) (node (lf 1663171) (lf 8560235088593331830806) (lf 1663171) (lf 1663171)) (lf 66528440148023) (lf 810737553325326360)) (node (node (lf 161631833538599) (lf 7453376395475658784780) (lf 161631833538599) (lf 161631833538599)) (node (lf 113813011087502) (lf 108856349179940) (lf 113813011087502) (lf 113813011087502)) (lf 14093889002893577470014) (lf 954855490918711336)) (node (node (lf 32439284441139) (lf 82465922400276) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626072694859) (lf 1108015258624950310) (lf 67626072694859) (lf 67626072694859)) (lf 3227955) (lf 1144016570873266234))) (node (node (node (lf 113811198713999) (lf 6862999529118679597084) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094009373) (lf 1099008059235991572) (lf 4094009373) (lf 4094009373)) (lf 62129722466349) (lf 3277175)) (node (node (lf 120407060603019) (lf 135247849472033) (lf 120407060603019) (lf 120407060603019)) (node (lf 127008023060679) (lf 10335059994) (lf 127008023060679) (lf 127008023060679)) (lf 66528440393833) (lf 1144003925751349272)) (node (node (lf 1417261) (lf 1062927584632930318) (lf 1417261) (lf 1417261)) (node (lf 8929206034056162730178) (lf 945864778902454308) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3416479) (lf 981879287706239020)) (node (node (lf 93091568025198314593222676) (lf 945840589646282772) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241869909) (lf 13556596786) (lf 6241869909) (lf 6241869909)) (lf 3440961) (lf 1144026466477916236)))) (node (node (node (node (lf 565285) (lf 1144034163059310682) (lf 565285) (lf 565285)) (node (lf 1107989974287310998) (lf 129749620146196) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 761889) (lf 7748542345840383574084) (lf 761889) (lf 761889)) (lf 3359055)) (node (node (lf 3556974613) (lf 7600869293167915466782) (lf 3556974613) (lf 3556974613)) (node (lf 4228243487) (lf 10066624534) (lf 4228243487) (lf 4228243487)) (lf 16175169712) (lf 3539327)) (node (node (lf 103364630364300) (lf 9395404812) (lf 103364630364300) (lf 103364630364300)) (node (lf 1486246157188972619) (lf 107762474844186) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 140204713140443) (lf 774708756708950046)) (node (node (lf 104465417232526) (lf 9529753614) (lf 104465417232526) (lf 104465417232526)) (node (lf 65426781003847) (lf 16778215460) (lf 65426781003847) (lf 65426781003847)) (lf 3375389) (lf 900818892459933748))) (node (node (node (lf 1155085) (lf 6641539514444890226704) (lf 1155085) (lf 1155085)) (node (lf 16711622839) (lf 909834881834975252) (lf 16711622839) (lf 16711622839)) (node (lf 1908841) (lf 115462277578826) (lf 1908841) (lf 1908841)) (lf 3440987)) (node (node (lf 118208171548823) (lf 675618011645919246) (lf 118208171548823) (lf 118208171548823)) (node (lf 466977) (lf 1107967979624480790) (lf 466977) (lf 466977)) (lf 139104933028083) (lf 963859940119330832)) (node (node (lf 270367) (lf 1098955282677268492) (lf 270367) (lf 270367)) (node (lf 130305886822541) (lf 135250265948186) (lf 130305886822541) (lf 130305886822541)) (lf 114852675792889672121417788) (lf 1116982328389730334)) (node (node (lf 7583703057) (lf 7748542316153569624078) (lf 7583703057) (lf 7583703057)) (node (lf 5973401685) (lf 13288128550) (lf 5973401685) (lf 5973401685)) (lf 3424553) (lf 1080963977066709046))) (node (node (node (lf 918828891648401546) (lf 8855211858086892765208) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 104466222637210) (lf 1098989367538040852) (lf 104466222637210) (lf 104466222637210)) (node (lf 8255283307) (lf 137455463252086) (lf 8255283307) (lf 8255283307)) (lf 3178861)) (node (node (lf 50031738724379) (lf 3355738145) (lf 50031738724379) (lf 50031738724379)) (node (lf 5167980613) (lf 9224317875248083648534) (lf 5167980613) (lf 5167980613)) (lf 1684412239320891446) (lf 900809545872900120)) (node (node (lf 57727649128487) (lf 9224281840953506480140) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465169) (lf 409636) (lf 5436465169) (lf 5436465169)) (lf 17114816759) (lf 1116985077504344104)) (node (node (lf 168229171806259) (lf 909809593067159572) (lf 168229171806259) (lf 168229171806259)) (node (lf 12765696388745191374874) (lf 1108019656671526950) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3375413) (lf 954873083104755784))) (node (node (node (lf 927837190414786698) (lf 9298113862040845713436) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107373) (lf 1126034055449444372) (lf 12685107373) (lf 12685107373)) (lf 13429788191944845393964) (lf 3219847)) (node (node (lf 120409073901723) (lf 909835981346619425) (lf 120409073901723) (lf 120409073901723)) (node (lf 1035945575865442498) (lf 84665751093274) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 136905775554745) (lf 774708756574732316)) (node (node (lf 3020201997) (lf 5682272792713718054926) (lf 3020201997) (lf 3020201997)) (node (lf 1744981) (lf 1107994367903711268) (lf 1744981) (lf 1744981)) (lf 3260687) (lf 1144008874291871788)) (node (node (lf 16376103093) (lf 2550431764) (lf 16376103093) (lf 16376103093)) (node (lf 6241820701) (lf 14093533234) (lf 6241820701) (lf 6241820701)) (lf 3547567) (lf 1080977171206242382)))) (node (node (node (node (lf 13490266265) (lf 1135043456478969976) (lf 13490266265) (lf 13490266265)) (node (lf 3825655849) (lf 137447141064724) (lf 3825655849) (lf 3825655849)) (node (lf 2900074) (lf 9224317900536851087428) (lf 2900074) (lf 2900074)) (lf 3227987)) (node (node (lf 46732801187861) (lf 7527109338470707314718) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325103) (lf 891795194289373206) (lf 12819325103) (lf 12819325103)) (lf 16846332147) (lf 734173610343907344)) (node (node (lf 86440483642843358226989070) (lf 9076473701182937939980) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8634004080183119200394) (lf 7748524308352129875994) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372081034555501134042) (lf 810737553727979550)) (node (node (lf 104465417232526) (lf 78068681326606) (lf 104465417232526) (lf 104465417232526)) (node (lf 12618104419557713788950) (lf 115454224252966) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3522845) (lf 963869287243235380))) (node (node (node (lf 42334217707533) (lf 6420169582758764707864) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416524441) (lf 1107993268392067092) (lf 12416524441) (lf 12416524441)) (node (lf 66527500509225) (lf 9076861044835752968266) (lf 66527500509225) (lf 66527500509225)) (lf 3440993)) (node (node (lf 963857191877664914) (lf 9530515470) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564857) (lf 9002893895968383074326) (lf 1564857) (lf 1564857)) (lf 139104664330421) (lf 878287699444989976)) (node (node (lf 29140078370853) (lf 909804095509250060) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695823) (lf 108856349081636) (lf 1695823) (lf 1695823)) (lf 139105067180221) (lf 774711505823563816)) (node (node (lf 16174686383) (lf 115458251046926) (lf 16174686383) (lf 16174686383)) (node (lf 5973385289) (lf 1107996566926999590) (lf 5973385289) (lf 5973385289)) (lf 3195179) (lf 900822190994817082))) (node (node (node (lf 43432789811215) (lf 6420178592157042720796) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548349) (lf 1062964968028782612) (lf 1548349) (lf 1548349)) (lf 1007723) (lf 3441009)) (node (node (lf 1270064576834273307) (lf 294945) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 116561655931074) (lf 135249997512726) (lf 116561655931074) (lf 116561655931074)) (lf 140204444672183) (lf 927848735823216664)) (node (node (lf 15637815465) (lf 78067741655054) (lf 15637815465) (lf 15637815465)) (node (lf 7583965201) (lf 891820483057057828) (lf 7583965201) (lf 7583965201)) (lf 140204511772862) (lf 810742501865848876)) (node (node (lf 33538661834789) (lf 1098960780235292692) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698569883) (lf 1044942872669356082) (lf 14698569883) (lf 14698569883)) (lf 3424567) (lf 1135017068199903304))) (node (node (node (lf 10035389090458612408334) (lf 7600815249972386922526) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12685058205) (lf 7305604289999667413014) (lf 12685058205) (lf 12685058205)) (lf 139104127393965) (lf 3391869)) (node (node (lf 8043618172539944263818) (lf 639588114242846732) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12101460473106039095364) (lf 1107970178647638042) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1121531563521933496) (lf 837759151358033948)) (node (node (lf 90673421238059478307602444) (lf 82472901722126) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 64327135158293) (lf 1107996566926999588) (lf 64327135158293) (lf 64327135158293)) (lf 3490065) (lf 900815593925050414)) (node (node (lf 30239992635415) (lf 111055640756244) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794263) (lf 15570108466) (lf 1794263) (lf 1794263)) (lf 3375433) (lf 963886879429279828))))) (node (node (node (node (node (lf 1597587) (lf 1144030864524427348) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407855638) (lf 135247849357332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2089175) (lf 16509747250) (lf 2089175) (lf 2089175)) (lf 3244363)) (node (node (lf 96766755192972) (lf 6641611579735509680158) (lf 96766755192972) (lf 96766755192972)) (node (lf 1564735) (lf 9224065673668950442006) (lf 1564735) (lf 1564735)) (lf 1974385) (lf 3539325)) (node (node (lf 85835946946058649289785356) (lf 76968230027276) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15638012103) (lf 945840589646479386) (lf 15638012103) (lf 15638012103)) (lf 69827377979483) (lf 963859940924637212)) (node (node (lf 129754184654988) (lf 84671925010446) (lf 129754184654988) (lf 129754184654988)) (node (lf 134704470319301) (lf 1108000964973576228) (lf 134704470319301) (lf 134704470319301)) (lf 3408153) (lf 981880387217866798))) (node (node (node (lf 109962438312080) (lf 6346364587667236257808) (lf 109962438312080) (lf 109962438312080)) (node (lf 8120639541) (lf 127550328553492) (lf 8120639541) (lf 8120639541)) (node (lf 1925315) (lf 135253084520516) (lf 1925315) (lf 1925315)) (lf 3391829)) (node (node (lf 47832447000599) (lf 8043618184630142189620) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325175) (lf 882787994900512790) (lf 17114325175) (lf 17114325175)) (lf 2007157) (lf 810737552788455440)) (node (node (lf 87421577519247) (lf 76968364376076) (lf 87421577519247) (lf 87421577519247)) (node (lf 59928551710789) (lf 9076707896060143026202) (lf 59928551710789) (lf 59928551710789)) (lf 9372076526007534436538) (lf 918823944785068062)) (node (node (lf 3288719377) (lf 1044913185855258638) (lf 3288719377) (lf 3288719377)) (node (lf 135804116164807) (lf 137447141163046) (lf 135804116164807) (lf 135804116164807)) (lf 3490079) (lf 1144013272338382900))) (node (node (node (lf 112709673787531) (lf 8043483061248158040088) (lf 112709673787531) (lf 112709673787531)) (node (lf 3959840795) (lf 1062958370958917652) (lf 3959840795) (lf 3959840795)) (node (lf 136905372803241) (lf 9076897073632771997770) (lf 136905372803241) (lf 136905372803241)) (lf 3195235)) (node (node (lf 10330573028833030774806) (lf 909809593067249686) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 104466222612656) (lf 9002920917566147346454) (lf 104466222612656) (lf 104466222612656)) (lf 2023543) (lf 878296495538143256)) (node (node (lf 30239724216359) (lf 7453367388276404027404) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813078204559) (lf 135247849373732) (lf 113813078204559) (lf 113813078204559)) (lf 139104597409980) (lf 900812295390167080)) (node (node (lf 16174686377) (lf 135249460641806) (lf 16174686377) (lf 16174686377)) (node (lf 1794139) (lf 1126015363751493670) (lf 1794139) (lf 1794139)) (lf 3506477) (lf 1080966176089964602))) (node (node (node (lf 87420906365067) (lf 8855148809891132719132) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094074925) (lf 1062977062656868372) (lf 4094074925) (lf 4094074925)) (lf 1941613) (lf 3178869)) (node (node (lf 102814874558611) (lf 108856349081633) (lf 102814874558611) (lf 102814874558611)) (node (lf 179226167279687) (lf 891797393312612378) (lf 179226167279687) (lf 179226167279687)) (lf 9150697582724241866934) (lf 1116982327987077144)) (node (node (lf 163834346455084) (lf 909805195020632078) (lf 163834346455084) (lf 163834346455084)) (node (lf 185823505580115) (lf 1098986069003108388) (lf 185823505580115) (lf 185823505580115)) (lf 3219847) (lf 927836092177694764)) (node (node (lf 64324987297813) (lf 84665750994964) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855771) (lf 1107994367903711282) (lf 138003407855771) (lf 138003407855771)) (lf 3350935) (lf 981896879892283468)))) (node (node (node (node (lf 565261) (lf 1135024764781297750) (lf 565261) (lf 565261)) (node (lf 135252682408119) (lf 108856349081620) (lf 135252682408119) (lf 135252682408119)) (node (lf 2089119) (lf 7453376426261984362564) (lf 2089119) (lf 2089119)) (lf 3391821)) (node (node (lf 115459056910483) (lf 6715425577628246376478) (lf 115459056910483) (lf 115459056910483)) (node (lf 4228309039) (lf 891795194289356822) (lf 4228309039) (lf 4228309039)) (lf 111225898279994892218925104) (lf 3441023)) (node (node (lf 103914386186381) (lf 909804095509004300) (lf 103914386186381) (lf 103914386186381)) (node (lf 50033081294923) (lf 1125984577425653786) (lf 50033081294923) (lf 50033081294923)) (lf 69827243499579) (lf 1144003926019784732)) (node (node (lf 3288719375) (lf 78068681310222) (lf 3288719375) (lf 3288719375)) (node (lf 16376307908) (lf 1099008059235991588) (lf 16376307908) (lf 16376307908)) (lf 3244315) (lf 1144009973803499566))) (node (node (node (lf 10403045515) (lf 6198817656675055681552) (lf 10403045515) (lf 10403045515)) (node (lf 12416639157) (lf 135247849472020) (lf 12416639157) (lf 12416639157)) (node (lf 16577798375) (lf 9076743949046417866822) (lf 16577798375) (lf 16577798375)) (lf 3490135)) (node (node (lf 10256777044239291973655) (lf 76968230133772) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 516129) (lf 1062931982679687190) (lf 516129) (lf 516129)) (lf 68727329169461) (lf 918823943845543952)) (node (node (lf 12819095707) (lf 945832893064970252) (lf 12819095707) (lf 12819095707)) (node (lf 130305886871749) (lf 127553684439066) (lf 130305886871749) (lf 130305886871749)) (lf 114852675792889672658419804) (lf 963859941058854942)) (node (node (lf 7583703085) (lf 107761669537806) (lf 7583703085) (lf 7583703085)) (node (lf 16577650839) (lf 1098986069003108390) (lf 16577650839) (lf 16577650839)) (lf 3260711) (lf 954863187500105782))) (node (node (node (lf 112711552966797) (lf 6641539518842936737816) (lf 112711552966797) (lf 112711552966797)) (node (lf 94905178124558541550665754) (lf 1044946171204288532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1080992019110232232) (lf 9224480037820018114642) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3342691)) (node (node (lf 1269787) (lf 891797393312587802) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 115458787917846) (lf 1728707) (lf 1728707)) (lf 69826975031351) (lf 819744752580083736)) (node (node (lf 1384489) (lf 8707754992490189996044) (lf 1384489) (lf 1384489)) (node (lf 5436465229) (lf 111055640870948) (lf 5436465229) (lf 5436465229)) (lf 14093889002893577470014) (lf 963862690173468712)) (node (node (lf 1378133375436881971) (lf 82466727706644) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 50033349713947) (lf 16375513126) (lf 50033349713947) (lf 50033349713947)) (lf 3277107) (lf 918844286085726280))) (node (node (node (lf 96217938911371) (lf 8043591149838238384156) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107757) (lf 16375513108) (lf 8389107757) (lf 8389107757)) (lf 68726792233005) (lf 3424633)) (node (node (lf 120409073885339) (lf 1044942874347372612) (lf 120409073885339) (lf 120409073885339)) (node (lf 963883583378350274) (lf 1098962979258662938) (lf 963883583378350274) (lf 963883583378350274)) (lf 113643749955258445950812216) (lf 734173611149213724)) (node (node (lf 3288703013) (lf 9529622542) (lf 3288703013) (lf 3288703013)) (node (lf 8929188018558074372242) (lf 1062958370958917668) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3449251) (lf 1080958479508570156)) (node (node (lf 12617973941) (lf 1044919782924828692) (lf 12617973941) (lf 12617973941)) (node (lf 8389369947) (lf 1107996566926999602) (lf 8389369947) (lf 8389369947)) (lf 3473729) (lf 954876381639639118)))) (node (node (node (node (lf 11342651537) (lf 1117024659922944112) (lf 11342651537) (lf 11342651537)) (node (lf 135252682399894) (lf 311316) (lf 135252682399894) (lf 135252682399894)) (node (lf 729121) (lf 9076707919149887209540) (lf 729121) (lf 729121)) (lf 3440975)) (node (node (lf 5704458261) (lf 7896017198347805163550) (lf 5704458261) (lf 5704458261)) (node (lf 8523341871) (lf 1107967979624366102) (lf 8523341871) (lf 8523341871)) (lf 16175136944) (lf 734170311808974864)) (node (node (lf 12617752716) (lf 1098955282677137420) (lf 12617752716) (lf 12617752716)) (node (lf 120410416455883) (lf 9076680874462378754074) (lf 120410416455883) (lf 120410416455883)) (lf 140204713140411) (lf 878296495940796446)) (node (node (lf 12752126127) (lf 1098956382188896270) (lf 12752126127) (lf 12752126127)) (node (lf 47834326425623) (lf 1126035154961088548) (lf 47834326425623) (lf 47834326425623)) (lf 3391773) (lf 918833290969448500))) (node (node (node (lf 3020038157) (lf 6862900443329807499280) (lf 3020038157) (lf 3020038157)) (node (lf 12416622761) (lf 945863679390810132) (lf 12416622761) (lf 12416622761)) (node (lf 66528037642313) (lf 9076743951245441122378) (lf 66528037642313) (lf 66528037642313)) (lf 3318163)) (node (node (lf 118209782161559) (lf 78073982910478) (lf 118209782161559) (lf 118209782161559)) (node (lf 401441) (lf 7305793441184017317910) (lf 401441) (lf 401441)) (lf 139104933028053) (lf 1134996725959720976)) (node (node (lf 270365) (lf 76969169698828) (lf 270365) (lf 270365)) (node (lf 129756131049668) (lf 137449289236506) (lf 129756131049668) (lf 129756131049668)) (lf 114852675792886373586534460) (lf 1134996726899245086)) (node (node (lf 11879702701) (lf 111060204470286) (lf 11879702701) (lf 11879702701)) (node (lf 5973401673) (lf 1107994367903711270) (lf 5973401673) (lf 5973401673)) (lf 3506473) (lf 1116992774085738550))) (node (node (node (lf 918828892453707914) (lf 7896026202248525037592) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 137451705696443) (lf 1107996566926999572) (lf 137451705696443) (lf 137451705696443)) (node (lf 7315742795) (lf 9224480056511715786868) (lf 7315742795) (lf 7315742795)) (lf 3244397)) (node (node (lf 50031738740763) (lf 8657453092) (lf 50031738740763) (lf 50031738740763)) (node (lf 5704884293) (lf 127553416003606) (lf 5704884293) (lf 5704884293)) (lf 1684415537855774774) (lf 918823944382414872)) (node (node (lf 10920724719606218145828) (lf 115458116829196) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5436448841) (lf 134148203626532) (lf 5436448841) (lf 5436448841)) (lf 140204578889919) (lf 1134999476013858856)) (node (node (lf 1482805) (lf 945838390622994452) (lf 1482805) (lf 1482805)) (node (lf 12765696388745191309338) (lf 1126035154961088550) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3391797) (lf 963880282359513160))) (node (node (node (lf 927837191354310794) (lf 6420223629252828135454) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107357) (lf 1126035154961088532) (lf 12685107357) (lf 12685107357)) (lf 139104396091627) (lf 3244411)) (node (node (lf 6862900449933387776138) (lf 945866977925742625) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1646665) (lf 909811792090546202) (lf 1646665) (lf 1646665)) (lf 136905775456441) (lf 783715955829489692)) (node (node (lf 7315234853) (lf 675618011981463566) (lf 7315234853) (lf 7315234853)) (node (lf 51132995625029) (lf 945866977925742628) (lf 51132995625029) (lf 51132995625029)) (lf 3293455) (lf 810743601377476654)) (node (node (lf 1499191) (lf 3355738132) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 1098993765584617522) (lf 8389369933) (lf 8389369933)) (lf 3211591) (lf 1117005968225271886)))) (node (node (node (node (lf 11275534480) (lf 1144050655733727352) (lf 11275534480) (lf 11275534480)) (node (lf 3825655833) (lf 107756703334420) (lf 3825655833) (lf 3825655833)) (node (lf 1925351) (lf 8707908145663846449220) (lf 1925351) (lf 1925351)) (lf 3277139)) (node (node (lf 5704687637) (lf 9297996769550045495326) (lf 5704687637) (lf 5704687637)) (node (lf 12819325087) (lf 909809593067290646) (lf 12819325087) (lf 12819325087)) (lf 16443662547) (lf 878288798419763216)) (node (node (lf 10551681742394114621454) (lf 693631311784656908) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 8634058123378647646346) (lf 108861986488346) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 9372081034555501134010) (lf 819744752982736926)) (node (node (lf 12752117902) (lf 9529769998) (lf 12752117902) (lf 12752117902)) (node (lf 12618104419557713690646) (lf 129749620244518) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3359007) (lf 981883685752750132))) (node (node (node (lf 5167620109) (lf 6862891440528599253016) (lf 5167620109) (lf 5167620109)) (node (lf 16711622825) (lf 1126007667169984532) (lf 16711622825) (lf 16711622825)) (node (lf 1621361844068098088) (lf 9224434997425697816650) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3473761)) (node (node (lf 963870386017198226) (lf 2416189460) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564849) (lf 108861718052886) (lf 1564849) (lf 1564849)) (lf 1135043461982863572) (lf 734173610880778264)) (node (node (lf 3020234789) (lf 1044912086343630860) (lf 3020234789) (lf 3020234789)) (node (lf 44535523139655) (lf 111055640772644) (lf 44535523139655) (lf 44535523139655)) (lf 139104664527037) (lf 783718705078321192)) (node (node (lf 11879686313) (lf 9224317870850037137422) (lf 11879686313) (lf 11879686313)) (node (lf 8120901717) (lf 1126010965704917030) (lf 8120901717) (lf 8120901717)) (lf 3244331) (lf 927843788759089210))) (node (node (node (lf 43433863553039) (lf 6641539521041959993372) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124085) (lf 14093533204) (lf 4094124085) (lf 4094124085)) (lf 876619) (lf 3457393)) (node (node (lf 1270064576834289691) (lf 1056804) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 116561924366530) (lf 137449020801046) (lf 116561924366530) (lf 116561924366530)) (lf 136905775308983) (lf 954852741401444376)) (node (node (lf 15637881001) (lf 78067875872782) (lf 15637881001) (lf 15637881001)) (node (lf 1728595) (lf 909834881834975268) (lf 1728595) (lf 1728595)) (lf 1056895) (lf 819749701120606252)) (node (node (lf 64325524299827) (lf 1107967979624251412) (lf 64325524299827) (lf 64325524299827)) (node (lf 16846119115) (lf 13153894450) (lf 16846119115) (lf 16846119115)) (lf 3359035) (lf 1144024267454660680))) (node (node (node (lf 10035389090458612408332) (lf 7895963155152276619294) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16980091061) (lf 7453178242589612261398) (lf 16980091061) (lf 16980091061)) (lf 1135039063399416012) (lf 3416479)) (node (node (lf 8043618171440365453450) (lf 639588115316588556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12101532535098593321030) (lf 1125984577425555482) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 136905708437688) (lf 900809546141335580)) (node (node (lf 130304007577741) (lf 9076473702282449567758) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135043605) (lf 1126010965704917028) (lf 64327135043605) (lf 64327135043605)) (lf 3211543) (lf 918829992434565166)) (node (node (lf 65424633258023) (lf 115454224138260) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794255) (lf 1099005860212703282) (lf 1794255) (lf 1794255)) (lf 3424585) (lf 981901277938794580))))))
set_option maxRecDepth 524288 in
private def p22388 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16fe22f83128b6b159462c42f385960bca177c2cb05dd0bc616582f086e30b3c1b84373859e0dca18cc2cd06310c861668320863f0b3418f45ad859234422d5c28116e915fe15c85ed088719c42da443f83aa17040b443938a52149217ec2b90836325c2f9417182e20bf4192cb4f0022288a17ecd5b16f505c62bf817116a60044514417182e205e65a88011144905c617e817102ee317a0b8c8d511ae107432686490c6e19ac30586210b7e059c0b5817102f233fc10181fb057217a42f9868b0bea177c321824f079e0da41b3831307260fc4192841a85fb06440c98b5502ee1074323864d0c92191433a86370cd619cc2fb85ad0ca619a430586210b7e16ac0b4893f03f6051c0a280150022289c12f82fd06d20f3c12785e50bbe17d434586950baa07ac276843f09a215942a842fd872a0e4c2668443087e0d6c17e85fd0d1618542ef8343049e0f3c18a493f8326062c64a814b134e053c00a800d17ba24fc014808100ea3494011833d17c60bdc1724d5d8bd20ae26adc1ff0c95356615c85f50be5355e0ff8d5582a6351a2e7c1d502d617062e085ce8aff07fc3258b83083a191c33a85ad03fe324c2bf8d5382c605326a8c029010201522bfcc93048e090c0ff841d0c9219ac2df864d0c6e188430586470cea15fc32581670316064c4ca8aed1aa20f1c6818a95073202b41b28097140535461b4831507320cf40cf8a949a0702240938d028c971074323864b0cea19642d685cf029605040e84d41810201c20cfc02f1a8106660cc82bf033d181630283149907092c64145778c6e15da6a7c39b05d135361e883689a9713b426a466d8cb219b233cc6590cf132ce659814c8cef116c1e983148ad315a433b4d498112049c0604d47993a052a6a2c4230011350e0fe8c7e9a83049c03b464f8c9e107269fc19318bd34f61e9845b18e91a262af85850d161a242a84d3b8382021a69cc2850a8912362b2848c9a6f09c429a4d35816e08cc0664d33888a111c011457b883615ec0924b0f81ae142c0e68b0e9a6315841f984af0a6d0c6e016831a9a5f02346904d1781260fd468b4d2d8cc615f6320857c9a5706d41ae807a9a330fec68c86850a6d34a6165830505b5349e2d4838a8d0b1a142cdc6410b3516a618280248ae715cc2d44d25860a008a2cbc24d02d10b76165830505b915b609b81090b2e15b42c380c89a1300bc6844d178272345a691c0891a4300ac0044d1f8572031c2f685898ce2162268ec0b90011346e2f682b885eb0bd415c45db8d16176a2c5c6410b153466138810c8af7167c31c45718ae215ea2cfc68b0b3d345e0648d0b0219345633a86689a270d9464c81d09a230c2416d4c6b98d6107266ac13719a9343e184838e9a1b191420e4c5d883a31741884d0b8b2e19fc2c3465f8ae2197a2dcc5730b71342604480089a0f0b641c74d05836a0d74247467d8cfe19f22c6c5730b19340e01781009a03095c0804cff993a053267ec1fd0acd33ee046802f001133de15c84f105eb15bc2f640eb85960bd2073c0eb01ce0022313c41b0c4e0e122a7c41b19ee153a67cc41b0aa633de670863899eb0a8c0cec1b9033933ce13b8cf185360b1a07ec2c5057a065207dc0fd000203ea2f5c5eb0571317e20e8c5f02cd33be0c9814899db0b2416e4ce399c60ae2209c21b082533ae0fe8a1a99d312842714ce78492075264bc5730c8519be64b857e8adf15bc33741e9851207a25bac04f0229189e31d86138cfe189a2e3cb75072e2e1a0bec26f07ee11bc0be832d0b8e19043094ce58572154c671c5e919c31a2c3444cdf8cea15fa5c4cb89079e2dfa0f4c25f0436073415c8cdf03d1175e33f85d699bf175c33f85ea99bb037c66dc61d0b1f19ac2c74cd988c2121266bc4490a05104e134841299ab04340f685990bb319c42ec4cd384f607c2209c1cd0512104c0f44cd188c210b2667c41f0a4d333614d8254995f32bc2bf45c18cb21702665c45f02cd31e622f831118f205a2664c45902d1331e14f8132998b32bc2d64cc38c0e1872660c68b0bbd154e2af8552997f19fc2cb44718ac215942384cbd8c3a19ac33b462b8d1618aa32dc65b0d16185232ac6730ca932ee64e81489973191c20e44138bae17642b6856f0bd6166415c84130219160632c8580996732cc17245fb8c6e17ea2e2c19302d515ae2b585c4996f117c18a8c7902d516ce2b585b2996b0ea40604cad868232b22b3c567029932ce2fd86370b6132c62fb8caf8cea186a656c45718e5181e335860699570b3419882de820b041406e4ca983fe0e5464d4ca783a632641b34ca58c6e1882651c4af194310741b3864b0c3f196430f4c9f848e31fa64ec41d0b5a19d43234c9b86d2075464cc6210c6e174264bc6750b9532560a9814a992707fc63fc41d18fe07522b3c5ad0ace172c0ea4c9198b6172a647c1ff03a93236325841c991719cc2d54c89990a321e63f841c990b078c0e94c5d98ba181a641c1e5190310740e98c7f8c9631f632c85ce98c331840b44c7b864631d2639cc73062931e62e18c778c6e182a63ac31318e715a43034c7185d21816634860498df00a4040807498db00a40044c6b8c8e31a633a85f698cf107462f816a98cb19ac2df45698ad2318e324841c98c3107462fc5bf18bb19ac32445bd8b7a316e33a85ac98b30d6c0d9843b0919) (ReplayFast.packedGroup 6 0x318c20e8607194a19c2243c2a3033511ce29284010a3d0f0e11a84fe8727022c4ec42e586820b9219fc0150653004451b43278022296a18ac169060717040e942eb86da0e4434542178f62084e10b82bd04250b9632382e48407091c647409786060c9c181809716ca11cc1818203011a022c5768a95090e2d52101c47306060bac5b888dd11be32e468a841d0bf6318c305860718ca0c544ca8393085217a4499817b0652194c0b4816706220c4c29483ef04ca090c0c6833f078e053432c85490722134417384d70786080a1c9c30308e60bac5b8841d0bf61294631860b18ca2d540ff86550c8a0f6c59e83928cab0bdc17383910c9b0f6c32c4487840a327a04bc303012d0bae18183270606025c631860716ca3444175830507420bba175c33d05d6341204bc097170511ce5a18303802a0c0a18ac341195a0ba41e383910cb10c0e04b83030caa19340bb84c70c72318c20e8c650c0e182c2fd81670316064c0068473129626bc6098c6f067a0ba418a8d4f07220f1c55d808b0cb111ce0bb8169048612942d68323062611d42398bdd078e14a4243841f029a23cc16c83871837113c225823f09fd29a619182de8c9b306c0bb8c6318ca059c0c586071782064c4de800d0612255c322864d18dd195632a8638940b00444ed48f3880e0db232ac01114d2355c51546038022284a181ca050606107c210843105da318c63286070c162f7432288f2860728140bb80971a2e308425283a906062eb455d82050c962f7a181c4c706060bc419e86450622180c645865508ea11cc2948487089e112c0a7823f028a13fc0eb83870989308660d830305e2318c19e8c209a2f318c30388f31a230c146884cff8caa3432610c6071a092816502841f084210c46318c650c0e182c5ee8cff11e52816179830714092c7e1c382de940b0bcc18288f397be2eb46ab8c208cb312941b94657860e0bc22bbc17b1251148e66183668a43078463e81d289ab15dc2e14171861233b204bc09702e21092238c30705e510965b283278026280a0b8c425012e14140bb8cb9083a318c68a8c7718ca182c0b3816908e206440c68243064e0c4c23a83c7079e14a4132814d0a9205c426b81ff03f6093c660801511e635720b8c425083a31dc1938311067a025c1af8391072a00546098171086203aa193c177084a318c63281670326062c20e8c77012e119c1918329064e252c4d78029010201d4038805500a60cf41408315030a0f3c16281bf162a007c09380cc884b2d0c04b819e84570044506419f802a2eb204bc0970ca1053629184250a41025e0cf85051a2e2dc41ca841d194a0da41ca8cb918d20ba41a08995083a329431e8aed067a318c6328d1518b6337c1e38657152a0814056814d09ae13540a583650782025c0c8822b0cb1067e1af841d194a067c0b883091409067e0bb8d1718c631940b381930316107463b835f072a0e644d98abf02e216b4191831106260cf41e7819f163d345e20e8c7706be05c421883031a230bc419e8d058c8a0c420b8c467061a14140b84cff864634a25eec17717b9335618282f29963004c4fa4c97840a053264ac1ff0b9d31c62d382b8967b32e463f8c5b1aa50bf60c9814c8407080c0fd82fc8c7f18fc59e4c5f830a1dd262cc20f046602f25f1c37519d928165028cec97bb0e4c1e3831296eb064c0b3439382d211d4121839296cf329463b85bf879e16fc1b3832306ea0b7a258c4ed09611926324841c969f0d046388310951f0b6c16f82f706ea283e1738cb106c928161ba8364934f094412982c6927f0a1408b48d78bfa1722345cced0d130bdc173467f872a0e64547467586f20df44fc467396ce0dec50246718c7a0c541c8833d01d519be1e782f105e60cf41c88315198618f2335c01114d119a61e7863d198616fa330c0110cc1199e14185468cc3005451c443f848e10fa32cc6890191195e0cf8d030316090c0b5465382f60ca423a46518c722d0a326c33d0621192665283648c8f0c4417b864586460b6a04fc09f012e074433780ac8c870b2c6914641860a0082306c3cf048e0c540ea85d30c1918fe0088a0e8c7b0f3c1b4463b86820ba220dc48b0cbe106a31cc011142d18de09b8d188c6709a466a4413826e104a318c3c11a2d18be2b08d368beb08c410644f18ac613c2085c1370215042609b8108820f04dc083410d826e04322a8c55f0aa1152e2af854a8a9b157c2a64079827601e2277c56309dd14c62b0853080ff04ec03f407b827601ea244c5650911123e2b2848e819304e406440c582720312063c139018d14ce2b085328a6f158429b452f8ac214ba29ac5610a69122e2b2848a8b3b17d42ce46018c8218ba2f3c6410c01169e32085a68ba7179c2e945938c6e164a2c1c6370b05186633086188c231984308462d8ce218b22ffc6710bfd177633885dc8c4319fc319460f8cfe183a2f0c67f0bc1185634586308b2319642c8460b8cd6195a2fec6730ccd17de3398650883b193420e441b8c7e106a2f9c63d083517c631d841a8bdf18e420d42b98be20ae22f6c5ef057117a61648c6c823f04d408f4121826a0482091c1350245047609a811c80fb04ec03e4125826a049218dc2cd063517961358d308bbf04ec69545d58aca341216dc2c905b50c76166831c85bf0b2416f436f859e0dba1b6c2cf06d9)) (q (ReplayFast.packedGroup 6 0x331625f827f03dd325e64b8399198923ce232832090df0e6443788f29c5f11242804e2d8aa638ae09285738ae61a52714c4f309c534ae0c98d2a9c4f092457f4e25950a07f457e4ae780222b9a5b9c1e516e5388e2e485fd096133de2b18cf69c0f00547034e2194be022c4ed4e1f83ca345a0b3c17702cd387616080cc9c37230415c4629874e03aa2cec59d0c5137be6f781d49b7b36f40114e19857e06120a4c1930291385e1a283209c270d1c7094e158326159a709cd750641384622b86489c1f2a9c0458bda9257004c495463b846a140a302c3410c0a18ea706cb6101162a32705ca9101122ba252dc9d1011628da1c9c39314b5375622f8dd49c13293404589d493d7293404689ea9c0f272c04589fe9c0b00544824e0382f633226ffc0c31bfd380600889109bff0bdc0124dfd801a00444854dfb801a37ea495c92b1bf300346fc4dfb80222432600c1e7180137e600589f88ad30714043445588aa15a26fbc087003d24160078013120d16362c686869207240c04489049a5f078448b4c919a5e32446f44df5991605126f7c0df0b2617426e8c1e51ba133f60c98cfc969737bc5a54cb1802a32c2194c32916c137ce1f483209be300546f7c011143d328e1e38ca298c311640bb824718c12f8658c824717c137a60a98de8993332641b44ded939e02244f34deb848e05a24f1c08913c537a60fe814a93df098c31849d993b202244f74de7952a02245764de5802a28d26f1c0811a6237866dd80229bbf06ec1634ddd8a5214726edc39705cd36e600a8dda932336e44c84ddb8022258a6ecc3fd0641229e22f845d1375226613981f090df32641b2486d866e015a42fc86d10de217c06a889890df035c437486d90da229c06988909baf09dc0894dd5848e32226e9c45f136d374612381d29b9f101419049ab871e0dba46bc1e31389060646b897103c226aa0bfc18102fe0b1a46bc1e303ce2582259c8d7096537361e78247194d372e1e78312995f32bc0564d4b802225ba2d7c153040a052c2d78d4a9b93078c3384cc5998a0d92697c1e31a5d0ec61d882f29b8f092422e8c889b6707dc274451383aa144c0fb854909d136b60de81949b47040c0b680568ceb04e433a4d1f878236b267bc1391a3d106e09d841a8c1b04e467b454f826a153a2f6c45f0c190a2614485ec84130874104463784e218da6c8c1b51b65359e1978d90844b08946b3468584de1a126cec35d1b45360e2178d9c83130fec0c443c5878a360a26ac08b09a937161198d649b87117c188462f87f618ba2fac2a30be936561408d948caf10c432b4dc18482140a6dfc241019936f60048021011236ee11e80cc9b73004c4ae4db7865e34a26dac2bf058a08326d9c35d00f634b46d14db1836e06522f5c139044a17aa6d7c1a9091917b612f821b0bd9176e16282c303dd082614b83bb014e133c0a380c70412176c2c24dad812603241c286130b0d347e1e2822d1a3d33462508cd09b5710d424b486f81a221ba6d4c02d063d369e19a8d289b4b128c1d383729b4706d42454da188ee10b220dc1b506ba106a199c463005a0ccc18f46158c2a1652108c4e10421367e1f7850b07ad3676279844c9b370f3463a4cf7845a0f1467b4d998be631c6316839c8ceb028c10f8c71024919ce33a867290c304dc09d8135105a00644304d97801a005419648e391da078c4714d95809e045a13dc27b03dd364e14181b70305353625084610a4d33766a683d119b91496230849d0a72149265ec1870ec914461b38cbd0a21364667d8d8f87fe0c7a6c6c38b0989326e1cb81fd1935362e08481210b3e16526c4c299024506261388532830f061c16181889b0f06d41ae848c9b0b016c14a81249b0708b42774d8187a20d9a6bfc031068e0c726bec39706c935ee4d48bed06822f926bcc4ab156535de0dd806d010d35d61fe80ea9ae70ffc20283728cb30f9432c457f8afe055a6b8c339090535be13b80ef022535b60df8275058d35ae0de84968cdb11743364d51805202046a880531ad30a0408943c389be0f0a66bc23f19ad359e04883bb01891a161fd804108de042c34285349acb02cc0664d63835e122a67dc32f19f53586141847d0a89342e68580c49abf108c226425b866a0b6a12cc249049a279a0fac2590576096a0f9c1f5058207ca6abc2491901354e1a383208a9f0a642a74d4f8532154269bcce10aa1025e22b80969a6302040104d2f83fa07422b4c52b0ad21442695c2490b9d13561d4837280cb05ac26a806499ff00b4198831c98bb115c62e447599fe11d2692c5fd1a1905260a981489a3334240cd45d58baa34b42ef466d849231fa269c4d30cda323268bcc8703a13456124845d1925344632f86909a0b118c0168333063933ee231831c99c708d42804cad810e071401243e7894a0f9c0468370993f0a8c64ac233041d323e1238c94984319f42f54c139742064c4d44bdd853e09525b3c01314552cf60c98bc895770f9c0468658929708144bc48f38402075246fc2cf1a5d1a2e1678cfa8d130de4259467183fe0742334c37914311956631841d0c0e17ec17245af8cda16ba329c3410621191e4d7801312dd186e334863d0646186c16d8c690d1119161ca82e68c17338c2a840f181e200222e0cc63083a181c652831106ca0cf41c882ee89af2d9c20e44d1879e) (q (ReplayFast.packedGroup 6 0x8c46fb86c70d97039408a46c7803e1b060358067027217d6076817d82fa17d4004469f9052209c0b1882a8a1703a402180e7054a0a045d58427858a060a074cdc501cd010e07382a5008608cc059820c8087039c15280430102007c2068c6f0372065a021c0e7054a04e40748049008602140258bbf0d3e0b1c0878285026602e4201840d01da0c6c2138c150d8a121c28544278272109c36c86e50d8e1bac36e848508de0c3c47c469f81ce03a40428bbf0086012415281390d3e038407686c1001206540be46c181fa17d234fc085054a04e409980b9090e03b40be8c150beb1b14285c1630d9105f636381630d9503b636886d3001103a607382a5027204ec60c801f104e33d44148163177e20aa073c13901da04d409d882501d20124425808102fa1b0435f80e71d122142074c135027203b436086bf02fa1a7c389884b106a045c13b828504fa2144429884f02c621342fa8849027a236c45f80e90a16235447281e50a4a23822faccf51a1217d2389c28103051a7e09d8135027203b441281c10376212c426816310a205f409a813901da1b0435f80e685670a8c6ef40ed8e2e24fc076871702fa0acc1198135019a045c05882c3050222240178086882b07040c142b384662f0c0768019002e1c5c69a823302fa04d420a82770566224c44b889102c6221c6bb889505de1a7a20ac717022d0ace41a813504ee0acc39b87391106227c074813d117e236c46a81e50492238429288e4856709dc09a82b310f204f445f800b115d0ace13b82bb106a033c20a82b3055e058c28585350cf633041278713027a22fc46d88e503ca1184470820f093a130426e851e8e2704d443d887710fe35dc177887d0d3f0b8c458817511b1142e09a82490a16235409e87110e2603a444040ed8e2e08cc0be813b026a1c6c41981170586033409a813b05461a7c34e8d1881d303b407480088e371c5c09d8135022e0a0413b883102c620da38bc17d046604ec09a888b02fa08cc44d8717021e04d40428cf3058e0a8c44e872302c61c6a44ec135005608cc06680b11a462214417c1630e311c5e09a87150e2e20ba44dc17d046604ec09a804911171a7434f882f9a4603320bec82f02fa04e409d813502220204412888b0466223605880cc911704ec09a869d0d3e0022396c72d0e56002241ac17702f622ba340c6810bb207b2417c17d005204420beccf1105e006400b8d69022200d40218085009620d40be82bb0225222638a8717001122163908723001105f61198cf308320adc09a82c7050a09f44428163113a226c43c889f02fa2242442c233026a1c5438b80090162083241ac82f022202146b4813502260aec13e88350336221241ac11319e220bc00b81110096021401a801908320adc09a82bb050a066c445888910ee221c446817d827a0b540be482f827604d44178baf106d20be6b48135027620c40b1883319ea20bc089827d119a20d2678c139027604d44128cf10502012408a4cf1827604d409c882510962ebc428816319e22132748c1bb0335233609e88cd048e2352747c27704a93a360248d3a9d1304e409a8e8902c62132745c04b02293a2609d813502722094678c1bb090d30560408c149833007c1188baa982b0a9468e8132978f012c19d40db879e036a5e1c27d03dd2eae14082c7037e2eaa5dfc0e5175f09dc6664bab8382007a5c4c29502452c661178cf08607091c1818dea962326144da83d3137d2bae5758b11079e0f4460c4b11983a0f4c60a4aeb96322c4c1e68b1095d32e245798aeb079a2ba25c4cb8907a60f445bb4af997a62bec1e98bba95ef2bdc5e38af907a62ee257bcbab07a20f3457b4bab977e2bfa334c66917562ebc1be8a0c8cd32f0c3348a1297870dfc1bd8bc29d0f01c420680749d0b097c1118d5c9d0707240434e81854606f41634e7f893e0e1c1b74cbd8fd632f423587e89cfb0a941074e7b88160c826e5c1f504ae0a7c07c4cc384e607ba31ec63d1986372a73cc4070a4d39de1fe83708f2b1e543cc82e30f39306e2118c1a9ceb03dc20180fe9ce70cc416d4e7183262f02737c7890eb611ac3c64675852219d270bc02d1c2d347e1fa8d1e8837159420d454f8abe153a61dc45f187518de2b086368b2f11742cb4c3f88b230fa629c45918a537e60078df89cdb0d4c6d74d6788c6359a6f9c0331be511c62188470876310cc1d84e6b8102008a6a2c19313290b3616680311a8939a611c81f087c30f841904e67859631b2484c0131211399613a82549cc714e428e4e61800610b26a2cd451c25397e1e78c489cbb00545c94e5b880a13a2709c0311c2539661a380ea99b314e466c4e5788be294a6f9c4651be5395609a81390155394e17b8dda9ca3071c24a49e993d202244e94e4f8026282216bc45f079e0b5c6504c2d87a230b2726c53908fd0b5e16b8c749c97116c6044e4988ba2b7a66dc01319b5391e118820e9c8b009401081c502c1390e10083991a25336e00a8a02820b336c0824e3d848e38f2720c539098938fe1a280ea9c7b07fc70a4c5388ba314a61fc45d08be30fa291c3cf0a46372a65bc3cd049232da71dc62b073d3346003800519a12efe1e78bbe958b2b7c22d8ac49c73117c5624e258402389271bc1fd04022f1271acaa301122bea719c1e31a2d38c652f808d13e110fe22c8177087d) (ReplayFast.packedGroup 6 0x1f1218dc005000607d414e831a906b10241fe80050006040434f8833150a09241d287c5079a2cb2416c199105920ce606869f161920b64e38833105a064c6198c07075a208c10981fd0ef120ce416842301d630ca416c199105a20c60c989c6905b1e041a089c6905715cc2a94829866a0b7a413c005017a327c0604825952e000c039800d01022472411ca970022277a3e8c42b000a0aba3aac42b000a108c1d0874785fe03aa39cc11908be2ad42158005080604b41b98a8515a60f3c12380df0b261072391c09d01321aea38dc81d100a12b43d24717885607cc11c8cc48e27001400187c501a62212372c30b0dca0cda378ccdb13f11bae3a98755086e1d1a372c42908460d146ba8e168dbb0014001812d01f201dc07b83e3053a1b6613c82568da72d4c5c781e514011b2e002800315d216dc07f40ab81561b2a339c67316c22e141bf89fe8d972d6c1238af280a7000c0c3827500a51b1e12382490d8300444f946bd83ce242a34fc3d3049a1f12029c0530382061234cc27503051a5e001801700a5186630c81e103ce2ffa30cca6b03c6289a23dc28308f6070c0c246178c2e078460046179452078c53645e79462078c53a45b7800a000c6e54591836e065a2c0c175127115d6002800304e6372a285c50b128a091c492450b849a092448f403b807200ec3b244f18852061c23f81c3030511d64a480151261109e28282568833277450c81fd1459105e0da807c863703e413b825686030a1408942ff87fe0dca15bc49f070e0aba15ac19300c90abe73b836e842b1f3c3e8842c842300c46ec82ee8337070c24b417d860a0ea417782f308420ffc26a4145874e2aea093c4a506d903ce22c8c3a81e310cc1d38cd481d3064c3ad40e782a60512071c17518f103860bb847481b314e426040b18162171205cc32f05b502de0c98cba816316f417e40af85be0c2a055c24d04922b92037c21b039a07aa034c2390199019e16d838a808b011458d8c2d185101160228c3107a62c72022c3cf079a2c8a016c04504663594016406385c60bfa021c2a3032d00b609a813700860114016813b105a1bbc378823300c6218c03480aa80c7018c30b8043026e04d4022802d10c2016420c806f0685018e09a8137008601140168861027620b400b885900c6219c0418419082e0ad42b785ff0162218c03380af10d6131c26e8869087a13c2058c137026a1bbc378813b105a01a400480b11b5602dc2638212816f15bc09b8135082e0ad42788dbf10d1019e2ff856f008604dc09a8045027620b400b8859005a218402c82330832105c15a82af015e131c2a986910c320d0c171886500ce137c2788868815f01bc17f8435087a338c434406f84660b8c43280b70199018e20c8417056e0ad421d80b902b6123433185e7002a0c02016c045008604dc09d8135005a01bc4168861002e3a0c42c88670876018c43180871aee070442e885b015e02e6221865d0b6902be15b82b502b2056c0c981751159018e21d813b026a04dc4168419082e018c43582a7015e39b4748885c815f0a9c11986630bce0bfc1718865016e0842031c43b026a04dc20c8417056e0ad409c81f700c6123422e86630cca179c2dc82ff02b20b8c646864f10ca16042d980b7015e0bf445a406388320adc157848d1a221542016c063081a01140218137027604d44168861002e021442c802d086a10ec24b8866805b04dc0218135008a04ec4168017010a2184031802d090e21740c988ba805b04dc09a88590dde1bc41198419082e0adc15a81590b6e179c17f82e1069a00b4055c88d0011018e0318137026a010c0228dc51a6a2192033c435087a21a426f850080c70e440338045008604dc09a806f10c2218c17188b90276010c09a813701721bbc37881f700c615d42c085910156348c46788eb048e0362055c139026a02ac462406f9b8a0112033c0450466010c17780eb05ee10cc43082a501660852022c043027204dc09d81351072208c152806708122114022813308061034423884300de038441d804d10820c6c18788c701c623d407584330425038e09c81370d760e5c46f88f681c304e40218137026a20e403382a5008a04cc037802b0276208c04280e1033620f2070c139026e1aec09a88390d7a058c078883e8173064c473406f826e04e409d88231a7620ec459817511b901160218067026e04e409a88390d7604ec41186bd01720024037883b03820114043406f827204dc02186bb0d7a04d441c80b900ce002409d882300de021c16181bb107a058c41f80f3199901be09b81390276010c41186bb0d7a04d441c80b90012011c0168841080610344238843061e23ea033c1370272010c35d813b104604d441c86bd00ce347409b8139008604d441c82a5041a04dc09c80430276208c09a883900d620f4037883b02c620fc03386bb0d7a0b040788ccc80df04dc09c813b0086208c040806f0582109a037c1370272010c09a8839054a0832021c0e7008601bc070811080df010c07382a50d8e038c0378115024e0832037c0e30a1603a40738139027609dc0be86990d2e1a7c037800882fb142c07486c101cd038e28580e9008604e409d80e3058609dc24380870d3d038e07386c70a1603a402182a502721b2c08a82c701c603b40be81bb0372007a363c50b01d2010c07382c50582)))) (q (q (ReplayFast.packedGroup 6 0x7a4136830b05a20b641c383b3017e07b4209832d101e1ba43ab80a70776032406381470b0a1e342cf80fd00d6016439b84d985220492196c01f05820b14135858709b21b5c36d83f7069e175c2ec8537065a184434145d988ce11a42378499030a21522ebc0350306045c36280410d75161e16082c50fe21f941fb834f0b0e14dc3418611065a00d40c181170ed60104383458785820b14233846908de12640c288a489b304e410c82c1058a029c1dd80c9018e161c2c4867d09b20fdc1fd87490e02051c08b877f010203f226cc5610be614dc233849909b21f841a987e889b30d3c1ac87f488271b3c3d587b90f621eb409c83f7069e158413583bb0be219f429b846708d211bc24c8185114507b62158005000610a416082bd07fe1034205851d063e095c08081130b3207b436787790f561bec3dc87b10f661c7c1fb827101220a54052841283db0014001810103da13622ccc06d01f9136636486f70f1a1e143c3871904e20fec04880a70522104e0698d8a84db1d5469341ed885210ac28e81ed0eae1d443888b0f0e8907b60a38af7102a1b8c104880883d3009421182190f221b343a087a503d20c2c0f68777028e09b4075879d081608243d3426d8f4a10ac21483fd080e14743cf87a70a0e2f4a0f6c2c5057a065a0f4c5610d9a04e43c8800505b20c141c3879707660fdc05f879d014e0eec0638589019217cc0a383590eee35ac3d040c9953a2a941ca8aa080df090411f801f09ea13e4253842b047608d410c82c1058a0af426287d103d20b7c136808101fa104c03780c903da1e443bb87410df2051c0248b990eba05940b18c8083db007c26c86cf03da1d0a26cc4d90b16026451e81ff143d162e36181470d91136659d8a0d03c22e62037c035094e0014001810307ea015c0c2853904ae136404e8269021a18c42cc86cf01da176403744d98d9a27bc3c940c9803e129c00280c90f221ddc36687410df2051c02481130eba058c3c980e501761c740f5c0a31545032600f84d90e861b0c39f86f302720f0404c828f0092032439e85870b16099c0d185d7057207ac46081ff118513660f686cf0d761b240a380490d8a04f44fa837b168107b609c83c1013203242c3858b0bae07b4133856d0afe051c50581dd13e907b60f6813d0ada069426c857f8ebe012437d456d8eb6012437b44d9828e0a3c70d4413806a007c3d7879b0e9a1b7c3f18783027206940a3828f08261c140248769027a099c469857e882709a404883f9021a230465f85ea84db13e4120823f004a007c11a823b09ea07a416f830b0fa210ac26284a70852108c10c82c1058a0af40438183022e35fc1a584d901d61b7403583fd080e095429384130c6609b43cd87690e9a15b43ff46338dea1be437987090adb04f4365426d87ea09b431986cd10be0f04049856c8c6709b4391867f001e18ca33fc3f50d861d1438887510782035c2b6441385be20e457587b30eda1e7c3f387c50ffe1c240d5813d00821c8c20941e9800a009400f87d1094e086416082c503d2021c0c181170dca0b441828839076602fc33f87fd0f5e1e6c3b486df0e0a029c048813d139519fe00280bf0cfe347c37d86f50df21c1c09e8723014e272a33fc6cd0d8a1b84391813d140e19fc4ff46e58852108c1858e13067107a621584c5004a007c253821905820af401a804d0096020407e883b0dca11e429c825703d21d3436187410e7a1bcc133863083d320f431986f70df61bd437c870b0d761bf40d4813d0e4607a2319c3f504da18c4319426d84c609b413488a0907b1e0c3d7879b0ed2200436f87050f8206a4048813d03d3159409c81e8907700143e8802505a20c1441c83b3017e20ec3c187af0f361b7c3fe8705028e024441e483b800a02fc41d86f70df61be438386bb028e1c8c41ec0a7139920ee1fa8d1f0c671b343628723027a18ca41cc74d0d86347c37943b3881202ec1d94833858220cc11f823504820b1415e84fb0a8e150c2aa84e907561014204830b032e0cd400f8077010d20ce25a84fb0942150a26cc2cb01d6102426c8e6100ed136625a84d909f509161228247049215ce09085730a991ce62b281b31ab917b6256822709dd173e00285cf081a101439c85ed0182208a2f6c5cf07fe102c20684050e7220cc215800506e60cf400181f7042602f41198c4b041e17b414d8101166920ce0028833156a20d60608831817a209614d8c948e73173c202840d08160ffc19e845f0142084c39c8831107226b44198243033201943c280a90ef11ce660387390b9e0284109842b000a10141ff837303fa20943d847398b9e0d2c61945cf88560014211882d106a03ac60385cf080604c4096837304261ce40fe87b10f66209459083cf185d20961cb8c4a8e7320b42e78131106a1ce22e7c835105a000c03b8827104a20d4001882d00ee209c109818b00e606ec603805908be07f438f85cf0516091c12481230b4e1a4c2a687bb0556065a41ac82d00060ff4204840700e601dc0dd818b106a20e441b88338856001400184290a4e040441948398142084c22f842b000a000c21481fd0f661c7c3dd85cf0486143c06b852702022ce241ac003105a102403b80730376101c1fe842b085220d42938837853a065a41ac40907fa0014001831b020220d44198ae316720e941238c4f079e) (q (ReplayFast.packedGroup 6 0x88c09d8dc50e32008c14c82f70572346c2138601088604941cf815700ba32ca03cc55f0a7e072416181a1014211ec14b84f91b8a00b403c8223084e19741338ce48cbb1c546c286a2884f088c2af859f0b4e3a1434988390a9a109c3b04079838e072416181a10e7a197435087110b4a016c2b88079006a00e408b86f28a7f126429f82c68cbb07240e386a11b0a1c4227cc005084602f42068497092603ac0e3847905be1c1225acdb5092d128603582410cba128223bc4f9139d009e23b849710b613f425a8241004d182e2af860a90b712d427b865c89fb071c24b42418482140211fc23f02c112d62198497092607240e38479096a216c25b80af004512862508496896b124c24b82c50a72140a250c1c7004f0724013447789fa11dc2508497058612d46d0854688ef13f423b849b10b6125a42fc9ff14c2078c5124673827a19ca42ec9351a5e250a42dc2c30a8513f627b84fd096b12d423bc42d08ee124a42cc55f051a34dc74244b9847612e40f8485585321532429c1c9092921461ef833a909f1274720484d87fe100c03b484b893a118473144b19a4a12c22edc5db0d012126000886c89eb10cc27a484787ba0822422cddb05ee2f8c6be40db826e04d406d484388ba355a18ac45d04920c52420c45f18fd0b962fd8c7705c920fe0db81851a0a060a41ec0311aa51d1e21983a70e8d20ee1ff80ea907306ac13382b890670a746b6468184e62c622f2c4af0bca027434047e788e2101432b442f885e38a23f0c3311a511eae1d68769868a0bba338c1e51c4619c23abc3350b591d3615d82c303291cb608d839719b91c2e19983ff1a091c26117820f057607c2382c30b00491ba616182c503e11b961a08c5c8daf102c07546d5838e08c416346cb81260fd468581088d8b0af415d80cd022e348c089465b80c238b21a1c3531cda196c1a146c389f2056c4e646bb83c20794577468388fe364c241466984f20b1a11acd871a5a08d232ec4450a01191625b85028c330a2c09145ed899215322f5c4b709fd031e10f80c6877f0efc2f6459986c236622c2c2db004639cc12d8bc689f7090427f4417899e15321e5c4db09fd0e8e2b2828d0a12182a11ac35d082d05ee11a8b6f02f624b211ac17702ea253a104c4a307460dca037cc6b0c8901ae035823500de102c2158423080a13a427d800507fe0dcc12085f3081a0f2c11f823b003e009418485990712082436787b30f621ebc1968361159d0826215842309d208240a385850eee1e3c3c2832d0bd5056e1008cea80df01bc0ad83cb00d608ec11a82410be60b1415e81970c321b343bb81471546028c053871d08121e7230cc61116862d540fe8a948c23166c0a986188b37166c5e7406f80d608ec11a879100de2f3c5a1859b83c62e82037c241046a1b3c3d6823b02b60f2c035823f04320b0416282bd003e13ec27b81970ef2166c0a98d45058a0af40cb842b0006108c0378077081e13a227bc2c5092d056e11f824102b61114012415b8c22090411a868309ee0f2c035823f0476306c2f9843504320b0416282bd060e056a2b6c1b303561dba0adc1970b0a162c2cd81470f1206cc1a9856d02b6110c32e848f08ce151c0c28e6e8adb051c3bb8537027a06140c1856d1a0a020404884f91af5166e3c887b50ef206cc73686630cca166c2dc815b027a1d7c0c1804d006a15fc3d5826901220fe40864611886a0f2c11f82350482086416282bd0c221eb401284450f6a06cc0ac84430cba39b40cb87788c2313dc1e5806b000a08fc11a8241058a0af40128309060e18441d9838f0fa118460cb8611085600143348401135608222fac005000617d2334c00300ee10ac0028373071219a43f787830e5a01844cf461188560014204840f08060dcc0cb8209871219a436f88070f0608243fe45f3800a02ec20480be8b171eb40a387808b0b162c36744f5875603aa037c003058a0af403743cb847e18443a586c500d613ec12086c3027208ec3a082350e86001400184290432009422287530aca0d4c36580bf0e9e13d41dd85d9018e133c2c285890eb2167c2f98401081e0c843a887110d760f2c14881208d971b0c3a18005081202ec38880a315622a8c0ff85d88c2308ec11f874100d608d412086108d8b08ec11f8741048201ac11a8611047608fc3a082350e8601ac002800305820af436285550802103c2a182570ea21c443ab874502022c3a362c241047e00943a584f704761d0436182350e8601ac21580030852108c3ac84e907560ebc20483fd06161c44190875101461aec187874910660b643ab851d0e9a141c04c89e08d772b1c54881e315551a0e11f8241003d01d6350874b0006065c39f807500be06044ca467f83fe18ce5548395155918c60ff8aa28c2310ac211840b1cb61b0c3a1800508161034202875901760cb43a785eb899e176655a8a9703c62b820b6c323000610a40b6813d007a11bc02a84851261175e203851c8b0f034453d45378e7e04f43ad44f983fa07fc4ef44f58e86029c3a7432d865a1ec4051872e8827001405d842305e20b6c36786d50dae1b7c37086db0d7e0b4c17180a9156d0cb605280a70e3d09b637f870705c61c0a0f6c09901221c120f4ccdb146501be204819700ed01ae27a84f9094e001411f823b046a090410c82c1058a007c012806f096e) (ReplayFast.packedGroup 6 0x10d42228467091e206a083c5190f9a098c29e853b04fe21443d380350d76041a09bc13710221cec3e687fb0fbe0a2c06882e3076e04841cf862d0b4504de13681370f7a0854392426d8e5e1f0c10ac0d102f504de0028003076e04dc4428729051a0b8c29f854c826f0edc0bd885501a21a3c3df862d05c60e7a021c42319d201ac21584e9098e10a4282851f0a3a0a6c10680a100860ffc07582b9042a0b4c13681370fba203c39b87f9076e0b8c29f885484db1bbc383826d0dfe21541db853e842b03bc7474137884633a4214842b0a3e1474274829b000a01ac10680bd00860ffc07582d307f609c409b82b90abe02842638505042a05ec14c88550d1a1a4c33e85a7031214d409284a70a06033c12a8e65058601642338423090e1254737844f00f2016c00b86b0842b1cbc39482150e490b4e035842b07c60f7c12a8e6504e60b4c281830b05b21312169c429088a120419b82d902e10ae6211842908561474674800509d201ac28f829b041a02f402183ff01d6028426388110e7620843fd81350ac20f8c12a8e650586097413982770eea1e9c38783fb042a1f7c00e83db0eb2088c09e82b90bca201c16c8389085e0c2a15cc46708d6206c2228498842b0edc171835102ff38ec2f7417b853215ca0b6c46d08de206203ac6170da5010e169807505be0e3416d8505084633a4214842b0a3e13a414d806b041a028428e817f008605ec2428005017a131c00184a7085e124c6b7801907ee0ffc1f1807304aa066412e82b90cfa14cc386877310321adc3fc878d008211b402f8d9080eb108c214842b0a3e13a403a85db1b1901d6282842319d210a4215851f09d20a6c035820d014214740bf804302f6121400280bd098e140c1c484f109220b0c12e827304ee065c10a844f00320ffc03a81c70e2a1cdc388816d0d3908562248017083501d609a838900d6140c26384230a0a113c1ab801905320ffc0e38075044615b4305417b80d610ac2148423042a1c9c3b287eb04de153c2538cd711321ab2021c42319d210ac274806b0852147c14d820d0142147426385050086129c17d82d302f6153c393417b894e10a40bf848500060ef412a80cf01de015c1fb817b05f21c5439b86850ddd0ef617b842b04e6019c26242d3885610a41ed851c80870bdc16d838f084633a4002842b09d201ac214851f0536083405e850305ee0b6c28e817f090a131c001850509e2113c021867319e6015c25a801706560b4c3f4835b07790cae6fd8b6485a70b4c1958807052e1e0a339c06b02ba140a278c495058612461f1825486af1d6440387750ce61e9a17dc42319d201ac214842b0a3e1474274829b02fe083405084c7085e0bea0bfce6504ea03bc278817f00a50bee253842305ee0bcc16d84290856147428f850519b20d5c2a78491076e203c3b5846f18220bec60f454f8fda1fac14c8d4f0d1a1a4c33e85a70312048438080cf1d1d124617c8d6f07ed0d5e17b82db0e2a1cdc397872708de0edc478849085f30d5c09a854f0eea2084237849082f7108c17b82f305f20edc0bd876a87ef0fdc1fc870c8d5b1c9c3f687490f2e1d9409a8299044606ac30543bd8fc61c9c1de87ec88871c4c06a80d10e610cae1ab82d30ffa1acc3958801100e0edc09d885508861a44195865f1b39106e3e787630faa1ab437f87d70fb20fd41da846d0835219638b84c290c7000c2148d8f06992186155829d0a3d216e0a3899e891f0d4c247484f87fe102c425434385c60d0a3cfc29b041d0ef61de854e8e7b04641c8832d01521b3a381c70f0dee01e438145f19c56153224ec415004512462b0835707ee17c433e852e847714e424e84bf109e08ec13d84908a4b0a6c10644db873208143d8449188c214e4240849d097e213c11d873d109614941508273058e124426d473d893a118429c84bf109e08ec2008cc30a3d1c166df840301811bce5608ac9068225fa314c4330c511bb612384b383c612cc642465d90ba07940f189068cb7128c1b9410587a204146c04601996208ae1158b3a805300a40408e86808706e4021454b8a720cea27ec53919b2066c23f42b780020ada27ccb8503ca2d421bfc9d309f2277a1bdc37f13ba2af41bd8ad086ff13f44eb837f157114fe347862d073d13f61be837913a113e61ca89d689ef0d0465b44b5896a13dc1f983f510e513de25a887107f622aa25ac3f107ee0fe443a402789fa009c16582c9061612d424b44db8aaa13dc28044b58392008a250c1e103ce2aca221c55f19f1009e013842784fe12e2209c479066d0ae634685a10a961cec3c78d850d71071e3d387990e3a030e3bb8079852a196a013c02700f2030c035800508461404322840b09b6137420780eb0926030423c8dbf015e104a03cc02700f2030e06181c681270244049879a80f3009c25082b91b8236fc1d780788573009c0e3c06b02ae125c0e4801e82af071c0b04079884610ac25084e9098e01ac25b84b50142082c29f81c9037a01e4353879d0f361e9c3668777076a371414b871d1b0a196c2d187990c5a0ffc1ce83610f3d01e629f81bd038e07240d080a108f6000c03c87750eb21e3c35c86ed04ce04f4111813b1b8a01c439d82951b0a016c2cf88b71ab901e62af853f038e072416181a1014207dc23d80790a6e1d6c3c2873f0f061a943648267076a))) (q (ReplayFast.packedGroup 6 0x141439d802d009e084c38f8293082e1a5426780430e56157c2158005000610a428f8885023e0cb435f80690e3a097c10d81cd11da2e945ac8d5902de054438a871108f6005c39981b50d3906c6211883a823f0014001888504261c7c55a81cd0e3a031625e81f2809f010c395873b0abe1cbc016842b000a000c21485050142209c06080bd0e3207dc11982970f3e147c29388850bd60f1c39a84c9077217b434786950ade18b41ce8c0706ce188c2e981d1044e097c27788e303c635640c68b4680871cec397802d08560014214837506de013c02185270e620d8404e883104250276397800501821c7c2678bf9178a07f4569404f8e761cbc016842b000a10a428f8737009e01ac3cf80c10e3e133c04e84a7095e226438e409d86ea10ac04e8cc30989013e39b83750e5e10ac00284bf0e6a12a4264804f013a2094060409d98162f541098ae103fa1c7a027c005017a1afc109832d15c1010e002842b06ea0dbc39783b50e7600b400185050a32221414680430e6a13242f6868f0ade16241df871d009e02f435f8213065a0f141168ad306fa0312027c3750e2d010e39d800500061464442872f005a01ac02784cf00861c7a027c4270e3a00140018519110a10ac1ba836f0e5e00b402780c10e3e073455a8bf9065a0e5c35f8be700c711c4120404f800a000c28c888500d600b4021c213041e209c05e82bb057e1c6427d8539030a00fe0b18714805b10ac21184c709d233a40358043005a00fc397804f0e560ffc1da842b08521414293873104f20a6c12a83ed06c2083406783d5014231c431a404f805a010c2118ce9000a12dc1ff865b071900fe01683ff098e108c21584e919d201ac021802d007e0014151820d013a018c05084290a0a149c32d827904aa033c0bd804e813b0a8c10680a1085610a428283ff0a4e09e412a82b31d02033c0bd881b06ba1ae2031c423085613a4674806b007e0a8c10680a1026a010c26384290a0a018c293827904aa3a04067817b1022205440d83b507da15942cc406387fe00b201fc02d008610ac214803f04f206c201fc043084633a4035842b09d2131c00280030a0a00fc03185190536095410682c7019e03e405081a102f61e3c3ac82950daa0714090881b0d72169402d835d0ae201ec01a893e80c700b42158429036100fe211802d19d210a421584e900d600fc050820d053606c201fc42319d2010c016842700d610ac27484c7000610a42828063007e0164038809d085e009c08f81b187fe149a04ec02d0006018c2118ce9008600fc0388059084e01ac21584e9098e14142a381b1013a047e09a829b04aa0b1c06781c102f6047c3d3878f10361dd42d38223052a159441c41b183920b1c14d809d87fe3532031c02d0086108c674842b09d2131c214850505c21d541ff852705360954067817b10221e3c14a81210b4618b41cf83b5009f201c25b838c807f108c6748043005a00fc1a68863026a00b42118ce90086109c21584e9098e001400184290a0a0c5c293829b04aa033c07c817b0f4e1e3c40d8223052a159409085a710721dd423e804f030d00fe211802709e611142a382f308f2218a016c411084633a40218427085613a426380050006141428c802d050e0afc1518077007e221439d87290e3a1c642a686910cbe018c38881a510b222ec0c988e880c701ac0b08435088e39b4399403f80d600fc0b084350892111c0d888550d1e1a4434985ff0cbe169c03187810fa61fd41ad8dae80c702743c2877d076e0d44031409d813a39b43e341b190221fec3c787df103601841a1403f826a109c01f87cd0ff61e9c3ac878f034a018445e8e850b3e186406780d106021c3a01fc1350abe21543498ce10b4e00fc09b8061013a26544cf89a90f261d140ee815103b2357209bc7770e7e06c40d981ab0f1211ec3ad409d80c2186412389a8807f1efc3cc874b0f020694742402d808614642118ce9084e01ac21584e9098e141410680a1007e00b409a809d026e157c14c88550d2633842d3812500b2066438181c7050a0b1c0d081b100f21efc742874a83631dec742873e826f1f343d3870f0eb20a2c12f8285044604dc23d8e81020d04de3fd813510361ce42cf812500b201840cc878e813b00b4021842319d201ac282809d0f9a1c3c14282c7037e06e4083c7750207058c3c7409d884610ac274806b041a0284263817b0532215406786930b4e049402c8cf506021c0a016c42319d2010c213806b085613a4263800500061414442873b0dde1c7414682850a9a0b1c670802d0e2206fc0dc882f0e2900b60d0855f051a00b4742403f800a108c21584e919d201ac10680bd0142010c28c84c70006141409b803f0206027426385050532215406886930f7e169c03c81250ef601640cc41038a0a131c0508137000a02f4001817b013b2214146854d0d2215c43948003003a0064388869d00e60d540d8819900fa017c38c403f898e010c28c8423085613a4674806b041a02842828137000a000c08180f701d6204439d87fb007e0ed440384b71a1e191201fc5190f9a0344145850504c6108c21584e919d201ac10680a1024216842f0824f0b4a197c3098cbf013a1fb41fc803f021502762118ce900d610ac08382c7097206843d38215094e10bc25b830b100e0b4404e83f50709085603585030a8e) (q (ReplayFast.packedGroup 6 0x2d445fb8a2503ce071e3d384c90f4506ce002802d009e00dc03180c5018202f4119842908561e7c1ed852682f700b40218135009e00dc03180c5104e001405e80c103ee08cc3cf820f05760afc09b84290856149c28f83950a7206140b2817b07b62fca0bdc17707b62d420b2c77509921dc209bc4290856147c1ca80050a0a13ec21385eb0a720dbc5f9818516a22e740bb84590eea1d843ad875d031a21646a340c5873601be5458011139d018e01b804f008600b4215842908460314109806f01d6043407e806b036213fc031851d0a720d1439e8aaf012e2aaa086c4c9099a1eea07ec81f099e1eda037c213155201bc39e87bb099236fc3db40c5805a10ac002842901f900de027802d085600142148037018a03f606080bd04661e7c29381b117c9031640882130f62132c037880d00d611c4280406f955208145cd40378086013c016842b000a10a401b806f018202f4119879f07be149a037c81104261ec4265880d00d613fc04e84a71022132c40680050cb20a642af842b0852028c5458aad00de0dd425b84bb0a3e1474407879d04860f1c1f4836314f618742c78c65001a00440a180dd199218da037ca9b000a19645568a8b026a1ff411d83c1155e05dc22c876b1972193c037818718d215ac17b8e7305d22dd4553835106ee15ea04dc94b133900de01b81990135027606686e0813700dc408804f008600b4282809b053226746a786930b4e04940508205042d026e02180370f0a0b84030834d0fe101b66768336806f013c408804308560014214809b0fe20ba41ff85f90bf6147429383731012181c13c80370f0a01b4405847b0ed6059420e406d8a0a2d545f68bf51a9e370c04b83c90d1a0d643078d96806f0164036829d0d6a09542c88197019e1dac0de8d89006e202c2d285710bbd026e016804f1022010c001833d00ee01cc208882703760f6c10987b10996203403584ff013a026c00c86e101462ac204dc09b01020cea04ec42b085214e4430819681371f5c16d87e505aa2a9c5cc84db17b5013e016804f16b20044517404f808600b4002804f018a03f441a8243000a10ac1b78505042602743dd87af0f62215434985a701363624086839706c21ecc0d88e15176d043670a8bc48137141410987bb10aa1a3465f867d0f621ebc002842b06de312c121850506c207543d985d10b9a14642c98c650f7203741f982710c5e026c701810c81fb00b400281f70182208c0fe8b4700221b0a077c5cf159103160168005009e010c06281f7018203bc3e180a9104503be0e68823014602a4370879d1b7e1c5a062c4290856147c2948527009e00b406280fd01de2df409b81d10b9217f40bd8c3d0a72311c006868912a620a460b417b96fa10fc1f18b26826f031401680ef16fa078452b40ef805a173c07740fd800a10ac1b78b870022298a062c4290856149c0278043005a14141f480c5048e1ea43e682130532028441381b301df2d1c0088a1a818b2bc40068015124632ac58b404f808610ac00284290a0a013c062851f01de03043dd87b110aa1a4c34a8ce10b4e1ea4122873d00d21e4412f82990abe04d41238d8900b2033410c823d01fa35640c7813681df10a421580c50a4e0f1c28f804f06ea010c01680050a0a084c0508827017a08cc10785eb050e0aec15f80ef02f606ce12387cd0ef6064c2f8417b8a522d1c12386ed17aa14e45e6818502ee1d82077c13502f60484408878f0f9a207c2d1859f0ac60ee42b7862d073a0d9c31185d303a2097c1138d5d09de06340f18b46818b00b400288350486013c0218135005a141410987bb0f62157c14c88550d261a542d3809d0e7a01a43c880c51b12385402c8b4715fa07640ee82531ab206840c781950ef10316027802d0426010c3d8873d00d21e440628b4703c2286a062c043023600b410987bb053204d428285670316063406240c783b2077430540c5842607542e58c5b0296000c11181410c16266412e826904ce01c43af857f0829027610987bb10aa1a4c2d38299154a05ec09280cf00b2064c04e8778809f010c09a802d000a07dc14880c1018e20440548aa503f2031407780cf038e1dd40d985d9009e1e9a0d9ca9702ee05bc4658505094e06cc410826f184214c20e3caa5000609d473282bf053a060c3c781931a8225fa0d9ca9704f214e412a8ad9057e05dc62f40ef848620441ba8a8502422aec2d085a315a619f42b781b3094e03bc25b81c7103d03be21584290a0a147441080ef03121c3a0d9ca97085610a457085d9194e12cc1e38ddc818b10ac214851f0f9a073406287a6818f0dd421584290a0a2154347856f03662a9454b817b018e07e4122851f0f8614a43768ae1096e1f240e3c3b909dd06ce05180a903fa1b845a38069023e1e72063c8550d26169c1488aa5152e05ec09280cf00b2064c027809d023e1dda04ec29d0e9a0952027c27304aa0af40f74043805a1414397873b009e084c38f8293082e1a3c2c480430d7e0cb41dd80c6808700b439d804f00860274397850504261c7c14984170d2a133c2af80690e3a06cc109871f043623245528a9703ba35640c6816f02a21c6438a8711047a20ca0d9c72f04261c7c26781fd168e047e0f086c2813b1cbc109871f099e001455a811f17ce0e5c326809c823f2e9421180eb0b9e0d145f740438e5e) (ReplayFast.packedGroup 6 0xb400184290846031436b840b0aaa10042ac8e7b023a01dc0b2871f0f5a1de4030899f026e05bc26d839b136105be2e789b882cb059405487291af607f41008e37072e2eda0b2c0c90cfe208a0a8c1ff15b904de20587ad0e3e000c2ac811d0ef201dc08fc06112f904760018197033206ec03940c5800a193204ec73d065a1afa021c02d000a010c11980bd0aaa084a027c719014a1b22021c02d054e010a01bc02d000a00dc06080bd054e08cc021c555041d00de397802d0856108c04e80430aae08343d884e7018a2ac4021809d005a155c10687b1006e1f0c39781cd0f3a013c0688bc30e0d013e01b87c3008602740168557041a1ec40e6879d000a000c5e180f71505010e04e80370f86001400182130f62013c406811f008607343ce824701a62f0c07b4043806e013c406802d0086145408f87c3101e09942b081b104261ec404e872f051604d42148ab515162a6c55481fb023a033c068870702ca04dc2cf8d5d034205bc0a8876b0e9e16ac140818502c2111c23f416580b2064c3c282ab081606540dd87f100ba1ad209bc2130f621364397411d878e0a2c2828a7b049e0fa42f18aab0b4e117c302811c823f084c09b40c58146047a021c2130f621f0c397800500062024080804303120592027c2130f6200dc3e1872f005a001400180c5009e145440481010086062606b8e24809f13ac10987b10f8610ac40781890f3a13040e684ab009d062639782130f62028c03486e0818b027401b87c30e5e00b4002800302ca14540c480c5178603dc2c38706818b203c275842b018a1e720c4c2130f621f0c3978005000607343ce8bc301ee1c1c06880d282cb084c3d887c30e5e001400188090202010c06b80d394f207fc542409d8e5e00dc3e1828b057a0b14160806b101a027437080d30f3a08bc11b832d0e9e059467b826304c21c1c3b581830092007a0b2c1a5032e1e12069c09d0dc201ac4068563058a0af439780370f860a2c12f80d3042608c4263874f032e1e140d2860d086a10e424b880a81a7075c04e86e100d6203401b87c3005a10ac21187b1065a139c0e680430a2a203c062c4c11af10276035880d006e1f0c016842b084608cc11c87b109ce1e740e680430a2a203c26084ab1566013e5d182051815010e3e1872f000a000c404810101ae2c3453d820515e900de0168517101e010c01b80c5065a1b8404e806b0472013a04ec043005a145c4078037018a0cb404e40378e5e00b4150851b1012034c28b880f07de14140b2880d00d608343d8829119861e74135821b006d05ee07c825482cb010c397802d0542146c40480d30a2e203c1f7850502ca1ec4196829104421b840bd803704ba09ac0f7879c806f158409a85330cf61a1c2cf8d590246068402c818f006d05ee2b08135047208f43ce874f04d614cc33d86870b3e356409181a5035601643c28db10ed5059628b880f0ac20a8409a82131b6a083411884c70d02065c10c82330e9e1e743c286e104d60a540d282f5078904de196811f9b7e1b82062c2131b6a1374340804f901a12ac3ce40438e5e00b4150851b1012034c28b880f009e03143d884a70086047a069c0cf01a6095413b8706823f0a441f78505024216842d1867d0c421774299852f07ae0ac404b8206818b00b4397804f0f62010c06281f30f39031654584a1139d013e28b880f0856084c6da84dd0d0220343ce84c109562b6a021c2910a36202428b82a10a0a2a8c0fc804303e61e7456d81e31529010e40783ef0486129c021879d04e60954067812103a616842e6867d18ca14cc297826f1991010e253880f0ac204d421581d704d61304299806b0cf61a1c2cf8d59024a06840c68059006f0b1c3a68784805b10ac0028429005a013c01b80c51022010c10987b103fe0804265880d00d6047c3ce84270a3e14741218899078e12ec1b78aa11932074a08fc2130f620804083c1ff023d010e02180c510220a6401b802d000a141405080c1017a08cc3cf81370f85040e3c784c90f15031601b804f008600b40628213021a03f408381650532133c0bd8103094e062428c84b70f661ebc1da836107da06cc3128383013236fc36741b38a0a34da0c4c213021a03f40b284cf02f6040c253806b085610a4282851d0f7203346b7873d0d9e1bec0c4858d044905ee267810d01fa01ac661879082cb084c08680fd00d610ac00284290f7607fc100811f0f4e226421384bb0a3a0dbc0d880c8823f047c5444107809e00b40628213021a03f401b842b0852147c21381070f761f340e687a6820f013c01680c50426043407e84290856149c0d8851f084e010c00284cf020612dc1b78dbf04261ebc3c8873d0d9e02641bf410380d613fa062c037009e010c016842b000a10a428280a1104e030405e82330f3e083c28f828705760afc0628539030a040c0838165084e04dc3c94165820e04d409b877b0ec2068c1338d4f0c161a4c11185a70e8a361400b86aa826f091c09085a70d261542083c1070f99040e0b281370992040c3e641378f92058c3c540c5809e00b400280bd09f6030438481c7046610a4215879f0a4e06c401b83db00c60e5406281e103c62922062cb7313f5018e42f84f903c2217a01bc04f008604d40168005006e018c1ca80c5104e030405e81f704661e7c10782bb057e04dc0bd87090366))))) (q (q (q (ReplayFast.packedGroup 6 0x7020dac04d045a1c54127802d0a0a07144d3821900d608f411b87350d7e035c2b1813904ce357467081b50383101c39d410d845a0364127805d009a01843b381c10fea070c4d3806b021a01ac3fb80050036005c0af87d301761b6c21b80a315ad0436211874b089a051c0868bc88387093c0e286e90e96035c0a3813d1685070611680050846072424b89a700d6057c228874b0032051c05d81eb0db506fe0df872080bb017406441bf80c21efa0ddc1f301ad0326016842b08520ff473c405d800610a40ea805d06460324116802d0722098c001807708460bc40c48245049e06fc13c854704aa0af415f889901ae06ec12d8086837f2dc40f68b7a8377078c00a8c2481af1ddc3cc80610e390176001822d00ee013421480d704c6151c2418dd700ae3a0c02e40d7809a000c21482c304f209dc24280570076021c01c4053819a014a064c0c904f2098a064c02d048608b40268255057a0afc44c800300ee0e4400284290226032419183fd1a0e373c3e880d7049e006405d80538126014a06bc9871ba626dc31e89bc8193000c03b8057010e017612780391201014e5158a1713b633f44b7404d845a00b41c8842b000a000c21481c300ba013402480d7080a0ff420382630a4e03e423d828300a6095466681bb057a0a7466980190036098400280bb000601dc214831d071e0e342d485ad0412062411280c901b206160ff82011545036638f87ad00c21de206bc1c300ba01340e082db037e08ec06b8e45004a0b0411b818504d203641c7426981ae00940df8e45046208ec016842b000a108c20284070fa20bc427283b281af070c02e8049009a06fc11d8081045a00b42158005000610a42118697080a0ff42038263063a149c07c847b0506333406b84e518722f245fe89c1165e314422f8b3d191d08ee016806b0a0239140e3c3af019906fe0e1805d009a0b6c024802d085610a421181bf089e112c00b83fd080e098c293842700a614e41c7825e837f11ec13141899af6304c3c040d783121baa02ec02d080a017421a8263050611ec116800300e60664127899f1352035c0e381850cce0b140df8d83041e271c0ff86a9046a1ed206bc22d000601cc0cc824f04c611ec4d4899500ba10d40e1803508ce14e44e281e303e603a202ec263050608b4016842b000a000c211805d037e05841188185057a01ac11e8539080a02ec0398db1049e035c0c7c40709c9035e1c880c9938226544cf89c512fa16bc4e3405d84c611ec01680d700ba0af40e385390a06334c202822d005a000c0398199019208ea02ec59104c611ec06b81b7038608b400f8269006a00b4215842907fa149c73280cf1a6a01740c785790b3e09ac3c0872900b62e22135c00300e2032202ec00300e21a9402e86b0831f063c1aa835d0fe90176354814700ba267a134c407005906de202802c836b353c2a6873509961c7a06bc263050611ec0e180350d42035c0db82690309035e3a9835d036a08b438885050e7e016c03d857919c2167c13585170a2a1d143a880d7171109ae6a7875884d3098c23d822d0e22070c01a802d0006119c134873f0332101403942698ea61a8402d8d908477357c202823a8387070c0c3847d04c700b4215842904bb0ff42eb41c3885610a412e847b03861a64239426185be097e049820684bb061c116802d08560014001842908fe0a0c0c182bf07fa101c2938255127e03e2129c647049f017439486b100b61e02122c987138a26dc6ea89948193017406489c084771e640868611171508e64828b64845b102401641ed88be2d3a074c6a70baa1e8201dc187120200ec074893a812707b404986f8844f1d740b18792840f336c51d416583fa0592031c0630fee12b411040639af6018c110837d03c6280a049c1ed01261b3205fc4c3017d077609b8024805b0774016842b000a000c2148423081a100c207820701d60c841b9851d04860a7c13c825501ca04b4094820d09d2089407e84ff084e12dc29c81d71b7e07b4058c0f3142e25bc51581ff016108965e8882d188508865378c05042f07845c840d98856036205fc005017e108c21584e7042e088437386cd0dbe1b3c25681ed0831088611087b70f221ebc256809914e508860538aa508ee176404986f8842f001405f880d0f621ff43ce84ad0e46106210acd31022d0776160802d03ba2f74103c42b0852100c207852683db1c8c0f686de83bb0774035802d0856108c20781fb825207e6271821283bb01ac016842b0846139c20781d981fa2e4c0088a7083af1e743c88037008507561ef832083a3197442e86bd1251071e15d8e18807724cc0bb8958807300e401d8764837710a4726410d8fee10e43fa40fd821a03f4406410d821a204426587b083670a9472341898312205c21d87da831310e421e87d8807700e401d86f4807306cc01c818883671a6c01e870083631aa40e686aa834f0d343fa87b50f8e1e840e68d7a834b1d4c3a187450e821594144418980761aba0b6c16d03110656187876c807700ec02086a2831f01fc0da81a70f1106263b784690ee505965f3839717f1055e3bc80a90e31017602e871900be1a7202ec06100ba1a9209bc06b088e055a064c99f02a62652062c74301521c42021c0c900862edc1cb8bc480870e641cd8bb2806f07fc1028632805b001402180c1006e) (q (ReplayFast.packedGroup 6 0xa540e787c4852b08441268b048523006c0fa87cb0fba0b8c134428f8f7e1fec28487f880eb2d9c03a8bde8517006c0554283879a0f4c58340758422006c0fa800505060f1c1f583fd0eaa39fc19281f3051227dc5a680ab16ae002c3df8793125211541a08075131e0cd46a84289802228aa141c211003607d4192828300221a7c57242838422006c0fa869f13cd084600d821116b509fe13f8249048e2cc213fcc03049a2c220dfc1bf146509f6271863b09d109c612581d284df022c65a426587b20c7c132800106e509b673889bc84d710cc25186d709c5099e135834504cd09ae1d0841f1c7d049e1ed812684d309a4123824d17d109a658182491645042e1c3849f06d9035613883ef01aa367c30a810a84cf0f6418c426587fa101418c42638b3a0422130c4d507521084075403f881e00fa12acbe1049a09245804251849233f20f3c1e709f109162fc861d108908f60a18c8084770eb441d40b782a602da11bc45d03fe34aa117c1e3038108b614e8668844f00bc03b421d89da134a10dc9f50016249a10cc7e71715085e70f895c8423004451841ed8022282a0f5c01114210756204840d01d5073e0e78bfb07a62faa0e7c3cf07a22fc20e1c01113b107060bb8314837f00445ae41bb802228f2026c1fd009906de1918522836b004451f40c9880203220d7c445004d06b666a8305080a0bc20d5c6d709d1062613283a282e70d340c440d382e6034a0cac3c10d9506461be8670831f116c6cd418d868e08420b9c0a11c49059e1ba8172826b11640b340e185320492064c49b085d01fe0c784e680c7022405e4053848e073a026c201176100fe20484e8805b07844ca401b807e013400d8cd900a606dc03f8059045a03240318853049d006e029801b007e00b4001842908460ff46e7840704c6212c209849300bb05c418484b708a1014e0db807f00b2017400d803f009a08b40168003085214141fe840704c603246e7884b0486066439f875b0e321e043c4824f0f1e15b41a98d4f0d22197c2da848b091a1df4236843508721dfc3c58bc7003201ac28084df0c8a109c2f9805280ff00b4202805d007e0134116802d00060ff420380c9109601fc03b80c7853a047203fc19903561d6a031c29d1b590176001822d031606dc03b805d007e01340168429132a0ff420382631b9e212c03189b7138605dc3b381950ec9018e294803f1096000c116818b00ee0c8c079899501c2270a02ec059007e013401680030852064c20283fd080e373c4258bbb00fe2f2c1d580970449006e01f804d045a00b40018429084614140a7805d031610141fe8407019201dc6e7884b0486018c127801b05e201fe03d819317962eec5da817706821d9a031c0f3182626544e1899f117605dc0c8818d02d21dd42dd80c71be901760168003085201741ef8dce80bb08b402e8719009a1d6c01f802d0a0a10141fe84070f02212c3c782991ca21e240d783530aa21a442b8865f091a10d40318d6308da1dfa031c06304c600fc2a5803500fe1a940e2804b02c20af409a41ab932a05dc4e1405d837201740cb419d802224aa0b9c1730e3612a43d1417b853a06720b9c4af0e35057e3af813d0f2104d6116802d000a000c0bd406384c609e4064403f84c6057c16282bd032e00fc160802d026a0f0c026822d000610a42a381730356120c24b840500ee0c742d68657071e1f4432380d700c61e0c39580610fdd06ae0cb822d005a0014001840500ee021c025817b87fa05ec064417382be00fc1198231003d057e016803f02e60afc0af8db482e705cc01f82c7053603220d1c1e5042d05ce01f802d057608340afc3af041d04d6016842b08521ba411787090d0207c4270827f0a3d00fe0168405007d043600280bb0e3a1e443cd86cd01460dea03dc193168500fe116803f023a017614e80c8807f0134116800300ee0174067810d026a00fc3ad87190f021de4352829106aa06b409185a50ae201ec0ba8994807f043402e8df3045a013401f8243000601dc0dd8994807f000c03b89950346271400280f702be089c0d585f5017625f40b980a3007d06ae13e8e68826b04d4064415f8ebe058c3d44135800608b403b805d1be60434067824304a206ac10c806b036a04d4734899502be06ee4e28173800601dc6098dd31911057e001822d00ee2654026875b0e321de40af878b0d92158c0b98674836b000c1168077021a26540d5806b021a0174001822d00ee01340d1875b0e321de40af878b0a6e099c2b1823d0cea1b220d1c8d7182504d6001822d00ee01343bb871d0f221d743d18995026a0a440d185631712167c0b98d5c8357043402e80cf000608b403b804d1132269c0e281c9035606d44e2899503c61e4442d8740836b1d6c38c87790eee1cfc3c481350522086c13387390b3e048a0d5c98f182614dc3bb410d80ba000c1168077009a03640868c130e320a44064815f037e06ac44c80d7043606d20d5c003045a01dc6098719052208640da410d845a036408681cd0375043611680d900ba013408687190ef60a440af81bf036a086410d889901ad057e026875b034206ac0d789a70e7e1e240af8496837f1d6c13381ba836b08b438c8135005a141430584070f1d043611680d900ba01340168505051e06fc0868715034606d43888147043a23a45a181730c16) (ReplayFast.packedGroup 6 0x1014204811d05461ea415e84070f9a0014001888505320ff43e284291b9e00dc02c8075016a2be434981fd0b4e0382089c18b006e1024001840500ed044600d8c4318aa0f4c59a40ed940a2a52064c0050006032407640d5865a027437040c98f86029444240378332047c064803700ea006c09981510222044c00d80ab061a000c21483ff063e0a0c3c3875b1ac216ac3c686f7001a03520a8c01b03ea1dec0c98afa826703244c3411f8192261c0cc801b03ea05443bd8037032602f408141138492064c4c5411180ea006c71340c980ea091c01b801b03ea000c214840507fe103405e87c30f8a110c37e80c9063e06643bd826d06c21f041c583310221032600d81f500ea091c01b83ff0f8a02f420584050856108c08180c90d3e0f444da8e3d1c2a36cc61b40c9806e02f408180050006006c0fa8075048e103444283ff0f8a101410880c103ee38544dd83cf162102f621580051ae500de0a8803680c304dc699830b004500de00d81f50f7e00dc0018429064206643bd83fd0f86108c07583c700ea00141ec840108061f344428061136606f44de80a1072a01e201bc199017a006c1fe83eb000a000c0fa8037110a1efc03a877b00c226544538c89002a271473f89ae817b006c0fa8005000600dc4428199039d02d600d81f50f8a01d421580050aa2154c28384c703fe132c3e58af70f9217ac1b84037803607d43df80750856108c1188103016a075420481330f860a943d4803f03fa00dc37940b5803607d420187c5017a08c420787cd0f7e10ac21180b5016603ac3e184e90f52011426781130192397c627411393120d0459340c98d3e0f4461b40bd803607d40028003019202f40cc8151110a1dec20187c515f2006c0fa8193023d02f608980c9000a046405e83fd033205440e7c01b03ea1efc3bd8061023f261c4db869f1391044e064801b03ea001400181f10462073c07687bf110a044c3e283fd0f8602940cc811f0ef5044e00d81f50f7e00140018231110a044c1e3825f003607d43df8005000608c4442877b00c2261c34f89b684bf1efc3bd806100362722089c3c7000a000c00d81f5046222143a6825f0f52028c0898075000a29fc06989750682369453e41138886044c37e41cf83e203240e7827f0516097c03a801b048e0924594898b15fe07f43d683410eaa09a2145c27f078e08c403a801b000a091c1248b2913162bfc0fe819301b21e041098da5068209a20e7c1cf04ff01d412cc01b04922b7a0e7c1f1003609643aa83fd039e09a2027c04f0f09073e0f88231019201d400d824704922ca44c58aff03260d040e7878104bf36d4243425983e208c403a87f30dc61cc405187b31b6a121c3c38061048e261a118c42b000a100c204837283e303240f8840902660a9415481510206006c0fa8005000603b43e187a90ef6029c0c9897c83e3040c00d83eb00ea07d4002800302a21f1444281f104220f4c1e88ac304a226d2108c211079e26fc08d8ad4842326ec08d8aca83e3006c0fa83eb0f8a040c03a81f1150e33f44c541f183e226141288a8083e30f3453f8cfd1305054603a801b048e092436080aa8207006c1f5807503ea2bdc3e282471c4d032603a801b03ea10ac00280030852108c19081031bb2100420180eb017a0324274815100861f0c3d8824701a5054606480030852040c6ec80050642100c05e8075039e0842064c151000610a40818dd9000a0c8420180bd084603ac20083c7063a01d421582131b6a138c243806b041a0aec0de824f1d16021c198830b019207c2108c423000610a46ec80eb06420f1c0cc8075003607d40de8adf0492064c3bd4151800610a40818dd9000a0c8420180bd084603ac20083c7063a01d42158025004207140438331009606640de8211046213a406c81cf02a108c60028403017a084c1188e45041a032415d81f1871207c412f421180ea006c5e98afb176a2f0455182490e59073e19681fd013a215a0dec01b136627244de897d133e092464d41038852000c1ec832080eb01d460980750316073c068c003109902663e080990f2501d60e783ff003607d40688075000610a418e810302eb2d9c5ef410386620cbc0c38761020615dc5a9410382ee05d44a040d1839e08442158423052a0a5c1598403020603442718827042603f415840d1800601d4214831d084603ac108801b00d603440de828b04fe009c23c85410a8a34e427982bb041e096213fc42301d6006c0fa827f051d0a2e222830b065e126213fc01b04d209fc2848291101d09fe40882e30fbd03460e7800300ea10a418e840307b2108c0758211003610ac0cc811d00e60aec1518e8b107e13a412c848104fe0344284881b08d61dd2068c0050182203c3dc870d0e6e010c01b80d11619096603581cf0422001421385eb0e0a024c12c410380360acc001807508520c7414a828b04221e3c081850d0a121e346b084270eb61ddc09e8cbb17410ace1ff81ce82070a5c3c28295042210ac21184e302060ac61268b0c852f0ff40e742958802073e00d81f5039e1f1414580750852000c18f821105061db46b088130a1239ec40a41cf80ea073c1088b0b07a22fd2141c01b02ea05dc285833304fd073e2158005000610a46e7837280eb01d421580051ae608440e7828300ea0cf422e8c72839f006c1f581f5160a))) (q (ReplayFast.packedGroup 6 0xdd4066805f01ee040408b83c707fa08ec1ee80c107160a8c12d8077003205cc12788a7139226f4124851080bf0af402e80cd06ea006c15d8545057e007401b8005000608b414d807701820e441d283fd075a0e2c07c811704b60bdc00c824f137a283c4d9405d80360aec2a1842b10c9009e013806b0222140421380e3096e038400d854501de04940d78037000a000c211805d00be007c074807d057e04c408a8093020501f601b801b000a000c12b82c700fa03da074c037003600140018403025e095c16380ff00fb021408b405f80d61404183843501de04943e88467003a00dc00d8019024203a42048e7d025204bc12b82c70332069c0d081730912089433186650cbe075c2be85b9036204ec1ae807d034a088c0ac81ff0b16017c3bc40e9824210d4092806b003a006c21480e9067204c434182bf02e6093c12b820f034e08d40d886a681d304840928035086a119c00e819902e6093c074411181c612dc070801b0a8a009c07781250fa206bc035801d006e13d427980af06160c8c23e833502220064090819903960b1c097824f139226f40c789b68223007401b801b000a000c00f81170dba021c15f82571ce903be035801d006e006c002800301de11240b084f506160afc057833504ae045c73a4027803603842a280e3096e01ac00e803719da044409984f3004e051c00b8161024206e46df812904a5051e0928ced0852051c19c849d0905051e0358037000a36fc09483af00460214060820b058d04ce08880e3096e33b4211801d05e2006c0708545084e01ac01b82410266008c22781c908f60b1c09781471d06045c36e4147824a1f44211801d05e2006c735819902e6089409e899f1a2a272209ec01d01ae04f40f085370326285a09ec01b16f601ec5b88b9509ee2e0a099c241086a0494233806b003a00dc00b813702ba0484163812f0332093c0b98131006a03a6074802d805a25ba098c429030635c2092c01d006e000c21483e08223006c07085450222045c01081dd0229048600e80370006047e0968072822b10a4025804909050446071806b022213cc7224111884e038c25b8093000a0384035803700061404012815d058e04bc081c0f907fa00dc031821301aa276a070c037000a000c07040e3806e006c00280030a86038614282791ce901e60948062803b101403c80e104ee007201ec6a70eba00f43cb4075830e01d423a401d803a00dc002800302520ffc07c40e1803a00dc00d8005025201e406080d18536095a04ec167013a1e6a05ec2bf0586095a055c01b04e6095a04ec1670e3612ac40140718036302c1248c56803b00740228078803b1014215842301a2038400e80ab080a006c00183ff081a02f403c831b01c60e6404e8157003201c413640e38816101407080fd00d6140405e801d159e11c41ca8abe81c301e405a80e0817f00dc00d842b01ea03942ba80be81c3101420680d51045016e0b28042803b101400e840b1021007620287b100360ffc00e874f00b6103403c831b0f0a051c55182011741016e0558405003a1d3c1ff842b0846152427487b10036000c07080e300f2103418d872f00321e1435a8071028e016c4d140e1901200dc00d8005000603fc2ba85b70f3a09d413c876b101e04f42838b96803b0ffc21580ab080a108c2a484e901c203bc07e801d01c503be0358e2e81c7202421584230a9213a43d8801b01c61f0c2878c0d17ae07f457140e38f620a4c01b80cf01ca0354397882b0241038601b80050006103407c40d3842636fc27140ab815601e405ac041019902ae03c8037000a000c1ff840d01f209dc10a8405081a0ffc0018037000a03e42118021004a0bcc2b4804b10c502a60778aa480f300dc002800307fe103408040758852120c0b68cbc808b1494020c01b057a0b0412b4037803600dc05586c700e900de07080450082006c0fa80b50f8600dc03a842b000a02a43d480e30f9a133c03c840302620dcc3e280d315c60f445694079803607d405a87c3008a02a43d4803701c2038c3e684cf0f7e010400280030182221403c8e4918cd038e00d8003081e1574155807681c3011405a80370856000c21180a909d2103c2ad811d00ed02a601b81130262047a022c0b50856108c02280a901a3102c27440a9803607d402287a9008202d43e18037000a102c3e684cf0692103405e8103018203ba022c40d0082006c0fa80b5006e01640028003110a011420587cd053203842d38693015203260028c590425011600d81f5016a1f0c0028003110a010401b805908560a1c15381250f9a169c34980c907fe0dcc3e2803700360d241a5804502220e542a88b2b07a630d2064c7cd0153131c2a94041803607d405a87c3006e01d421580050006028405481fd0f5236d4068811f0192044c119833d07fe0bfc10687c505760a8c574834b00e201140408397030604544ab8c350ec21bf402080e2823f084c2158423081e0a94271806b0419044e001811f00ed034600d81f500ea02a40fe87a9006e000c21481130642100c068811f85460472089c349006d02a6050801b03ea02d43e180370152001421482cd0856000c211834906420f64201840101a2010c08e82a309d102a600d81f5016a1f0c01b842b000a000c08182ff06e6100c0688885023a02a415187a8816b006c0fa81130ef6) (q (ReplayFast.packedGroup 6 0xa6c01f404580e60094021806b003e0084043801d084603ac09b842902f605841218027006e006c21580050006095c0558d6d04ee120402b804501ea0c841b9817300da017c27981290366024c0c280b103ae1b3c04886fa808b108c01b801b08560014001806301f2011420080d509d22b7456f8aa3156208dc4be4025803602f200fc01f004901ee00e8037025a031c113403f80e60074150829f053a01f4208401f80860494039806b004e007401b801b085600140018423003e01ec280850309ea01e401f830b00fe026c15d82bf05420a6c14e808702e613a424b83fd01f2012408a81ef027a028e4e18995139200b40e0409b803610ac001825701560b0c13b8275098a021c16c805680ff010c035807b0a0200fc039801d00fe00da03dc073003a00dc32b830900f604b403fc227010620da03dc043088a0494039804f00d6007400d807b04ae0a7c14d829d0be605cc0f780e3030a0894279807900be0884086407d824a05cc2f9801d006e10ac21183c707fa0f740de84e901aa0364318822480f7009c0018429058609dc13a8087090221b2039c04300d6009c00e8037000a000c214842300e60c84080807d025e04b42078409007e0834075850100fe0094222807a80ff010c039806b000a00dc0018101007e1404096812f01fe11240ae8021058e043c043407d800a00dc00180730252040203dc01d033205cc11281850d9e1ee43dd87a90e861ed43bc8139045206a40c440738806000c039804307fa00dc031806b041a035400280f70846009c215812508020f7427484ff015201ec5e184c480f700dc031804300d60834215842309d2007408e80eb000601dc0b980d50976075c08380e280e700dc001800501ee007415d807b00e6020408b407b88020ff400e842301d6066415f82bb0006001401b80f7009e010c035801d08520ab403d824f1d1a021c02581ef063a035c0b9822107fa018c1ee8213027a13cc11f407b93520ab414383c7006e033c00d80050006267c4e489b3049222143e681230b4e1a4c2a984c71952084c4de806306d61f42027c043094e017c027403f806e10ac211803e80f300dc0028846807f04a4097820d007d013e02784a70086009c01b80cf00361f440f9807d0f4a1b343cd83c107e601fc5328a13144a14ac296824914ba1e4c03c80990df204242ca862b013601ec10f81fd0329026e03583c3008a1e7c3ce80a1098e0e7204cc1f3006e006c072827701a2043203cc1f30f4a1e6c1f98037019e0b4403c838104c61be203fc4a703e6009c3d2879b003a000c1bc80990a5601fc5148a1f19f6117416f8a230646366a03fc4a703e61e6c1bc807f013301ac00d8a3f02e2140a03fcdc70036282442189f680fb1f44027802700fa280c253801b0fa2217c0f185e7143e117416f8323024a366c511407d894e217c1bc8805002a006c504845d1946006c504801d000610a419087ff079a27f2027c4a7008607cc02f804f0dbe02543cd407980d610a467682df1b2a140c2228480809f010c253805f0fa2009c0f9804f00f60df40f380430fa201ac27f86cd008610ac21185f300f20ff420084e880f3131c00e879900d600dc00d8005000601e420483cb02021c743d3831b0146030a03cc79d014e2b3a027c4a7008600dc1e18079009d01ee3c887b9095e1eba02fc06b000a017c1c6820909fd013e25381f3008601ac00e80370856001400184230786011410680eb05760a9415180f7020201dc08b805f00fa0dbc03d8173182632ac027837b0f0501ee25381f303ca1c743ce86cd014a096202fc03707ba0e32021c05f008601ec109842b0846102420784e280f703a402f404380be00dc094805f0806010a038c79d095601c2021c05f00f600dc2158423025e103c03f80ab008501ee02f80270856001421184c1081e102403f837301fa010c1c680be80930a04024841480bf009c00e8037003610ac00280030846017c07c81010636010413b80771786095c26082a10536139405d8093003a000c03b80e11826038c04d81ff01ae166c03d405f87fa017a03ec0990da1017e200807c8087084c002803700060404214801d0642102407e80430151017601b8005000639d2013c05d004e103c200805e81d304a401b4027820600dc0948111004e040c20480fd084610ac27288230222009c081840901fa108c21584e500ba03a4021c037003610ac0028125080604b41b9804302de173c5f782511891010e00e842301d6006c0218ba517ae09243e1413195822edc0fe8be68223040c01380370856108c20481fa8207006c0018005006e017407480f7050a150c69c805f004e10ac21183fd07ba138c03e80c9018203f403484c3127e0e2c12d80190242024a074c01b0db1017e01b801b000a000c07c8101050a095a02ec02700ba017c07780e88137026c100897c80fb00dc215842300c6138c109807c81df00dc002800308020a8408040e9857e0af415d803708560014001842301d20a6c08083fd00c607e2074c01d006e10ac0028003084617cc03f807d07fa040411681ef00ee024c0708c13030a038e00e800300ee1e4406c802c81c31e3c3c584cb0ef1024e092801d044901f6211842b00fe17cc09280d501fa02a202fc12f006d017601b812f00360aec2a282bd004e14a400e8037000a000c211812500ba) (ReplayFast.packedGroup 6 0x324069c45f00d7064c03540c9981e034c4a340bb8fce2592049c093148101c6008896100ea02a40278df100220034511890b08be00ac0498a2100e2032405d407188be1d5c1728071145101e6164807881ab0b2400440d38056024a068c9d51482293c51a8c91003e2952064c2e50b6102a603a80a9002202cc51540a5814a299a063c90f1b4e28d2062c01714a1030e4ad89611bd225aa05fc01112cd02f64b8896b1922256a05dc149144d015622b8054816b25b4012895a8167117c1238056816316c42e18cef027e332a035c06b197502ae03a80a98022294a053c0111bc9029622b864a8147117c18384310cdd02763f387571299026e3f38c2a813334a404882dc81270b2c004409186ea06da042cdc902fd01e6044800880eb021403a807900f5021603c842480f701ec499407f86ea05c203ec8ff0016257203dc00b140501e6036807300eb119419883df1b5101ce00a8011147501c60c985c3026901b60068011122901ae09f8d3e80d311941ef883c80cf00546fd401782ee005a031c00d1c01018619a84fc80bf092402b405d840238ca02dc25500af193c2b5823d02d10146028892080ab32841ba8c7b05bd01460218986809f2bb400889f08007000c362404b80063482024c0031ccd01160018dbc8087000c63640418006348a01fc00311bd00f6001868a8077000c68440398006190a01bc0030bd100260018008805b000c216401d87420072013c45f1a8d00961cb8335151d008621983050041008e219802187560bca00fc38705b9007641d810a80370d2c178401788b234fa002cde10041000e01b80050046005c00181290181000e00f801b081e3874001401b8046108c2158017003e36fc27381d8803307fc0fe8ac8800700dc00d8005000603bc2008d00802f008c00f842b084601040698003000a007c059803700320a6c07b8233057607bc00e803f00820664211802301d604940b9841107ba00ec1278049002d006600e803f00820664211802301d6007c0928173006e02cc20883dd0466009c21580050006083c271802501ee00b401c8bc3098a09f400c8045049e005e00b813c807700fc6a58994807300b40018005003e02cc01b802501ee108c011842b008208cc10784e3003a00fc0cc80eb024a05cc21480270036365413d8e8d05be13141278061132a11fc021402d8006001400f80b3006e009407b8423004610ac0208233041e138c00e803f033203ac092817308220f74214802700360e34279802d1b2a3a340cd847f049e028a016c01f006e00740118041016610441ee838b0006001401280f7007e066421180eb024a05cc00d802d0586045c0428055049e0cd4051402d8846008c2158041003e08cc10784e3006e0074059841107ba0e3425d84f30006001401280f7007e0664075812502e610a401382c702c2125c0878481010e00ec19d813d005a00f2012c423004610ac020801f0466083c271801d007e0664075812502e600dc059841107ba0f1c00d8243004a33cc340825704ea00e41ba838d09e6058409e802d194e26f201cc423004610ac02084e3003a00fc0cc80eb003e04940b98037016610441ee8027098a09f40b880190072005c09e8045803a108c01f802301d626540c08795136500e60928027000610a4699805109020ce401c80748033007401f81990846008c075801f024a05cc0598429004e006c22280190902093c4ca80439392271411789c28083007c1198037000a000c153820d0166100408080f9004a33ca011c0430082011400f802300960ebc6dd4041807e108c00e804305e2007c1fe84090036001401b800302020c6c0928045049e26540b980f904ee01040668117074a0e2c12d802d139207044e1404b803a0ff4204801b000a00dc001810106360114127804a808b007c092803f07fa102400d8005006e000c080831b003a108c02182f102e6010407c827703de00940438049002e161406683af074a0e2c09e804a8087007c1fe84090036001401b800302020c6c00e80430032093a021c01f008a0ff42048005006e000c08083a50086010407c827703de009c215804b071a0e2c26083090481012e0028037003e102400183fd0202010407c827703de00fc013842b098a13ec04e89c4808b007c00280370812000c1fe80b50201010e0028037003e102400183fd020201040e3403f803a00dc00d8005000600fc20483fd044e0c6c080403f803e00fc00c8120807f007c00e8037000a000c03d803f025a040411384010086209c6df4043803a10ac211811309d100fe03d801f006e10ac211803f09ce138c11982a7041a1004681403f803a00dc0018043007e04ac03b403f80860a8c155803e808701ec00f8043007e08cc73e80c8807f03f401f4043806e0014001840f0802040201fc027006e352401f807b003e010c3e18069101a10ac2608070808700dc6a4807b003a108c075801f000a000c092805d025a0484054804900d2040400b83dd018a016c0af85c6807f007421180eb0ff2203c3ee87b9103a0b8c2668130803f01cc03d804300d6007c039802502c21124010801d0cae013c01b8005000610a40bd803f07fa021c190840902e603e413b804b19e607bc2d685f301c60614112807909e6019c1108098807f007c021806b00e600940b08449008a007421180eb00e6)))) (q (q (ReplayFast.packedGroup 6 0x3c02882471cae324a028ce3100a1027657d8bbb048e2102018c02d00620d1c1f288f28137026c20f802d07b220f204dc02d0742396203ec45f00dd0126024806c80df1174622402d80de026403e802d16f501f6037807d01330e84182876880fb1f9c03e806f005a05f416882e100220344511407d80fa01bc04c82670662086a04cc07d005a2cfa03ec06f00fa099c1988095801a24ea043c45d00bd01f601681ea80e7004452c406f80e61092032c1e1142100e672e8c26805b00b4032806c805b00e4016830d028a0e9c21984a519aa02640758cd107b6049c205809b071e027425b814d199a09dc13a8848807300e401fca2b00222d5201cc02d007200fc0be806f00222a52037c9cb000e273201fc039007e01960be8305000a05f4026c087058a071406685a8807f00b401c817d0426129400f803f03e60134027806503fa08040ad8011168d0196032845f00de001c052406f92be00444c640658236223c032800701510196032801103ca2d12032c9f503c6286201cc03916ce2f7c01cc0391c0a00e4195404d881e07542018cc7199d00e601f802d009e180400389910072004c71e8a06807338f4059402d859600e421983a7094603c404c80eb005a0cf4229808d0946013c0268b4b013e01760da8b6a809b00540098b67013e282201cc04d02fa191c026817d00ba01b401c804f08be05d40c982470ace05ac0fb85c304de164c08c80df00ca0f1c19e826080db06747028df9121901760be8600809b013402e8979130225fc68a897680bb0134036801f0fce0174037803f009e117c03e898f1336265c641895c80fb004405e896080df1f9c00f807d002202f46fe405d934a268c4c6899d1342116c02e406d809a26440268db880cf003c484404d809a01bc033806d153208dc54b406d861a2b140088d5b13bd019e5028a88809b01340338b5500ce392c035406780da09445ca404d974201345a4807b01622d1a026c04d0022019c53b830d001a004448d830504b630fc04a4067802200340338bd101630804058803f009d019e22d8919003e1f9c16e8375122e07442588912809b01340338e4f16d5019e11c803f009e02c41008b92809b00540088a3f002a019c01f804f009a02c608d824b016102ce0dd8b6881630f4c6f740ab85da049a023c2cb060a34a43208009008e32b2054c1a31405029610b8996813f0f4c33b824b0c1231f433c8512813b10cc0d5409b874e09aa04cc4a30e8d025e23084fc812b080468b81e1143901c60ff8d1718fe08746a381df03b60a340aa860a80c3046c1a082b480ab001c03a8b7b000e280c66d800716ca009c038800700c207fc02a804f01122a541cc803480c301840038021172501c60308cdb000e27fc5b0800b125e00846948b87066a025c5c04061800e280c003802b004e01c42128de700ab0f3c02a843500f62e340308b9103460df46e640718056009c0038a0303fa001c01a839716e100d604f8d1306ca0254657402b800e2e0a013c00716a9005e22f8098800f01d40038011006a293c01a8011001a0a240138007002e0c9c167802b064e00440068015011a0e4c51c891303fa354419a80a4806b01d400b8007004e0a2400a800d002201c401a801500222934252808b1c12034451a8c911bd229542d883870bf60f6c175407180e20a22015c0431225009e01582890156001c0fe866b02a6009a015c02b013601c4055402b813602ac01580070166070a04dc0ab005637c40088ded0123117c26b406188c20182015c02b013a026c00b80b30121027604d800700ea029c330807182a601c204dc0171be20b240218dfc8123013c012c02f01a9001e0488011001a0a240558025002e117c059804f000e07f43254007800e0004481808106120112048c011002a0a2405580250166013c04489d100db07f422f864a80370c1c00d4025802e009401780d500e50096008800d002a009403a804f002e01b416784a501220abc1c380350086245c6ea890a8123005c00a800d0022009403682cf00862432036c011001a0cfc16480431221006e218801a804b013c01580b3004900ae008800d002a01d401a8016804b01d40278017002a0034012845f005637c201aca35006e243a015c171012216b2012cbd9006e24f200bc0750152013c0158017004a02fc044845f002232740614025802e01d4054804f005602240468015001a004447e896912b6259c4b180bb02e20e5c05a83751c21005e03a80a9009e00ac046806d004a00540088017146e036451240178112026c0698011002a00d400b80c70189009603680750152013c015808d002a00440128a3713d61f9c2d6875714860c8c3728a5c804b022404d87e701a6005e0088a41002e009204dc011002a0272015c011005625ba038c45f00ae32ec6868d47039a058c64580e6805701c403a80a9009e026c06480d7005602c406cc2c90022034c0208a4d149e27541f3838719222952058c011001a02c448740d7819201d4054804f005601ac22f845901260b240088041004b294401289d4812700344a8402b802201d4054804f0126034c015409380220034069890e805700ac049409b802201d404d80c914a602c60c9845f05ca02c2064c011002a01d404ec06b08be28d204dc00d00ea0324035845f08b2027404d40c9801a005403a80a9009e) (q (ReplayFast.packedGroup 6 0xf3c01d80550c02050c004400b803600ec0f680168003005c00d803b0016067c0008cab08ca0dd400c8a0b005e2e9a00cc0ed003600ec00b819f0032022400e400b802e006c01d860100760064026800b173e28540f0803c801700ec630800b141500be12683d106ce041430e89370b1e3194198802e8017002c49b4017802e006a01dc03b002e00fc1238056807703b4044806113c6001c01d89f28037336c0df806900ce00fc00d8091148101a6033803f003607a44fd801918c2291a00dc01b0051019e076808915ce27a2032c01313d90186008801680bf012c138405d83c20142027c397009d00d655180331781006e00d80348013006c004405b8036355202cc01b00d5015e00d805680ab006c6f540518036345a027c01b0c9101360bb85808067006c019404b8036321a024c01b0c9d011e00d8d5a808b006c6a34043803632e2002c7e10009010600d841c807b006c1814025800e007a00dc01b004a01d4003845f16f5009603e8c53003e1174385802c8037180400d84591796117c5dd845d17a636dc19785ad0049006e22f8bbb08b22f2c22e8bd300360f945d6833300cd00ee043803e803b004450a8c6113c90016182801d0f560012018c1fd0061008e00e8022803f007c0078b82803f005c00f8b7080731f84001401f803e2dec21287e100f5007e00f8424804b02e41978025071a02ba000c00119fe0cc46c74035991a091c290400f801e00a2019c397083a19242fd80328013074c65385d106ea31dc004403386ea394c6764031872e00d2017c001049a165c6d180dc805b0034008891a8057005c5b64029802e2dc2013c011001a2462012c32f012d0076182801d0359008e01980790fc2001200ec41f0319005e212801716f6117c011801d011a022c5aa804f152a091c5a181fd00c2159c4ca818b005201ea00ec023002e2d545bd801d009e091c06a82b717222dec22f82c9140601ec6e880430b9a265463285c51685007601e801c8047005c5bd845f1706008c0128a95072e009c30d8aec804f00041cb8245151e181c03d83230622194c19e89950102047a012cb83002e2dec22f80230142135c6f340239706005c5bd845f0046135c5764023804a00764ca845f0ca9006e1978463094a099200bc01b16862d5403a801700ea2e541248c8d0c9e350c30f856b0b8a2654501800b12660cc46558037163e0dd46f38d811705006e5aa8a03034601d400b8d57172900660008d66802f11745ca400994d20c4a001c00317da005c00f8008802f000c0078bf4801305d4001c017003a003c01383050fce006c00c8b7716f2000c676802300aa382c1ba8b7d16fe09244374003801e2ddc1828017164a0b2c004802f1326064c6768021008e0dd45be8c9700062a4200cc01b004e0c1400b801d164a001c037802b0112008c00c866d005900ae165804b001a001c02f89548037007459f8027060a005c00e8b25005600c46768089003500c6165804b012500ae0078bb88037008c1ba8bbd0036390c54f4027803a009c66d8b5e804f029c00ec027003e0072013c01d004e0c141658017007200ec04480470007032c1d880890596000a013c01d004e005c01c8031001e1f9c22f802b008a07f432785b3008101165498acd016e25ea020c2fd0cda26fa018c2cb060a378c0178045010600c201cc00f1655009e00e8305004e33b416d83750646117c2e04031805e0d2c09682ef00ee0ff40cb82bb053a045c07d4003875a04a417780c107fe083c14d800301f5007e22f830505b633b41ba801e800b0c140268004803f0c8c2e0401d99b6180400e801f059601b422f804100ba092402b80511519007658a8017802e00745f6402d800e01ca00ec039003a005c0168021060a1f9c02c845300de310c07981ad084200c461c8049188101661828ced16f6001c1ba8ca107a201ca018c84f0a720974177401d8062005c00e40498322294a018c01716f6005c0188039000e01ba01cc017177500c666d8031002e2d7a018c015019e00c4003805a8063005400b8ba8805b005c0078c34802f00c400b802c806300b4182800f00620b6c1918d3d189900c60078030805b00e40168b6680732f7c016c02d05ae00b4051845f09a210cc11583cf05c23284631841d18e631d41f8858f194a0cf41a780db06d20e441da82ef05ee00e46468c7d11de2d8c61180111b92189a01ccb65076a32e462d8d0d0bee323463e801102a637a42208565010a189a018c02b178100b666d800f0651009e0078bc0803f2d940038bac801f00b4007817d01160122007c02d001e0d2c314401d9446004c5ec401b80ca2cfa007c00f003600b2007c02d007a007400782130132009c0fa801f00fa2e845588bfd180e2c2c6048c05040a13b41268d471152053c12085a8804f00740138ba0803b00b401e8039001e026400e807d00622b7462a805183fa19b2018c18500a100760078039000e00745c98099030a00c42828069164a23445978059166501a600385050406172c66f8e5516f62e4402c8b8a803b0e1c00e80ab19d900e6016803d17a22bec0c28247007200b403488411775003e0078174806307fc541866d048e2b7c64980311c71016622f8070807319b45e9400f805a00f401c809b005a01641658185013a003c03e80518cda324c1238b36801f001c1af8b650026) (ReplayFast.packedGroup 4 0x240f084248013002401f400b802e0004007835f014200d430040078016003c00080330fce001c31f400b8c02001e003800b040d005e01f800103fa005c0a58041029e00040078397007e07f42fd858305ce37fc056401798b6010a005c017000e00fc00081fd086a017466d821916b9001e00f803f0002002c03f87e70096000400c8007007e07f467340198002013c007400793f6001c5254017807e003c01880008027008c001400f807e004c0078017000207f400c801b00a6172c2e68c5b18ca052c09f8054803707f40a1814100aa16f40a540199c62004400f4017802618e4007401382f2297c000801303fa01745c140138c062d02005c1fd00b9002600081fd00a10006004800101da0224045800b00ca2c4a005c01700120004076808b0016383c52d8e0d000e078402f8c1c801700040098e068013002400080ed0116002c0154017800203b40458bc0801700440008e208013000c076800101161f840318b82800300040058b428003002c004800100720252005c0090002002c3f0801f002e011c0108026802f00040058009003e1f846fe400b80060002004c001007e000c0768cdb011201d412a8b650092174c0e981e11475000600d803b1c6a005c00d803b00022eec00580190b86002200ccc77194a16fc3004009848e))) (q (ReplayFast.packedGroup 2 0x1601286508003000401b4003804a25ca000c0010c02001c0028002800f002c5da80018002004400480288003001c01f800103fa0112004c00f06be000405080090026023a003c00f06be00040508009011e002c0038a0302a6004c5224009801200fc00081fd000e336c00b805b1471005e3788009807e) (q (ReplayFast.packedGroup 1 0x15c008824900b219440028003000228fa003c03f000e210c00f80050059001e00f803f000a001c0f080090492246a004c03f00ae007a003c00d003d) (ReplayFast.packedGroup 0 0xe00fc328801f002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22388 : (runProg 6 (evenMask 217) (s22388,get4 s22388 0) p22388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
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
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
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
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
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
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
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
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h68 h74 h82 h83 h85 h89 h110 h111 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22388 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4658,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1376,(R (R Z7210 u74 74) u82 82),Z1376,Z1376⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7724 u89 89),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3658⟩,⟨⟨(R u68 Z380 68),Z5203,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1559 96),Z7300,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2782 u114 114),Z3876⟩,⟨⟨Z670,(R (R Z6897 u55 55) u119 119),Z670,Z670⟩,⟨(R Z1844 u4 4),(R Z7434 u89 89),(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R (R Z3103 u108 108) u128 128),Z4154⟩,⟨⟨Z1141,Z7067,Z1141,Z1141⟩,⟨Z2158,(R Z7547 u82 82),Z2158,Z2158⟩,Z3427,Z4390⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4730,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u32 Z1420 32),(R (R Z7239 u74 74) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u113 Z2512 113),(R (R Z7755 u55 55) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3704⟩,⟨⟨Z512,Z5432,Z512,Z512⟩,⟨(R u96 Z1602 96),(R Z7325 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2930 113),Z3986⟩,⟨⟨(R Z747 u47 47),(R (R Z6942 u55 55) u119 119),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1923,Z7459,Z1923,Z1923⟩,Z3154,Z4210⟩,⟨⟨Z1201,(R Z7104 u83 83),Z1201,Z1201⟩,⟨(R u111 Z2226 111),(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3462,Z4454⟩⟩,⟨⟨⟨Z267,Z4912,Z267,Z267⟩,⟨(R u96 Z1458 96),(R Z7257 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7812 u55 55) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3763⟩,⟨⟨(R Z564 u67 67),(R (R Z6183 u74 74) u83 83),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1648 96),Z7368,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2994 u114 114),Z4056⟩,⟨⟨(R u2 Z897 2),(R Z6987 u89 89),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1990,(R (R Z7494 u82 82) u83 83),Z1990,Z1990⟩,(R (R Z3205 u110 110) u128 128),Z4262⟩,⟨⟨(R u96 Z1241 96),(R (R Z7159 u55 55) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2255 48),(R (R (R Z7614 u55 55) u83 83) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3522,Z4526⟩⟩,⟨⟨⟨Z320,Z5063,Z320,Z320⟩,⟨(R u32 Z1521 32),(R Z7275 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2712 113),Z3830⟩,⟨⟨Z645,(R Z6389 u82 82),Z645,Z645⟩,⟨Z1765,Z7395,Z1765,Z1765⟩,Z3044,Z4098⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R (R Z7042 u74 74) u89 89),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z2084,(R Z7524 u82 82),Z2084,Z2084⟩,(R u48 (R u32 Z3280 32) 48),Z4326⟩,⟨⟨Z1315,(R Z7187 u74 74),Z1315,Z1315⟩,⟨(R u111 Z2336 111),(R Z7696 u89 89),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3591,Z4590⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4674,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1385,(R (R Z7214 u74 74) u82 82),Z1385,Z1385⟩,⟨(R u112 (R u111 Z2434 111) 112),(R (R (R Z7729 u55 55) u89 89) u119 119),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3666⟩,⟨⟨(R u65 Z443 65),Z5225,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1573 32),(R (R Z7307 u82 82) u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2862 u55 55),Z3880⟩,⟨⟨Z694,(R (R Z6904 u74 74) u83 83),Z694,Z694⟩,⟨(R u68 Z1860 68),(R Z7439 u89 89),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3109,Z4170⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z7080,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7551 u82 82),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3434,Z4406⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4737,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1430 32),(R (R Z7243 u74 74) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u113 Z2517 113),Z7769,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3715⟩,⟨⟨Z531,Z5660,Z531,Z531⟩,⟨(R u96 Z1606 96),(R Z7344 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2958,Z4002⟩,⟨⟨(R u111 Z763 111),(R (R Z6948 u82 82) u89 89),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1934,Z7467,Z1934,Z1934⟩,Z3158,Z4222⟩,⟨⟨(R u32 Z1210 32),(R (R (R Z7124 u55 55) u89 89) u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2230,(R Z7589 u83 83),Z2230,Z2230⟩,Z3467,Z4470⟩⟩,⟨⟨⟨Z287,Z4921,Z287,Z287⟩,⟨(R u21 Z1484 21),(R Z7262 u74 74),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2674,Z7817,Z2674,Z2674⟩,Z3769⟩,⟨⟨(R Z591 u4 4),Z6285,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7375,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3005,Z4066⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6996,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u111 Z2018 111),(R (R Z7500 u82 82) u83 83),(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z3211,Z4278⟩,⟨⟨(R u96 Z1247 96),(R (R Z7169 u55 55) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2300,(R (R (R Z7619 u55 55) u83 83) u119 119),Z2300,Z2300⟩,Z3553,Z4542⟩⟩,⟨⟨⟨Z330,Z5070,Z330,Z330⟩,⟨(R u32 Z1531 32),(R (R (R Z7279 u55 55) u74 74) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2748,Z3852⟩,⟨⟨Z651,(R (R (R Z6433 u55 55) u83 83) u119 119),Z651,Z651⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7403 u82 82),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3051,Z4114⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R Z7046 u74 74),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7529 u82 82),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3322,Z4342⟩,⟨⟨Z1328,(R Z7193 u74 74),Z1328,Z1328⟩,⟨Z2341,(R Z7704 u89 89),Z2341,Z2341⟩,Z3614,Z4606⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4690,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1409 u89 89),(R (R Z7219 u74 74) u83 83),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u111 Z2453 111),Z7736,(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3675⟩,⟨⟨Z471,Z5236,Z471,Z471⟩,⟨(R u32 Z1578 32),(R Z7312 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2879,Z3884⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R Z6910 u74 74),(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7445,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R Z3130 u57 57),Z4190⟩,⟨⟨(R u21 Z1159 21),(R Z7085 u82 82),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2189,(R (R (R Z7561 u55 55) u82 82) u119 119),Z2189,Z2189⟩,Z3446,Z4422⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4769,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1444 96),(R (R Z7247 u74 74) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2604 113),Z7781,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩,⟨⟨Z541,Z6065,Z541,Z541⟩,⟨(R u32 Z1632 32),(R (R (R Z7349 u55 55) u89 89) u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R (R Z2970 u50 50) u57 57),Z4018⟩,⟨⟨(R u111 Z768 111),(R Z6954 u82 82),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1957,Z7482,Z1957,Z1957⟩,Z3180,Z4234⟩,⟨⟨(R u32 Z1218 32),Z7138,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2235,(R Z7595 u83 83),Z2235,Z2235⟩,Z3505,Z4490⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4926,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1502,(R Z7267 u74 74),Z1502,Z1502⟩,⟨(R Z2678 u114 114),(R (R Z7838 u55 55) u119 119),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3793⟩,⟨⟨Z621,(R (R Z6333 u55 55) u119 119),Z621,Z621⟩,⟨Z1712,Z7380,Z1712,Z1712⟩,(R (R Z3020 u51 51) u57 57),Z4078⟩,⟨⟨Z990,(R (R Z7012 u55 55) u119 119),Z990,Z990⟩,⟨(R u48 Z2035 48),(R (R Z7515 u82 82) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3235 u47 47) u55 55),Z4294⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7178 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2314,(R (R (R Z7628 u55 55) u83 83) u119 119),Z2314,Z2314⟩,Z3560,Z4556⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5158,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1535 32),(R (R (R Z7288 u55 55) u74 74) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2756 u50 50),Z3861⟩,⟨⟨Z656,Z6549,Z656,Z656⟩,⟨(R Z1814 u67 67),(R Z7409 u82 82),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z3077,Z4124⟩,⟨⟨(R u21 Z1099 21),(R Z7050 u74 74),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2134,(R (R (R Z7535 u55 55) u82 82) u119 119),Z2134,Z2134⟩,Z3335,Z4358⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R (R Z7198 u55 55) u74 74) u119 119),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2359 48),(R Z7711 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3618,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4714,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1413,(R (R Z7224 u74 74) u83 83),Z1413,Z1413⟩,⟨(R u48 Z2469 48),Z7747,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3684⟩,⟨⟨Z475,Z5242,Z475,Z475⟩,⟨(R u32 Z1582 32),(R Z7319 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2892 u104 104) u128 128),Z3976⟩,⟨⟨Z724,(R Z6915 u74 74),Z724,Z724⟩,⟨Z1918,Z7452,Z1918,Z1918⟩,Z3141,Z4198⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z7093 u82 82),(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2205,(R (R Z7578 u83 83) u89 89),Z2205,Z2205⟩,Z3454,Z4438⟩⟩,⟨⟨⟨Z261,Z4904,Z261,Z261⟩,⟨(R u96 Z1451 96),(R Z7251 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2646,(R (R Z7804 u55 55) u119 119),Z2646,Z2646⟩,Z3758⟩,⟨⟨Z550,Z6133,Z550,Z550⟩,⟨(R u32 Z1642 32),Z7355,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2985,Z4046⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6966 u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1972 u104 104) u110 110),Z7488,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3189,Z4248⟩,⟨⟨(R u96 Z1232 96),Z7150,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2248 48),(R Z7605 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3515,Z4506⟩⟩,⟨⟨⟨Z300,Z5057,Z300,Z300⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7271 u74 74),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u49 (R u21 Z2688 21) 49),Z3823⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6365 u82 82),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1749,Z7390,Z1749,Z1749⟩,Z3028,Z4088⟩,⟨⟨(R Z1014 u4 4),(R (R Z7027 u55 55) u119 119),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u48 Z2044 48),(R (R Z7520 u82 82) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u111 Z3253 111),Z4310⟩,⟨⟨Z1309,(R Z7182 u74 74),Z1309,Z1309⟩,⟨(R u111 Z2332 111),(R Z7689 u89 89),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3566,Z4574⟩⟩,⟨⟨⟨(R Z374 u4 4),Z5197,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1549 96),(R Z7294 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2774,Z3870⟩,⟨⟨Z666,Z6609,Z666,Z666⟩,⟨Z1820,(R Z7416 u83 83),Z1820,Z1820⟩,Z3093,Z4138⟩,⟨⟨(R u21 Z1104 21),(R Z7057 u89 89),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2144,(R Z7540 u82 82),Z2144,Z2144⟩,Z3392,Z4374⟩,⟨⟨Z1362,(R (R Z7205 u74 74) u82 82),Z1362,Z1362⟩,⟨(R u48 Z2363 48),(R Z7716 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3645,Z4642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4662,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1378,(R (R (R (R Z7211 u55 55) u74 74) u82 82) u119 119),Z1378,Z1378⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7726 u89 89),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3661⟩,⟨⟨(R u68 Z385 68),Z5206,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1560 96),(R (R Z7303 u55 55) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2783 u114 114),Z3877⟩,⟨⟨Z671,(R Z6901 u74 74),Z671,Z671⟩,⟨Z1847,(R Z7435 u89 89),Z1847,Z1847⟩,(R (R Z3104 u108 108) u128 128),Z4158⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z7074,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2159,(R (R (R Z7548 u55 55) u82 82) u119 119),Z2159,Z2159⟩,Z3428,Z4394⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4733,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1424 32),(R (R Z7240 u74 74) u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u113 Z2514 113),Z7757,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3706⟩,⟨⟨Z518,Z5450,Z518,Z518⟩,⟨(R u96 Z1603 96),(R (R (R Z7328 u55 55) u83 83) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2933 113),Z3990⟩,⟨⟨(R Z748 u47 47),Z6944,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1924,Z7460,Z1924,Z1924⟩,Z3155,Z4212⟩,⟨⟨(R u32 Z1203 32),(R Z7105 u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u111 Z2227 111),(R (R Z7585 u83 83) u89 89),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3463,Z4458⟩⟩,⟨⟨⟨Z275,Z4913,Z275,Z275⟩,⟨Z1466,(R Z7258 u74 74),Z1466,Z1466⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7813 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3764⟩,⟨⟨Z565,(R Z6227 u74 74),Z565,Z565⟩,⟨(R u96 Z1649 96),Z7370,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2996 u114 114),Z4058⟩,⟨⟨(R u2 Z900 2),(R Z6989 u89 89),(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R (R Z2002 u47 47) u55 55),(R (R (R (R Z7497 u55 55) u82 82) u83 83) u119 119),(R (R Z2002 u47 47) u55 55),(R (R Z2002 u47 47) u55 55)⟩,(R (R Z3207 u110 110) u128 128),Z4266⟩,⟨⟨(R u96 Z1242 96),(R (R Z7163 u55 55) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2259 48),(R Z7615 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3524,Z4530⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5065,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1522 32),(R Z7276 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2713 113),Z3831⟩,⟨⟨Z646,(R Z6393 u82 82),Z646,Z646⟩,⟨Z1770,Z7397,Z1770,Z1770⟩,Z3046,Z4102⟩,⟨⟨(R u21 Z1044 21),(R Z7043 u74 74),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7525 u82 82),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u48 (R u32 Z3283 32) 48),Z4330⟩,⟨⟨Z1316,(R (R Z7188 u74 74) u82 82),Z1316,Z1316⟩,⟨(R u111 Z2337 111),(R Z7699 u89 89),(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3595,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4678,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1405,(R (R (R Z7216 u74 74) u83 83) u89 89),Z1405,Z1405⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7730 u89 89),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3668⟩,⟨⟨(R u65 Z447 65),Z5226,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1575 32),(R (R Z7309 u82 82) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2864 u55 55),Z3881⟩,⟨⟨Z695,(R (R Z6906 u74 74) u89 89),Z695,Z695⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R (R Z7440 u55 55) u89 89) u119 119),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z3115,Z4174⟩,⟨⟨Z1148,Z7081,Z1148,Z1148⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z7553 u55 55) u82 82) u119 119),(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,Z3437,Z4410⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4740,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1431 32),(R (R (R (R Z7244 u55 55) u74 74) u89 89) u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u113 Z2519 113),Z7771,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3716⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5800,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1607 96),(R Z7345 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2959,Z4006⟩,⟨⟨Z764,(R Z6949 u82 82),Z764,Z764⟩,⟨Z1941,(R (R Z7470 u55 55) u119 119),Z1941,Z1941⟩,Z3163,Z4226⟩,⟨⟨(R u32 Z1212 32),(R Z7125 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u111 Z2232 111),(R Z7590 u83 83),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3488,Z4478⟩⟩,⟨⟨⟨Z288,Z4922,Z288,Z288⟩,⟨Z1485,(R Z7264 u74 74),Z1485,Z1485⟩,⟨(R Z2675 u114 114),(R (R Z7828 u55 55) u119 119),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3771⟩,⟨⟨(R u68 Z599 68),Z6287,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7376,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3006,Z4068⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6997 u55 55) u119 119),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u111 Z2021 111),(R (R Z7512 u82 82) u89 89),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R (R Z3232 u47 47) u55 55),Z4282⟩,⟨⟨Z1250,(R (R Z7174 u74 74) u82 82),Z1250,Z1250⟩,⟨Z2304,(R (R (R Z7623 u55 55) u83 83) u119 119),Z2304,Z2304⟩,Z3555,Z4546⟩⟩,⟨⟨⟨Z334,Z5072,Z334,Z334⟩,⟨(R u32 Z1532 32),(R Z7280 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2749,Z3854⟩,⟨⟨Z652,(R Z6497 u89 89),Z652,Z652⟩,⟨Z1797,(R Z7404 u82 82),Z1797,Z1797⟩,Z3052,Z4116⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R Z7047 u74 74),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z2110,(R Z7530 u82 82),Z2110,Z2110⟩,Z3328,Z4346⟩,⟨⟨Z1330,(R Z7194 u74 74),Z1330,Z1330⟩,⟨(R Z2346 u110 110),(R Z7705 u89 89),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3615,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4702,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z7220 u74 74) u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2463 48),(R (R Z7737 u55 55) u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3677⟩,⟨⟨Z472,Z5237,Z472,Z472⟩,⟨(R u32 Z1579 32),(R Z7313 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R (R Z2887 u104 104) u119 119) u128 128),Z3885⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R Z6911 u74 74),(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7446,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R Z3131 u57 57),Z4192⟩,⟨⟨(R u21 Z1160 21),(R Z7087 u82 82),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2192,(R (R (R Z7562 u55 55) u82 82) u119 119),Z2192,Z2192⟩,Z3447,Z4426⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4770,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1445 96),(R Z7248 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2615 113),(R (R Z7792 u55 55) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3735⟩,⟨⟨Z544,(R (R Z6085 u55 55) u119 119),Z544,Z544⟩,⟨(R u32 Z1634 32),(R Z7350 u89 89),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R (R Z2971 u50 50) u57 57),Z4022⟩,⟨⟨(R Z771 u80 80),(R (R (R Z6955 u55 55) u82 82) u119 119),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1960,(R (R Z7483 u55 55) u119 119),Z1960,Z1960⟩,Z3181,Z4238⟩,⟨⟨(R u32 Z1219 32),(R (R Z7141 u55 55) u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2239 u108 108),(R Z7598 u83 83),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3506,Z4494⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4935,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1508,(R (R (R Z7268 u55 55) u74 74) u119 119),Z1508,Z1508⟩,⟨Z2681,(R (R Z7845 u55 55) u119 119),Z2681,Z2681⟩,Z3794⟩,⟨⟨Z622,(R (R Z6351 u82 82) u83 83),Z622,Z622⟩,⟨Z1723,Z7381,Z1723,Z1723⟩,(R (R Z3021 u51 51) u57 57),Z4080⟩,⟨⟨Z993,Z7014,Z993,Z993⟩,⟨(R u48 Z2038 48),(R (R Z7517 u82 82) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3236 u47 47) u55 55),Z4298⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7179 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2315,(R (R (R Z7629 u55 55) u83 83) u119 119),Z2315,Z2315⟩,Z3561,Z4558⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5163,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1546 96),(R Z7290 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R Z2757 u50 50),Z3866⟩,⟨⟨Z658,(R (R Z6553 u55 55) u119 119),Z658,Z658⟩,⟨(R Z1815 u67 67),(R Z7410 u82 82),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z3080,Z4126⟩,⟨⟨(R u21 Z1100 21),(R Z7052 u74 74),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2135,(R Z7536 u82 82),Z2135,Z2135⟩,Z3339,Z4362⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z7201 u74 74),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2360 48),(R Z7713 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3619,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4718,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1414 32),(R (R Z7225 u74 74) u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R Z7750 u55 55) u119 119),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3699⟩,⟨⟨(R u2 Z477 2),Z5258,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1599 96),(R (R Z7321 u83 83) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2921 113),Z3978⟩,⟨⟨Z735,(R Z6916 u74 74),Z735,Z735⟩,⟨Z1919,Z7453,Z1919,Z1919⟩,Z3147,Z4200⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7094 u82 82),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2209,(R (R Z7579 u83 83) u89 89),Z2209,Z2209⟩,Z3456,Z4442⟩⟩,⟨⟨⟨Z262,Z4906,Z262,Z262⟩,⟨(R u96 Z1452 96),(R (R (R Z7253 u55 55) u74 74) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2647,(R (R Z7808 u55 55) u119 119),Z2647,Z2647⟩,Z3759⟩,⟨⟨(R Z559 u67 67),(R (R Z6153 u55 55) u119 119),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1643 96),(R (R Z7358 u55 55) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2988,Z4050⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z6967 u55 55) u83 83) u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z7491 u82 82) u83 83),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3191,Z4250⟩,⟨⟨(R u96 Z1235 96),Z7151,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z7608 u55 55) u83 83) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3517,Z4510⟩⟩,⟨⟨⟨Z308,Z5058,Z308,Z308⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7272 u74 74),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u49 Z2698 49),Z3826⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6381 u82 82),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z7392 u55 55) u119 119),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z3031,Z4090⟩,⟨⟨(R Z1015 u4 4),(R Z7037 u74 74),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u48 Z2047 48),(R (R Z7521 u82 82) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u111 Z3256 111),Z4314⟩,⟨⟨Z1311,(R (R (R Z7184 u55 55) u74 74) u119 119),Z1311,Z1311⟩,⟨(R u111 Z2333 111),(R Z7690 u89 89),(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3572,Z4578⟩⟩,⟨⟨⟨Z377,Z5198,Z377,Z377⟩,⟨(R u96 Z1556 96),(R Z7296 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2775,Z3873⟩,⟨⟨Z667,(R (R Z6613 u55 55) u119 119),Z667,Z667⟩,⟨Z1826,(R (R (R Z7419 u55 55) u83 83) u119 119),Z1826,Z1826⟩,(R (R Z3099 u108 108) u128 128),Z4142⟩,⟨⟨(R u21 Z1105 21),Z7061,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2145,(R (R (R Z7542 u55 55) u82 82) u119 119),Z2145,Z2145⟩,Z3395,Z4378⟩,⟨⟨Z1369,(R (R Z7206 u74 74) u82 82),Z1369,Z1369⟩,⟨(R u48 Z2364 48),(R Z7717 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3649,Z4646⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1380,(R (R Z7212 u74 74) u82 82),Z1380,Z1380⟩,⟨(R u112 (R u111 Z2432 111) 112),(R (R (R Z7727 u55 55) u89 89) u119 119),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3663⟩,⟨⟨(R u68 Z391 68),Z5208,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1561 96),Z7305,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R Z2785 u114 114),Z3878⟩,⟨⟨Z676,(R Z6902 u74 74),Z676,Z676⟩,⟨(R u68 Z1848 68),(R Z7436 u89 89),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3105,Z4162⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z7075,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2162,(R Z7549 u82 82),Z2162,Z2162⟩,Z3432,Z4398⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4734,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u32 Z1425 32),(R (R Z7241 u74 74) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u113 Z2515 113),(R (R Z7763 u55 55) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3707⟩,⟨⟨Z519,Z5495,Z519,Z519⟩,⟨(R u96 Z1604 96),(R Z7330 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2936 113),Z3994⟩,⟨⟨(R Z749 u47 47),Z6945,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1927,(R (R Z7464 u55 55) u119 119),Z1927,Z1927⟩,Z3156,Z4214⟩,⟨⟨(R u32 Z1206 32),(R Z7106 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u111 Z2228 111),(R (R Z7586 u83 83) u89 89),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3464,Z4462⟩⟩,⟨⟨⟨Z276,Z4915,Z276,Z276⟩,⟨(R u21 Z1477 21),(R Z7259 u74 74),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2671,(R (R Z7814 u55 55) u119 119),Z2671,Z2671⟩,Z3765⟩,⟨⟨Z588,Z6257,Z588,Z588⟩,⟨(R u96 Z1652 96),(R (R Z7373 u55 55) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2997 u114 114),Z4062⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6991 u89 89),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u111 Z2014 111),(R (R Z7498 u82 82) u83 83),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R (R Z3208 u110 110) u128 128),Z4270⟩,⟨⟨(R u96 Z1244 96),(R (R Z7167 u55 55) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2261 48),(R Z7616 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3525,Z4534⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5067,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1523 32),(R Z7277 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2724 113),Z3832⟩,⟨⟨Z647,(R Z6397 u82 82),Z647,Z647⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7400 u82 82) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3047,Z4104⟩,⟨⟨(R u21 Z1046 21),(R Z7044 u74 74),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7527 u55 55) u82 82) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u48 (R u32 Z3284 32) 48),Z4334⟩,⟨⟨Z1317,(R (R Z7189 u74 74) u83 83),Z1317,Z1317⟩,⟨Z2338,(R (R (R Z7701 u55 55) u89 89) u119 119),Z2338,Z2338⟩,Z3596,Z4598⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4682,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z7217 u74 74) u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z7732 u89 89),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3670⟩,⟨⟨(R u65 Z450 65),Z5233,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1576 32),(R Z7310 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2865 u55 55),Z3882⟩,⟨⟨Z697,(R Z6907 u74 74),Z697,Z697⟩,⟨Z1871,(R Z7442 u89 89),Z1871,Z1871⟩,Z3120,Z4182⟩,⟨⟨(R u21 Z1149 21),(R (R Z7082 u82 82) u83 83),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z7557 u55 55) u82 82) u119 119),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3439,Z4414⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4751,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1432 32),(R (R Z7245 u74 74) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R u113 Z2521 113) u114 114),Z7775,(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,Z3719⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6029,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1624,(R Z7346 u89 89),Z1624,Z1624⟩,Z2962,Z4010⟩,⟨⟨(R u111 Z765 111),(R Z6950 u82 82),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1950,Z7472,Z1950,Z1950⟩,Z3165,Z4228⟩,⟨⟨(R u32 Z1215 32),(R Z7126 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u111 Z2233 111),(R (R (R Z7593 u55 55) u83 83) u119 119),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3500,Z4482⟩⟩,⟨⟨⟨Z289,Z4923,Z289,Z289⟩,⟨(R u21 Z1486 21),(R Z7265 u74 74),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2676 u114 114),(R (R Z7829 u55 55) u119 119),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3773⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z6293 u82 82),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7377,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3009,Z4070⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z7001,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z2026 u104 104) u119 119),(R (R Z7513 u82 82) u89 89),(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,(R Z3233 u55 55),Z4286⟩,⟨⟨Z1255,(R (R Z7175 u74 74) u83 83),Z1255,Z1255⟩,⟨Z2312,(R Z7625 u83 83),Z2312,Z2312⟩,Z3557,Z4550⟩⟩,⟨⟨⟨Z336,Z5116,Z336,Z336⟩,⟨(R u32 Z1533 32),(R Z7284 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2750,Z3855⟩,⟨⟨Z653,(R Z6525 u89 89),Z653,Z653⟩,⟨Z1799,(R (R (R Z7407 u55 55) u82 82) u119 119),Z1799,Z1799⟩,Z3054,Z4118⟩,⟨⟨Z1095,(R Z7048 u74 74),Z1095,Z1095⟩,⟨Z2130,(R Z7532 u82 82),Z2130,Z2130⟩,Z3331,Z4350⟩,⟨⟨Z1333,(R Z7195 u74 74),Z1333,Z1333⟩,⟨(R u48 Z2349 48),(R (R (R Z7708 u55 55) u89 89) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3616,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4706,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1411 u83 83),(R (R Z7222 u74 74) u83 83),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2464 48),Z7741,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3680⟩,⟨⟨(R u2 Z473 2),Z5239,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 Z1580 32),(R (R (R Z7316 u55 55) u82 82) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R (R Z2890 u104 104) u119 119) u128 128),Z3886⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R (R Z6913 u55 55) u74 74) u119 119),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7449 u55 55) u119 119),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z3134,Z4194⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R (R Z7091 u55 55) u82 82) u119 119),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2203,(R (R (R Z7563 u55 55) u82 82) u119 119),Z2203,Z2203⟩,Z3451,Z4430⟩⟩,⟨⟨⟨Z247,Z4771,Z247,Z247⟩,⟨(R u96 Z1446 96),(R Z7249 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2628,(R (R Z7799 u55 55) u119 119),Z2628,Z2628⟩,Z3737⟩,⟨⟨Z545,Z6105,Z545,Z545⟩,⟨(R u32 Z1637 32),(R Z7351 u89 89),(R u32 Z1637 32),(R u32 Z1637 32)⟩,Z2973,Z4026⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6956 u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1969,(R (R Z7484 u55 55) u119 119),Z1969,Z1969⟩,Z3182,Z4242⟩,⟨⟨(R u32 Z1221 32),Z7145,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2243 48),(R (R (R Z7601 u55 55) u83 83) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3510,Z4498⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4962,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7269 u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u49 Z2686 49),(R (R Z7851 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3810⟩,⟨⟨Z628,(R (R Z6357 u82 82) u89 89),Z628,Z628⟩,⟨(R u2 Z1725 2),Z7382,(R u2 Z1725 2),(R u2 Z1725 2)⟩,(R (R Z3023 u51 51) u57 57),Z4082⟩,⟨⟨Z996,Z7015,Z996,Z996⟩,⟨(R u48 Z2039 48),(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u111 Z3249 111),Z4302⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7180 u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2318 u47 47),(R Z7630 u83 83),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3563,Z4562⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5176,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1547 96),(R Z7291 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2759 u50 50),Z3868⟩,⟨⟨Z660,Z6569,Z660,Z660⟩,⟨(R Z1817 u67 67),(R (R Z7412 u83 83) u89 89),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z3082,Z4130⟩,⟨⟨(R u21 Z1101 21),Z7053,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2136,(R Z7537 u82 82),Z2136,Z2136⟩,Z3386,Z4366⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z7202 u74 74) u82 82) u83 83),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2361 48),(R (R (R Z7714 u55 55) u89 89) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3620,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4722,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1418 32),(R (R Z7226 u74 74) u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7753,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3701⟩,⟨⟨Z478,Z5259,Z478,Z478⟩,⟨(R u96 Z1600 96),(R Z7323 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2924 113),Z3982⟩,⟨⟨Z745,Z6930,Z745,Z745⟩,⟨Z1920,Z7454,Z1920,Z1920⟩,Z3152,Z4202⟩,⟨⟨(R (R Z1199 u83 83) u119 119),(R (R Z7096 u83 83) u89 89),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R Z2212 u47 47),(R (R Z7581 u83 83) u89 89),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3458,Z4446⟩⟩,⟨⟨⟨Z263,Z4907,Z263,Z263⟩,⟨(R u96 Z1456 96),(R Z7255 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2648,Z7810,Z2648,Z2648⟩,Z3760⟩,⟨⟨(R Z560 u67 67),(R (R Z6155 u55 55) u119 119),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1644 96),Z7359,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2991,Z4052⟩,⟨⟨Z894,(R Z6984 u89 89),Z894,Z894⟩,⟨Z1977,(R (R Z7492 u82 82) u83 83),Z1977,Z1977⟩,Z3193,Z4254⟩,⟨⟨(R u96 Z1236 96),(R (R Z7154 u55 55) u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2253 48),(R Z7610 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3519,Z4514⟩⟩,⟨⟨⟨Z309,Z5059,Z309,Z309⟩,⟨Z1519,(R Z7273 u74 74),Z1519,Z1519⟩,(R u49 (R u21 Z2699 21) 49),Z3828⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R (R Z6385 u55 55) u82 82) u119 119),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z7393 u55 55) u119 119),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z3032,Z4092⟩,⟨⟨(R u68 Z1034 68),(R (R Z7039 u74 74) u82 82),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u48 Z2050 48),(R Z7522 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3259 u119 119) u128 128),Z4318⟩,⟨⟨Z1312,(R Z7185 u74 74),Z1312,Z1312⟩,⟨(R u111 Z2334 111),(R Z7691 u89 89),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3575,Z4582⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5200,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1557 96),Z7298,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2780,Z3874⟩,⟨⟨Z668,(R Z6884 u74 74),Z668,Z668⟩,⟨(R Z1840 u4 4),(R Z7421 u83 83),(R Z1840 u4 4),(R Z1840 u4 4)⟩,(R Z3100 u128 128),Z4146⟩,⟨⟨Z1121,(R (R Z7064 u55 55) u119 119),Z1121,Z1121⟩,⟨Z2146,(R Z7544 u82 82),Z2146,Z2146⟩,Z3397,Z4382⟩,⟨⟨Z1374,(R (R Z7207 u74 74) u82 82),Z1374,Z1374⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R (R Z7719 u55 55) u89 89) u119 119),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3652,Z4650⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1383,(R (R Z7213 u74 74) u82 82),Z1383,Z1383⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R (R Z7728 u55 55) u89 89) u119 119),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3665⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5222,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1572,Z7306,Z1572,Z1572⟩,Z2840,Z3879⟩,⟨⟨Z692,(R (R Z6903 u74 74) u82 82),Z692,Z692⟩,⟨(R u68 Z1854 68),(R Z7437 u89 89),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3108,Z4166⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z7078 u55 55) u119 119),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2170,(R Z7550 u82 82),Z2170,Z2170⟩,Z3433,Z4402⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4736,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u32 Z1426 32),(R (R Z7242 u74 74) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u113 Z2516 113),(R (R Z7764 u55 55) u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3708⟩,⟨⟨Z522,Z5603,Z522,Z522⟩,⟨(R u96 Z1605 96),(R Z7343 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2946,Z3998⟩,⟨⟨Z761,(R (R Z6946 u82 82) u83 83),Z761,Z761⟩,⟨Z1930,Z7466,Z1930,Z1930⟩,Z3157,Z4218⟩,⟨⟨(R u32 Z1209 32),(R Z7122 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2229,(R (R Z7587 u83 83) u89 89),Z2229,Z2229⟩,Z3465,Z4466⟩⟩,⟨⟨⟨Z277,Z4916,Z277,Z277⟩,⟨(R u21 Z1483 21),(R Z7260 u74 74),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2672,Z7815,Z2672,Z2672⟩,Z3767⟩,⟨⟨(R Z590 u4 4),Z6261,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7374,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2999,Z4064⟩,⟨⟨Z941,Z6993,Z941,Z941⟩,⟨Z2016,(R (R Z7499 u82 82) u83 83),Z2016,Z2016⟩,(R (R Z3210 u110 110) u128 128),Z4274⟩,⟨⟨(R u96 Z1245 96),(R (R Z7168 u55 55) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2295,(R Z7617 u83 83),Z2295,Z2295⟩,Z3533,Z4538⟩⟩,⟨⟨⟨Z328,Z5069,Z328,Z328⟩,⟨(R u32 Z1530 32),(R Z7278 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2734,Z3842⟩,⟨⟨Z650,(R Z6413 u83 83),Z650,Z650⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7402 u82 82),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3049,Z4110⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R Z7045 u74 74),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7528 u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3320,Z4338⟩,⟨⟨Z1327,(R (R Z7191 u74 74) u89 89),Z1327,Z1327⟩,⟨Z2340,(R Z7703 u89 89),Z2340,Z2340⟩,Z3613,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4686,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z7218 u74 74) u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2437 111) 112),Z7733,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3672⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5235,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1577 32),(R Z7311 u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2866,Z3883⟩,⟨⟨Z705,(R Z6909 u74 74),Z705,Z705⟩,⟨Z1873,(R Z7443 u89 89),Z1873,Z1873⟩,Z3121,Z4186⟩,⟨⟨(R u21 Z1151 21),(R (R Z7084 u82 82) u89 89),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z7558 u82 82),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,Z3445,Z4418⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4768,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1440 96),(R (R Z7246 u74 74) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2603 113),Z7780,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3722⟩,⟨⟨(R Z537 u3 3),(R Z6045 u82 82),(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1630 32),(R Z7348 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z2965,Z4014⟩,⟨⟨(R u111 Z766 111),(R Z6952 u82 82),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1956,(R (R Z7475 u55 55) u119 119),Z1956,Z1956⟩,Z3179,Z4230⟩,⟨⟨(R u32 Z1216 32),(R (R Z7133 u55 55) u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u111 Z2234 111),(R Z7594 u83 83),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3503,Z4486⟩⟩,⟨⟨⟨Z293,Z4924,Z293,Z293⟩,⟨Z1489,(R Z7266 u74 74),Z1489,Z1489⟩,⟨(R Z2677 u114 114),Z7832,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3774⟩,⟨⟨Z618,Z6313,Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7379 u55 55) u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3018,Z4074⟩,⟨⟨Z989,Z7004,Z989,Z989⟩,⟨(R u48 Z2032 48),(R (R Z7514 u82 82) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3234 u47 47),Z4290⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R Z7177 u74 74) u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2313,(R (R (R Z7627 u55 55) u83 83) u119 119),Z2313,Z2313⟩,Z3559,Z4554⟩⟩,⟨⟨⟨Z340,Z5122,Z340,Z340⟩,⟨(R u32 Z1534 32),(R (R (R Z7287 u55 55) u74 74) u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2754,Z3860⟩,⟨⟨Z654,Z6547,Z654,Z654⟩,⟨(R Z1813 u67 67),(R Z7408 u82 82),(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z3075,Z4122⟩,⟨⟨(R u21 Z1096 21),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2133,(R Z7534 u82 82),Z2133,Z2133⟩,Z3333,Z4354⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z7196 u74 74),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2351 48),(R Z7710 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3617,Z4622⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4710,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R (R (R Z7223 u55 55) u74 74) u83 83) u119 119),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2467 48),Z7746,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3683⟩,⟨⟨(R u2 Z474 2),Z5241,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1581 32),(R Z7318 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R (R Z2891 u104 104) u119 119) u128 128),Z3974⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R Z6914 u74 74),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1899,Z7451,Z1899,Z1899⟩,Z3135,Z4196⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R Z7092 u82 82),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2204,(R Z7566 u82 82),Z2204,Z2204⟩,Z3452,Z4434⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4773,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u96 Z1450 96),(R Z7250 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2645,Z7801,Z2645,Z2645⟩,Z3756⟩,⟨⟨Z548,(R Z6115 u82 82),Z548,Z548⟩,⟨(R u32 Z1639 32),Z7353,(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2984,Z4042⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6960 u83 83) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z7485 u55 55) u119 119),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3184,Z4246⟩,⟨⟨(R u96 Z1229 96),(R (R Z7148 u55 55) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2247 48),(R Z7603 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3514,Z4502⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4996,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7270 u74 74),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u49 Z2687 49),Z7852,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3813⟩,⟨⟨Z634,(R (R Z6359 u82 82) u89 89),Z634,Z634⟩,⟨(R u2 Z1730 2),(R (R Z7384 u55 55) u119 119),(R u2 Z1730 2),(R u2 Z1730 2)⟩,(R (R Z3025 u51 51) u57 57),Z4086⟩,⟨⟨(R Z1010 u4 4),(R (R Z7018 u55 55) u119 119),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u48 Z2041 48),(R (R Z7519 u82 82) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3250,Z4306⟩,⟨⟨Z1307,(R Z7181 u74 74),Z1307,Z1307⟩,⟨(R Z2319 u47 47),(R Z7632 u83 83),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3564,Z4566⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5194,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1548 96),(R Z7292 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2762,Z3869⟩,⟨⟨Z665,Z6601,Z665,Z665⟩,⟨Z1818,(R Z7415 u83 83),Z1818,Z1818⟩,Z3087,Z4134⟩,⟨⟨(R u21 Z1102 21),(R Z7055 u83 83),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2141,(R Z7539 u82 82),Z2141,Z2141⟩,Z3388,Z4370⟩,⟨⟨Z1360,(R (R (R Z7204 u74 74) u82 82) u89 89),Z1360,Z1360⟩,⟨(R u48 Z2362 48),(R Z7715 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3644,Z4638⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4726,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1419 32),(R (R Z7238 u74 74) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u113 Z2511 113),Z7754,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3703⟩,⟨⟨(R u2 Z479 2),Z5266,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1601 96),(R Z7324 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2927 113),Z3984⟩,⟨⟨(R Z746 u47 47),(R Z6935 u89 89),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1922,(R (R Z7457 u55 55) u119 119),Z1922,Z1922⟩,Z3153,Z4206⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z7103 u55 55) u83 83) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R Z2214 u47 47),(R (R Z7583 u83 83) u89 89),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3460,Z4450⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4910,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u96 Z1457 96),(R Z7256 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7811,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3761⟩,⟨⟨(R Z562 u67 67),(R (R Z6177 u74 74) u82 82),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1645 96),(R (R Z7366 u55 55) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2993 u114 114),Z4054⟩,⟨⟨(R u2 Z895 2),(R Z6986 u89 89),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1978,(R (R Z7493 u82 82) u83 83),Z1978,Z1978⟩,Z3202,Z4258⟩,⟨⟨(R u96 Z1238 96),Z7157,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2254 48),(R Z7611 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3521,Z4522⟩⟩,⟨⟨⟨Z310,Z5060,Z310,Z310⟩,⟨(R u32 Z1520 32),(R (R (R Z7274 u55 55) u74 74) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u49 (R u21 Z2700 21) 49),Z3829⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R (R Z6387 u55 55) u82 82) u119 119),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z7394 u55 55) u119 119),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z3035,Z4094⟩,⟨⟨(R u68 Z1035 68),(R (R Z7040 u74 74) u83 83),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2083,(R Z7523 u82 82),Z2083,Z2083⟩,(R u48 (R u32 Z3274 32) 48),Z4322⟩,⟨⟨Z1314,(R Z7186 u74 74),Z1314,Z1314⟩,⟨(R u111 Z2335 111),(R (R (R Z7693 u55 55) u89 89) u119 119),(R u111 Z2335 111),(R u111 Z2335 111)⟩,Z3589,Z4586⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5202,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1558 96),Z7299,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2781 u114 114),Z3875⟩,⟨⟨Z669,(R Z6887 u82 82),Z669,Z669⟩,⟨(R Z1843 u4 4),(R Z7422 u83 83),(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R (R Z3101 u108 108) u128 128),Z4150⟩,⟨⟨Z1137,Z7066,Z1137,Z1137⟩,⟨Z2156,(R Z7545 u82 82),Z2156,Z2156⟩,Z3424,Z4386⟩,⟨⟨Z1375,(R (R Z7208 u74 74) u82 82),Z1375,Z1375⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7720 u89 89),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3654,Z4654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22388 ok22388)
