import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s35696 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3227987) (lf 882796790993535014) (lf 2113542)) (node (lf 1368103) (lf 7379508373079091216430) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 135250735710258) (lf 14027399365) (lf 14027399365)) (node (lf 15906676901) (lf 7453232281387094294542) (lf 15906676901) (lf 15906676901))) (node (node (lf 1207006484530069517) (lf 981891933633462330) (lf 108864805060676) (lf 1207006484530069517)) (node (lf 1433743) (lf 9372081014206750490710) (lf 1433743) (lf 1433743)) (node (lf 13893165199) (lf 7305550239107557474312) (lf 13893165199) (lf 13893165199)) (node (lf 8121147479) (lf 91262820859924) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801187861) (lf 7527091320773662916632) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639145) (lf 1107974028415385612) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164759) (lf 7748524298456525225992) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114783967) (lf 7748380190965030502422) (lf 17114783967) (lf 17114783967))) (node (node (lf 120409073868947) (lf 9371864809538799108124) (lf 120409073868947) (lf 120409073868947)) (node (lf 1056817) (lf 1157554856673509398) (lf 1056817) (lf 1056817)) (node (lf 6241820701) (lf 7453367388276404027404) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 107762474844186) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 7748524314949199642662) (lf 1543577607)) (node (lf 10920724719606218145800) (lf 8043618185729653817398) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1679437) (lf 909835985037639750) (lf 1679437) (lf 1679437)) (node (lf 136355549839528) (lf 7748515294555805351950) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 7526974222789667537028) (lf 6346391609265000529936) (lf 8707773038774536716358) (lf 7526974222789667537028)) (node (lf 16174686377) (lf 141304022384673) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 5682272789415183171592) (lf 16174948553) (lf 16174948553)) (node (lf 1117028513516011702) (lf 137447141163028) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10256777044238889312262) (lf 9372026936926361485336) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12685107355) (lf 909805198712061966) (lf 12685107355) (lf 12685107355)) (node (lf 8120901657) (lf 639588114242846732) (lf 8120901657) (lf 8120901657)) (node (lf 3285391) (lf 107762206408726) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230797) (lf 8043564129339985739806) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 1157540563290570778) (lf 2105505) (lf 2105505)) (node (lf 8523604059) (lf 9076861010750892507148) (lf 8523604059) (lf 8523604059)) (node (lf 3522857) (lf 9076861018447473901594) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 135251071254566) (lf 40134926082057)) (node (lf 12550774923) (lf 8043681238323460374586) (lf 12550774923) (lf 12550774923)) (node (lf 112713566560397) (lf 1126010968322555978) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 129751902421006) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96216999387275) (lf 9371846788543219826704) (lf 9224317903835385970762) (lf 96216999387275)) (node (lf 12617973941) (lf 1157540562082611208) (lf 12617973941) (lf 12617973941)) (node (lf 8929188018558074372242) (lf 9076491713382424199176) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139105067229403) (lf 13556596756) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1253401) (lf 9371657643955939688476) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 91270269943828) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 9395404812) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 9224434968838395494422) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614550765582) (lf 8043618172535514284062) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111747289221) (lf 1062939682818326564) (lf 117111747289221) (lf 117111747289221)) (node (lf 14966972575) (lf 5682272792713718054926) (lf 14966972575) (lf 14966972575)) (node (lf 3359035) (lf 945846087204618276) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10403029131) (lf 3473789) (lf 945866977925742642) (lf 10403029131)) (node (lf 12684992653) (lf 8855419052257054507084) (lf 12684992653) (lf 12684992653)) (node (lf 52232104534031) (lf 17248993398) (lf 52232104534031) (lf 52232104534031)) (node (lf 17047339182) (lf 84665750994964) (lf 17047339182) (lf 17047339182))) (node (node (lf 82208726765350394861289480) (lf 7526983234382605828120) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135802505322663) (lf 738678858970333196) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 9224119709167897591816) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227422780) (lf 84672461881366) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 50031738724379) (lf 6863008536317934354460) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341855) (lf 141304022384660) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066907) (lf 747674507313201164) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 7748380193164053757978) (lf 3326231) (lf 3326231))) (node (node (lf 1319065) (lf 7379508369780556333096) (lf 1319065) (lf 1319065)) (node (lf 117661167575234) (lf 11141390374) (lf 117661167575234) (lf 117661167575234)) (node (lf 1810641) (lf 84671925010446) (lf 1810641) (lf 1810641)) (node (lf 3424585) (lf 9224263839749136498724) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1062940778772709414) (lf 1204363)) (node (lf 3691307015) (lf 8043708253324154880046) (lf 3691307015) (lf 3691307015)) (node (lf 1663051) (lf 909834887673495620) (lf 1663051) (lf 1663051)) (node (lf 581671) (lf 9076545759876487626766) (lf 581671) (lf 581671))) (node (node (lf 95118293049483) (lf 1144052856904466556) (lf 9076707919149887209540) (lf 95118293049483)) (node (lf 3288719377) (lf 9372081016405773746266) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 78074452492296) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672243) (lf 945847186716147732) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1237015) (lf 7600959361861928157208) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 141296773791758) (lf 16711622837) (lf 16711622837)) (node (lf 8191327264458147414166) (lf 7748542312855034740744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056895) (lf 9224119716864478986262) (lf 1056895) (lf 1056895))) (node (node (lf 8043618172539944263818) (lf 8855419025868775440412) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564849) (lf 1125988427595989014) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 7453376395475658784780) (lf 14832853205) (lf 14832853205)) (node (lf 3440927) (lf 7748524308352129875994) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 7748542329347709157414) (lf 2617368583)) (node (lf 11342766245) (lf 8043699250522946633782) (lf 11342766245) (lf 11342766245)) (node (lf 59929625469003) (lf 13288128545) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 7453376396575170412558) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582788) (lf 8043492064049366286352) (lf 115462009143366) (lf 7527046286980976582788)) (node (lf 168228903354419) (lf 725157614459142152) (lf 168228903354419) (lf 168228903354419)) (node (lf 1522266157846528083) (lf 7305586267904576503816) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1693423836756377656) (lf 1062957271447273492) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 118207768879251) (lf 6346391615862070296604) (lf 118207768879251) (lf 118207768879251)) (node (lf 138001528610971) (lf 1157554856136638478) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 7231763265011608305676) (lf 14564384921) (lf 14564384921)) (node (lf 3350935) (lf 7748524306153106620438) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 7896017198347805163550) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1107974029354909722) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 693632409685622798) (lf 6376054815) (lf 6376054815)) (node (lf 3522861) (lf 9224480007033692536858) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205152083657170950) (lf 3506553) (lf 909834881834975282) (lf 9740205152083657170950)) (node (lf 12483657866) (lf 7896134307331279798330) (lf 12483657866) (lf 12483657866)) (node (lf 130306155323589) (lf 14094180434) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399366860) (lf 747680004065902612) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 783713206245908618) (lf 9372080975723843518480) (lf 137452510462026) (lf 783713206245908618)) (node (lf 1499191) (lf 10805641224) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 7305649318299359805448) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204578857147) (lf 14093533204) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 84628054252200188107210772) (lf 6862963500321660567580) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058221) (lf 107762944606228) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 82472767504396) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375377) (lf 7231862351899992031258) (lf 3375377) (lf 3375377))) (node (node (lf 7010483411371519295630) (lf 9371783745845017919518) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8412670170696942895236) (lf 1107975679092113444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778321) (lf 7231799294908138962958) (lf 778321) (lf 778321)) (node (lf 3440961) (lf 7305793448880598712356) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1171595) (lf 3383707) (lf 1062964968028782642) (lf 1171595)) (node (lf 8707709976289488437388) (lf 9298239989218691383372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 5534653800828964536328) (lf 14027448523) (lf 14027448523)) (node (lf 1657395039200477232) (lf 945840589646282772) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 82209907429036952849055752) (lf 7379454317788934766616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1107989974287310998) (lf 88520081686540) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426781003847) (lf 945830694041829384) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153060609606779068) (lf 7231862349700968775702) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1270064576834273307) (lf 7379535384781250838556) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325179) (lf 1157515274254319638) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 7748380185467472363532) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473689) (lf 9224119719063502241818) (lf 3473689) (lf 3473689))) (node (node (lf 1315079681447624741) (lf 8043618178033072422952) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 1125991177113255974) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105561) (lf 738668407570071566) (lf 2105561) (lf 2105561)) (node (lf 3162443) (lf 9076707901557701165092) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 9463472261) (lf 3359063) (lf 7305793449980110340134) (lf 9463472261)) (node (lf 11678318759) (lf 9371765743541136310324) (lf 11678318759) (lf 11678318759)) (node (lf 181424653697099) (lf 1157554859760517188) (lf 181424653697099) (lf 181424653697099)) (node (lf 16711983305) (lf 909805195020877838) (lf 16711983305) (lf 16711983305))) (node (node (lf 95118293082253) (lf 7526956208386795044880) (lf 9076743947946906239044) (lf 95118293082253)) (node (lf 7583703081) (lf 88519813898248) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 747672307484491784) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672183) (lf 1125991174495322132) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30238247673863) (lf 9298059816646293913624) (lf 30238247673863) (lf 30238247673863)) (node (lf 1531963) (lf 747686058359308302) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 9224281838754483224584) (lf 5973401673) (lf 5973401673)) (node (lf 2105599) (lf 945838390623223830) (lf 2105599) (lf 2105599))) (node (node (lf 15944730714125) (lf 9372026939125384740892) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548465) (lf 747686059164614682) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 9224263826554996965388) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 9224263834251578359834) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3408241) (lf 9224281855247157641254) (lf 4765048839)) (node (lf 11342766217) (lf 8043735279319965663286) (lf 11342766217) (lf 11342766217)) (node (lf 100344237589254090412032012) (lf 1107994370789785670) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 9224263827654508593166) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 7379517363785671557136) (lf 9076861042636729712710) (lf 25840603766799)) (node (lf 31339638579237) (lf 725164211529007112) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953392339) (lf 82472499068936) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056315) (lf 909835981346619412) (lf 2056315) (lf 2056315))) (node (node (lf 118208171532435) (lf 7526983236581629083676) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124077) (lf 1125988427059118094) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 78074720927756) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 7748542320551616135190) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870927) (lf 8043600158137004769310) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463857270853) (lf 747687708901818404) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 882783596853755918) (lf 14967070935) (lf 14967070935)) (node (lf 3227955) (lf 7748380198661611896868) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110512261177481) (lf 3244411) (lf 1107993268392067122) (lf 110512261177481)) (node (lf 11068532865974057410572) (lf 9150566947541339553850) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8707854109071898132676) (lf 1157560358258262098) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413527748780) (lf 909809593067159572) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 927837191354310794) (lf 6862891440528599253016) (lf 135254024044626) (lf 927837191354310794)) (node (lf 65424633258023) (lf 1157562552315494408) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544200349672429617172) (lf 90169080578056) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1144052860663513274) (lf 16778215444) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 119307280507017) (lf 6862972507520915324956) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091037) (lf 115459526115348) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 9076491715581447454732) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490065) (lf 8707601877799440515098) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627843072142) (lf 8043708244528061857822) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5839069255) (lf 141298384650278) (lf 5839069255) (lf 5839069255)) (node (lf 1056849) (lf 82472901722126) (lf 1056849) (lf 1056849)) (node (lf 3547567) (lf 107763145932836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1663115) (lf 3539327) (lf 15838576690) (lf 1663115)) (node (lf 11879702671) (lf 9372081008709192351820) (lf 11879702671) (lf 11879702671)) (node (lf 122609439695047) (lf 8707493781512778776584) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974449) (lf 1125984577425457172) (lf 1974449) (lf 1974449))) (node (node (lf 7674638256168252833928) (lf 7527055291976643887128) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655833) (lf 909815644810723340) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215052822) (lf 1125974681821003784) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093889002893577470046) (lf 8707601875600417259542) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 120407194837147) (lf 7896044218846057807900) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226783) (lf 141297310908438) (lf 12819226783) (lf 12819226783)) (node (lf 8191345281055680184474) (lf 9224119711366920847372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3244315) (lf 945840589646479386) (lf 3244315) (lf 3244315))) (node (node (lf 99517413531813) (lf 8043618180232095678508) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125765) (lf 141300532297778) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445732885817342951584) (lf 7748371179367729233934) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3293515) (lf 9076743930354720194596) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 13221601413) (lf 3318163) (lf 107763280150566) (lf 13221601413)) (node (lf 26940786663461) (lf 9371864822732938641460) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982156300482) (lf 1126007669787672644) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16712081577) (lf 1107963581577969678) (lf 16712081577) (lf 16712081577))) (node (node (lf 112710479093893) (lf 6862891436130552741904) (lf 135253084520516) (lf 112710479093893)) (node (lf 11879702673) (lf 141301337702433) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 945830694041583624) (lf 16174948559) (lf 16174948559)) (node (lf 135805995245751) (lf 115454224252948) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47830836371463) (lf 8043744270026546003992) (lf 47830836371463) (lf 47830836371463)) (node (lf 67624193450035) (lf 1157532865903755278) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901717) (lf 9224434961141814099976) (lf 8120901717) (lf 8120901717)) (node (lf 3162371) (lf 1125982378402398230) (lf 3162371) (lf 3162371))) (node (node (lf 85837127537679366701088780) (lf 6862963501421172195358) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1515681) (lf 891801247240732698) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 8707809035685718540300) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 9076707896060143026202) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133315338247) (lf 3506545) (lf 9224317884044176670758) (lf 40133315338247)) (node (lf 12416524425) (lf 9298140897932261146678) (lf 12416524425) (lf 12416524425)) (node (lf 130306155323595) (lf 1157554860163170378) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057823917) (lf 9224281842053018107918) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961448981879765196806) (lf 8043618164838932889616) (lf 9224480031222948347974) (lf 9961448981879765196806)) (node (lf 11363464596172608782372) (lf 882794046778015752) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 133605361377491) (lf 7305604282303086018568) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827243499579) (lf 1107994367903711252) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963857191877664914) (lf 8043492070646436053020) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107765) (lf 88521021014036) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278171) (lf 882782497342128140) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211529) (lf 8707809041183276679190) (lf 3211529) (lf 3211529))) (node (node (lf 52228882882575) (lf 7527109338470707314718) (lf 52228882882575) (lf 52228882882575)) (node (lf 178126521466949) (lf 891802896977936420) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038159) (lf 1062927584632930318) (lf 14967038159) (lf 14967038159)) (node (lf 3391797) (lf 9224119724561060380708) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900812294115631236) (lf 3375485) (lf 1062958370958917682) (lf 900812294115631236)) (node (lf 15906250925) (lf 9372080998813587701818) (lf 15906250925) (lf 15906250925)) (node (lf 8707854107422429315212) (lf 1157560360003092588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114456239) (lf 1107967979624251412) (lf 17114456239) (lf 17114456239))) (node (node (lf 26939175854089) (lf 8043483061248158040088) (lf 9224480052113669275756) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 725162012774154252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120960776315090) (lf 7748380183268449107976) (lf 120960776315090) (lf 120960776315090)) (node (lf 1144052310303523002) (lf 7231817313704694988822) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 972878685320454280) (lf 7379508363183486566428) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341883) (lf 2105364) (lf 8523341883) (lf 8523341883)) (node (lf 121510733373595) (lf 7453223273088327909388) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293461) (lf 747682203894595610) (lf 3293461) (lf 3293461))) (node (node (lf 270361) (lf 9298140884738121613342) (lf 270361) (lf 270361)) (node (lf 12027664488512367419398) (lf 1157536166049300518) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1827025) (lf 693632411296284686) (lf 1827025) (lf 1827025)) (node (lf 3260741) (lf 7748524313849688014884) (lf 3260741) (lf 3260741)))) (node (node (node (lf 42334217707533) (lf 878304192522305566) (lf 16778215474) (lf 42334217707533)) (node (lf 11745419407) (lf 9372081013107238862932) (lf 11745419407) (lf 11745419407)) (node (lf 122609439694991) (lf 6051171642093026263048) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023543) (lf 909817289648668692) (lf 2023543) (lf 2023543))) (node (node (lf 115459056910483) (lf 7896017195049270280216) (lf 115459056910483) (lf 115459056910483)) (node (lf 3825541145) (lf 1062938032141598732) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415255) (lf 107761266884616) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093889002893308837950) (lf 747680004871340054) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 120409073885339) (lf 9297996768450533867548) (lf 120409073885339) (lf 120409073885339)) (node (lf 516145) (lf 1157536164975558678) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 945832893065084940) (lf 6241869901) (lf 6241869901)) (node (lf 3375389) (lf 1125984577425653786) (lf 3375389) (lf 3375389))) (node (node (lf 1026919682631073957) (lf 8855419034664868462636) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 114912455614601) (lf 129753177489458) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941733) (lf 9224110705267177717774) (lf 1941733) (lf 1941733)) (node (lf 3490125) (lf 9224434976534976888868) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 1138821) (lf 3277139) (lf 891803990382493734) (lf 1138821)) (node (lf 30239321546759) (lf 8043618181331607306286) (lf 30239321546759) (lf 30239321546759)) (node (lf 14564270277) (lf 141303753916466) (lf 14564270277) (lf 14564270277)) (node (lf 15369543845) (lf 7748380186566983991310) (lf 15369543845) (lf 15369543845))) (node (node (lf 1207006484530167821) (lf 1144026468625399884) (lf 9224263857341322543172) (lf 1207006484530167821)) (node (lf 105015105872015) (lf 9298239996915272777818) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966972559) (lf 7453124191697502322696) (lf 14966972559) (lf 14966972559)) (node (lf 66528440148023) (lf 882796790993436692) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1243022086335823893) (lf 9371765728147973521432) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416639129) (lf 1125988426924900364) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 8707754990291166740488) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783935) (lf 8707610882799672016918) (lf 17114783935) (lf 17114783935))) (node (node (lf 6862900449933387776138) (lf 8043708243428550230044) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96718788214909369626001440) (lf 10805755926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 7748515293456293724172) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 9076680874462378754074) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 8707755006783841157158) (lf 2617319431)) (node (lf 10920724719606218129416) (lf 9297996782744185028662) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 59928820162635) (lf 1157536168196784198) (lf 59928820162635) (lf 59928820162635)) (node (lf 131956697792680) (lf 8707745986390446866446) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 7527046280383705464964) (lf 6862900443329807499280) (lf 111063962566726) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 137449759055994) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 6051207670890045292552) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371592886) (lf 891820483057057812) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10256777044239291965446) (lf 9298275989428408090648) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16845873339) (lf 1157536164438687758) (lf 16845873339) (lf 16845873339)) (node (lf 14564384981) (lf 6051171644292049518604) (lf 14564384981) (lf 14564384981)) (node (lf 3293443) (lf 9076680872263355498518) (lf 3293443) (lf 3293443))) (node (node (lf 990895282853224602) (lf 6715425577628246376478) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9445588753034933305504) (lf 1062938033081122842) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 135249326424076) (lf 6376087583) (lf 6376087583)) (node (lf 3375405) (lf 9224434971037418749978) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740061028098951421958) (lf 3424633) (lf 137450094542886) (lf 9740061028098951421958)) (node (lf 12550791307) (lf 8043699252721969889338) (lf 12550791307) (lf 12550791307)) (node (lf 130306960629963) (lf 1157562556744679498) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127590573) (lf 135249460641806) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113809185431691) (lf 9371864802941729341456) (lf 129755928952906) (lf 113809185431691)) (node (lf 12349513892) (lf 1062938031873163272) (lf 12349513892) (lf 12349513892)) (node (lf 8929206032956583854226) (lf 9224065665972369047560) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139105067229371) (lf 1107996566926999572) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 13745439023113) (lf 6862945485923151052828) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 141298384551956) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 1125976880844013580) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 135249997512726) (lf 3326221) (lf 3326221))) (node (node (lf 87421577519247) (lf 8855274911780210950174) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412670172896167502018) (lf 1157554857613033508) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587295) (lf 6051207674188580175886) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 1062939679261081636) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155211) (lf 3506557) (lf 13556596786) (lf 1155211)) (node (lf 15906349229) (lf 9298140910026889052236) (lf 15906349229) (lf 15906349229)) (node (lf 100948774286038799349235726) (lf 17249026170) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 882790193923571732) (lf 1974385) (lf 1974385))) (node (node (lf 82209907356971112272592904) (lf 7822131139562495524888) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135801968320663) (lf 1157515273583230988) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587159) (lf 882780298319118344) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792889672121417788) (lf 9076491721079005593622) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50031738740763) (lf 7379517370382741323804) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325111) (lf 725164212468531222) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356811) (lf 7231871351402665394188) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375385) (lf 8707610884998695272474) (lf 3375385) (lf 3375385))) (node (node (lf 1319057) (lf 7822230227550390878248) (lf 1319057) (lf 1319057)) (node (lf 117661570228418) (lf 17248337958) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105565) (lf 9076491716680959082510) (lf 2105565) (lf 2105565)) (node (lf 3457353) (lf 7748542328248197529636) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 11140481062) (lf 1597579)) (node (lf 10846928735012546469894) (lf 7527091336166825705524) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 50033081294923) (lf 1157536168062566468) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081637) (lf 9224119712466432475150) (lf 16712081637) (lf 16712081637))) (node (node (lf 112710479093899) (lf 5756068777307456864272) (lf 9224281871739832057924) (lf 112710479093899)) (node (lf 3288702993) (lf 9372063014101892137072) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 9224011622776840503304) (lf 7583965261) (lf 7583965261)) (node (lf 136905775538391) (lf 1062940778772611092) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 17044108140551) (lf 7822320290746845429784) (lf 17044108140551) (lf 17044108140551)) (node (lf 12416524441) (lf 725162012908371982) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571222) (lf 8707773004689676255240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056893) (lf 882787994900512790) (lf 1056893) (lf 1056893))) (node (node (lf 8043618171440365453450) (lf 9150566931048665137180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564833) (lf 1157562553255018518) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 8707754992490189996044) (lf 14832853197) (lf 14832853197)) (node (lf 3490079) (lf 8707755000186771390490) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3309933) (lf 8707773021182350671910) (lf 4764852231)) (node (lf 11879653543) (lf 9150503894947532996662) (lf 11879653543) (lf 11879653543)) (node (lf 59928551710733) (lf 13288874054) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 7748524301755060109326) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 6641584550441164013584) (lf 9076743949046417866822) (lf 1171471)) (node (lf 168229171789875) (lf 88519813005320) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823237144659) (lf 7453160220494521352200) (lf 185823237144659) (lf 185823237144659)) (node (lf 16712130777) (lf 13153894420) (lf 16712130777) (lf 16712130777))) (node (node (lf 118208171548823) (lf 6420178592157042720796) (lf 118208171548823) (lf 118208171548823)) (node (lf 16845856923) (lf 10805690382) (lf 16845856923) (lf 16845856923)) (node (lf 14564368585) (lf 7305550241306580729868) (lf 14564368585) (lf 14564368585)) (node (lf 3416479) (lf 8707754997987748134934) (lf 3416479) (lf 3416479))) (node (node (lf 17044242358287) (lf 8043591150937750011934) (lf 17044242358287) (lf 17044242358287)) (node (lf 1728707) (lf 1157560354500165658) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 738668406630416398) (lf 8523604047) (lf 8523604047)) (node (lf 3359023) (lf 7231871364596804927524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110510650499205) (lf 3539321) (lf 945863679390810162) (lf 110510650499205)) (node (lf 12483674250) (lf 8043708259921224646714) (lf 12483674250) (lf 12483674250)) (node (lf 114912724033677) (lf 14093918290) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135039063399366828) (lf 82466727706644) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 927828394321764490) (lf 5829873772398985314328) (lf 9224480033421971603530) (lf 927828394321764490)) (node (lf 34638307680295) (lf 9127862280) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995625029) (lf 7453223270889304653832) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204578660539) (lf 1108000964973576212) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107210760) (lf 8043555121041219354652) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 108862456250388) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 6125012663782550487052) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408145) (lf 7305649328194964455450) (lf 3408145) (lf 3408145))) (node (node (lf 8191075032088930599054) (lf 8043681222930297585694) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172895966150788) (lf 1157560355171254308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 761937) (lf 7305586271203111387150) (lf 761937) (lf 761937)) (node (lf 3473729) (lf 7453367401470543560740) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624270987) (lf 3441023) (lf 14093533234) (lf 13624270987)) (node (lf 1433647) (lf 9372026965513663807564) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 6051162634893771505672) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188794928) (lf 1062934181702746132) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 79724190736521) (lf 7379472332187444281368) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107986675685179542) (lf 882794047046451212) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 47834326425623) (lf 1062924286098292744) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513899808129212) (lf 7305649325995941199894) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1270064576834289691) (lf 7527109337371195686940) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819292335) (lf 747686058896179222) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855771) (lf 8707610877302113878028) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490073) (lf 882790193923768346) (lf 3490073) (lf 3490073))) (node (node (lf 160531650773029) (lf 9372026945722454507560) (lf 160531650773029) (lf 160531650773029)) (node (lf 12101460473106039095304) (lf 1157562554328760358) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1777825) (lf 7231862345302922264590) (lf 1777825) (lf 1777825)) (node (lf 3195211) (lf 9224281854147646013476) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 11074084997) (lf 3424599) (lf 7453367402570055188518) (lf 11074084997)) (node (lf 12215189671) (lf 7822257255745224917044) (lf 12215189671) (lf 12215189671)) (node (lf 181425459003467) (lf 13154656324) (lf 181425459003467) (lf 181425459003467)) (node (lf 16711983273) (lf 945833992576712718) (lf 16711983273) (lf 16711983273))) (node (node (lf 112710479126669) (lf 8043465042451602014224) (lf 9224317900536851087428) (lf 112710479126669)) (node (lf 7583703057) (lf 88520082333708) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 882780298318872584) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 107756703334420) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47830433718279) (lf 9371846792941266337816) (lf 47830433718279) (lf 47830433718279)) (node (lf 33539064487963) (lf 1157516373229092878) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901719) (lf 115457848393736) (lf 8120901719) (lf 8120901719)) (node (lf 2105597) (lf 1062931982679687190) (lf 2105597) (lf 2105597))) (node (node (lf 51129237069845) (lf 9372080982320913285148) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548449) (lf 1157516374034399258) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 7748542315054057996300) (lf 16980353237) (lf 16980353237)) (node (lf 3326245) (lf 7748542322750639390746) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3441009) (lf 8707809049979369701414) (lf 1122313)) (node (lf 11879653541) (lf 9371900852629469298742) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 1126008769299300422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639371844329504812) (lf 7748542316153569624078) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 43432789811215) (lf 9371765723749927010320) (lf 9224434995226674561094) (lf 43432789811215)) (node (lf 33538661834789) (lf 738678858701897736) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605092925651) (lf 9224047651573859532808) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827377979483) (lf 945864778902454292) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118209782145171) (lf 7600770212876601507868) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124061) (lf 1157562552718147598) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 738667307118788620) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 8707773012386257649686) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915343) (lf 9150404802561591132190) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463857270853) (lf 1157516374705487908) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070927) (lf 891790796242714638) (lf 14967070927) (lf 14967070927)) (node (lf 3277107) (lf 8707610890496253411364) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261243017) (lf 3277179) (lf 1126007667169984562) (lf 110512261243017)) (node (lf 90673421238059478307602444) (lf 9298140900131284402234) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 1157562557281550418) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734799) (lf 945838390622994452) (lf 17114734799) (lf 17114734799))) (node (node (lf 1187857) (lf 7379400274593406222360) (lf 137453047332946) (lf 1187857)) (node (lf 65424633258007) (lf 725157614727577612) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307530437) (lf 9224110701968642834440) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372081034555501002938) (lf 6051225692985136201750) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 972865490711134344) (lf 7379481341585722294300) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228341815) (lf 129753177489428) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139091) (lf 9224065668171392303116) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522833) (lf 90170288537626) (lf 3522833) (lf 3522833))) (node (node (lf 1318945) (lf 8043744273325080887326) (lf 1318945) (lf 1318945)) (node (lf 47833655336967) (lf 882796797234806822) (lf 47833655336967) (lf 47833655336967)) (node (lf 106390194915959185433296928) (lf 9076473702282449567758) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178821) (lf 9076680879959936892964) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155085) (lf 878288799225069596) (lf 1108015258624950322) (lf 1155085)) (node (lf 1450159) (lf 9372026966613175435342) (lf 1450159) (lf 1450159)) (node (lf 13893198023) (lf 76974940848136) (lf 13893198023) (lf 13893198023)) (node (lf 16846348531) (lf 747687700647411732) (lf 16846348531) (lf 16846348531))) (node (node (lf 10403111059) (lf 8043564126041450856472) (lf 10403111059) (lf 10403111059)) (node (lf 8120639543) (lf 1157536164304470028) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 7305793433487435923464) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093889002893577470014) (lf 90170020102166) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 102814874558611) (lf 8043618171436002656284) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325151) (lf 882794047717539862) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675162) (lf 882782497342373900) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277083) (lf 1062934181702942746) (lf 3277083) (lf 3277083))) (node (node (lf 95119098552453) (lf 8043699245025388494892) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512069) (lf 111061479538738) (lf 13490512069) (lf 13490512069)) (node (lf 1990885) (lf 8707601871202370748430) (lf 1990885) (lf 1990885)) (node (lf 3342667) (lf 9224317882944665042980) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 13221798021) (lf 3375457) (lf 9076680881059448520742) (lf 13221798021)) (node (lf 31338833174565) (lf 8043744285419708792884) (lf 31338833174565) (lf 31338833174565)) (node (lf 927853687049044106) (lf 1157562556342026308) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16174882985) (lf 1125977980355887118) (lf 16174882985) (lf 16174882985))) (node (node (lf 112711552835717) (lf 7379400270195359711248) (lf 137452107808836) (lf 112711552835717)) (node (lf 11879686313) (lf 141303082745889) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 9126969352) (lf 14027448465) (lf 14027448465)) (node (lf 140204310192311) (lf 129749620244500) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447049751) (lf 8855419023669752184856) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624193450011) (lf 891801246435426318) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 135249057988616) (lf 5973385241) (lf 5973385241)) (node (lf 3195139) (lf 7305793441184017317910) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280084) (lf 7527046288075924013086) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105529) (lf 909815645750247450) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 115458116829196) (lf 16980353181) (lf 16980353181)) (node (lf 3424553) (lf 115459056353306) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541666230281) (lf 3539313) (lf 129753513033766) (lf 22541666230281)) (node (lf 6789194545579406164104) (lf 9372026953419035902006) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724082829) (lf 13557309514) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091597) (lf 8707809036785230168078) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961593097067841052678) (lf 7822320286348798918672) (lf 8707809069770579001418) (lf 9961593097067841052678)) (node (lf 11363464596172608667668) (lf 891801246032773128) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 133605092909203) (lf 7748326140072920563720) (lf 133605092909203) (lf 133605092909203)) (node (lf 1702428837122097210) (lf 1126008766681628692) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 963870386017198226) (lf 8855148809891132719132) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094009373) (lf 141297579147284) (lf 4094009373) (lf 4094009373)) (node (lf 51133398212635) (lf 909804095509004300) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293449) (lf 115458787917846) (lf 3293449) (lf 3293449))) (node (node (lf 86441664234464075638292494) (lf 7600896314765679738910) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 117111747322053) (lf 909817295487451172) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 9529622542) (lf 17114587351) (lf 17114587351)) (node (lf 3424565) (lf 882795691481907236) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900812294652502148) (lf 3391869) (lf 13288128562) (lf 900812294652502148)) (node (lf 12684992677) (lf 9371864833728054919240) (lf 12684992677) (lf 12684992677)) (node (lf 8707854109071898083468) (lf 1126029660020228204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17047617742) (lf 1125982378402168852) (lf 17047617742) (lf 17047617742))) (node (node (lf 26939175837705) (lf 6641539518842936737816) (lf 137455463252086) (lf 26939175837705)) (node (lf 101717107859607) (lf 1157507577001721868) (lf 101717107859607) (lf 101717107859607)) (node (lf 118761551708356) (lf 8707610875103090622472) (lf 118761551708356) (lf 118761551708356)) (node (lf 2072701) (lf 7305604289999667413014) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 7822230220953321111580) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 135250735710228) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139035) (lf 7748371178268217606156) (lf 138003542139035) (lf 138003542139035)) (node (lf 3326229) (lf 7231871359099246788634) (lf 3326229) (lf 3326229))) (node (node (lf 270353) (lf 9371927861033094037534) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 945847192018108454) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 7305604285601620901902) (lf 2105567) (lf 2105567)) (node (lf 3293509) (lf 8707755005684329529380) (lf 3293509) (lf 3293509)))) (node (node (node (lf 42334217805837) (lf 981891931754414110) (lf 1126035154961088562) (lf 42334217805837)) (node (lf 1433767) (lf 9150666042126304673878) (lf 1433767) (lf 1433767)) (node (lf 13893197967) (lf 6124958618387998687240) (lf 13893197967) (lf 13893197967)) (node (lf 8523817079) (lf 945846087204503572) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004497941) (lf 8043591147639215128600) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639529) (lf 1157554856002420748) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 9076680864566774104072) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816759) (lf 7231871356900223533078) (lf 17114816759) (lf 17114816759))) (node (node (lf 102815008776339) (lf 9371783744745506291740) (lf 102815008776339) (lf 102815008776339)) (node (lf 499769) (lf 945844442500841494) (lf 499769) (lf 499769)) (node (lf 8389369947) (lf 9395650572) (lf 8389369947) (lf 8389369947)) (node (lf 3391773) (lf 7305793443383040573466) (lf 3391773) (lf 3391773))) (node (node (lf 1026915284316102788) (lf 9298140892434703007788) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14564270279) (lf 141303082745906) (lf 14564270279) (lf 14564270279)) (node (lf 1876165) (lf 747675606824828942) (lf 1876165) (lf 1876165)) (node (lf 3457359) (lf 135250937036836) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 1204357) (lf 3293523) (lf 909818389160411174) (lf 1204357)) (node (lf 3691323431) (lf 9297996778346138517550) (lf 3691323431) (lf 3691323431)) (node (lf 13490495625) (lf 137449758998578) (lf 13490495625) (lf 13490495625)) (node (lf 974919) (lf 8707610878401625505806) (lf 974919) (lf 974919))) (node (node (lf 95117487743115) (lf 981901280086278228) (lf 7748542345840383574084) (lf 95117487743115)) (node (lf 12819226791) (lf 9372026973210245202010) (lf 12819226791) (lf 12819226791)) (node (lf 8191291231262545068174) (lf 7748272096877392019464) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800631) (lf 891803990382395412) (lf 8523800631) (lf 8523800631))) (node (node (lf 1243039680132481045) (lf 7379535382582227583000) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16711622839) (lf 1157562552583929868) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 108860778528776) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099733975230) (lf 91269531746326) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8043492070650799079562) (lf 8043735265026314502172) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564861) (lf 17248206870) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 107761535320076) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 9224254827052323602458) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 108862791794726) (lf 4764803079)) (node (lf 97318121824421) (lf 9371846809433940754486) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710789) (lf 945864784204152902) (lf 59928551710789) (lf 59928551710789)) (node (lf 136354744303784) (lf 107761669537806) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 7527046286980976582794) (lf 7379409277394614468624) (lf 9076707920249398837318) (lf 7527046286980976582794)) (node (lf 32439284441139) (lf 725156514947497992) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 6124994647185017716744) (lf 1728595) (lf 1728595)) (node (lf 1144050111280234678) (lf 909834881834975252) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 87421443301523) (lf 9372080980121890029592) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819325083) (lf 945844441963970574) (lf 12819325083) (lf 12819325083)) (node (lf 14564384969) (lf 6124958620587021942796) (lf 14564384969) (lf 14564384969)) (node (lf 3318163) (lf 9224254824853300346902) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939724) (lf 7379508364282998194206) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1614019) (lf 10805788698) (lf 1614019) (lf 1614019)) (node (lf 6376054863) (lf 137448349712396) (lf 6376054863) (lf 6376054863)) (node (lf 3391789) (lf 135250265948186) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205143287027277830) (lf 3449251) (lf 9224480013630762303526) (lf 9740205143287027277830)) (node (lf 12483674284) (lf 9298077849736501100602) (lf 12483674284) (lf 12483674284)) (node (lf 121509793849485) (lf 1062964971585765458) (lf 121509793849485) (lf 121509793849485)) (node (lf 130307497500845) (lf 137448483930126) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113811198713999) (lf 8043708236831480463376) (lf 9076861044835752968266) (lf 113811198713999)) (node (lf 12617949348) (lf 1157554855733985288) (lf 12617949348) (lf 12617949348)) (node (lf 8929206034056095482002) (lf 738665109035188232) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139105067032763) (lf 1126010965704917012) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 31337759301641) (lf 7379454319987958022172) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107357) (lf 10804936724) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195803) (lf 6124994649384040972300) (lf 67626341195803) (lf 67626341195803)) (node (lf 3211535) (lf 6125057707475405668378) (lf 3211535) (lf 3211535))) (node (node (lf 105014031999119) (lf 9150422816960100646942) (lf 105014031999119) (lf 105014031999119)) (node (lf 7822338331541218279556) (lf 11007172644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778333) (lf 6124994650483552600078) (lf 778333) (lf 778333)) (node (lf 3375425) (lf 1107975676205875236) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624254603) (lf 3539325) (lf 1107996566926999602) (lf 13624254603)) (node (lf 15906218125) (lf 9371927886321861476428) (lf 15906218125) (lf 15906218125)) (node (lf 12322848423588720590862) (lf 1157562559697469558) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1657395039200706608) (lf 891797393312530452) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 82209907429036952849072140) (lf 8043492068447412797464) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 855785096552431766) (lf 747686058225090572) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426915254295) (lf 891787497708077064) (lf 65426915254295) (lf 65426915254295)) (node (lf 14020102025498287898684) (lf 6125057705276382412822) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1270046982769180699) (lf 8043600157037493141532) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325103) (lf 1157509776696098838) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 7305658327697637818380) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408153) (lf 91269800181786) (lf 3408153) (lf 3408153))) (node (node (lf 1351717) (lf 7379517376979811090472) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1107976778603741222) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 9224065669270903930894) (lf 1810593) (lf 1810593)) (node (lf 3490121) (lf 8707773020082839044132) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 1107976775717503014) (lf 1597587)) (node (lf 100617059377319) (lf 7896026217641687826484) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486237360290627659) (lf 945863684692525124) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16175112393) (lf 882783596854001678) (lf 16175112393) (lf 16175112393))) (node (node (lf 112711552835723) (lf 5829855753602429288464) (lf 8707809066472044118084) (lf 112711552835723)) (node (lf 7583703085) (lf 9372081028500401651824) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 675614712372822024) (lf 5436448785) (lf 5436448785)) (node (lf 136905775538359) (lf 11140382740) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 30238650343447) (lf 7896107267041817853976) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622825) (lf 725164211931660302) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 111059801817096) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056889) (lf 891795194289471510) (lf 1056889) (lf 1056889))) (node (node (lf 8043618172539877081226) (lf 9298140883638609985564) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2105535) (lf 738678859909857306) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 108861046964236) (lf 16980353243) (lf 16980353243)) (node (lf 3178789) (lf 108861986488346) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 111061815083046) (lf 2617434119)) (node (lf 101716168335497) (lf 9371864823832450269238) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162629) (lf 13288611910) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 8707754993589701623822) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 17043571204103) (lf 8043564121643404345360) (lf 9224317901636362715206) (lf 17043571204103)) (node (lf 168229171806259) (lf 141296371138568) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823505580115) (lf 7748308125674411048968) (lf 185823505580115) (lf 185823505580115)) (node (lf 16712130745) (lf 1107993268392067092) (lf 16712130745) (lf 16712130745))) (node (node (lf 118209782161559) (lf 6862900449926877265948) (lf 118209782161559) (lf 118209782161559)) (node (lf 1126004373065261210) (lf 17248141326) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885013) (lf 7453124193896525578252) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 108861718052886) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870935) (lf 6863008537417445982238) (lf 34636696870935) (lf 34636696870935)) (node (lf 1613893) (lf 1125988427864424474) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 747675606019375118) (lf 6375989279) (lf 6375989279)) (node (lf 3162419) (lf 7305658340891777351716) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 1062957271447273522) (lf 92919001391241)) (node (lf 1417261) (lf 8043744288718243676218) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 17248698450) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994217999302828) (lf 882787994900283412) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 927837190414786698) (lf 6198808653873847435288) (lf 129756465823826) (lf 927837190414786698)) (node (lf 65425170161715) (lf 17248092168) (lf 65425170161715) (lf 65425170161715)) (node (lf 46734814781461) (lf 7748371176069194350600) (lf 46734814781461) (lf 46734814781461)) (node (lf 138005018534075) (lf 15838576660) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 84628054252200188107194376) (lf 9297933718055750565916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 141300532297748) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 7305604284502109274124) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440913) (lf 7453223280784909303834) (lf 3440913) (lf 3440913))) (node (node (lf 8191210140627843104918) (lf 8043699237328807100446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 1157562554194542628) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 7453160223793056235534) (lf 729169) (lf 729169)) (node (lf 3506497) (lf 7748515306650433257508) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1269899) (lf 3473791) (lf 1108000964973576242) (lf 1269899)) (node (lf 11142112670088899641358) (lf 9298276018015710412876) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448519) (lf 6124949611188743929864) (lf 14027448519) (lf 14027448519)) (node (lf 1974509) (lf 10334978068) (lf 1974509) (lf 1974509))) (node (node (lf 7674638256168252850316) (lf 7527046284777389129752) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9076653869361651826838) (lf 1157532865769537548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 9127215112) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153060608667254972) (lf 7453223278585886048278) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 87421711769747) (lf 7600896313666168111132) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292319) (lf 1157516373765963798) (lf 12819292319) (lf 12819292319)) (node (lf 138003407790235) (lf 91268860657676) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522841) (lf 891797393312727066) (lf 3522841) (lf 3522841))) (node (node (lf 160532187643941) (lf 9372080988917983051816) (lf 160532187643941) (lf 160532187643941)) (node (lf 12101460473106039078920) (lf 107762944606258) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105553) (lf 7305649321597894688782) (lf 2105553) (lf 2105553)) (node (lf 3244363) (lf 8707809048879858073636) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 13221568645) (lf 3539287) (lf 7748515307749944885286) (lf 13221568645)) (node (lf 12215238823) (lf 8043618184630142189620) (lf 12215238823) (lf 12215238823)) (node (lf 181425459019851) (lf 17248583748) (lf 181425459019851) (lf 181425459019851)) (node (lf 15369576617) (lf 1062927584633176078) (lf 15369576617) (lf 15369576617))) (node (node (lf 112711552868493) (lf 5829873768000938803216) (lf 129755526299716) (lf 112711552868493)) (node (lf 11879702701) (lf 88520216551438) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 891787497707831304) (lf 14027448525) (lf 14027448525)) (node (lf 140204310421719) (lf 108856349179924) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47832447000599) (lf 9371864807339775852568) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624059232283) (lf 88520215904270) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 129751499767816) (lf 5973401625) (lf 5973401625)) (node (lf 2105593) (lf 10066739222) (lf 2105593) (lf 2105593))) (node (node (lf 33537051025421) (lf 6862945487022662680606) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105533) (lf 88521021210650) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 111060070252556) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 8707773014585280905242) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271623) (lf 3457393) (lf 115459861659686) (lf 13745036271623)) (node (lf 12416524453) (lf 8043744286519220420662) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114897932) (lf 945866983227408458) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639378441399271468) (lf 111060204470286) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43433863553039) (lf 7379535378184181071888) (lf 135253218738246) (lf 43433863553039)) (node (lf 29140480991253) (lf 747686057956655112) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211795902611) (lf 6125012661583527231496) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827377979451) (lf 1062958370958917652) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782210711) (lf 7822131141761518780444) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107771) (lf 88520752545812) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 747674506507747340) (lf 16711884953) (lf 16711884953)) (node (lf 3383707) (lf 111060741341206) (lf 3383707) (lf 3383707))) (node (node (lf 52231030431771) (lf 9371765731446508404766) (lf 52231030431771) (lf 52231030431771)) (node (lf 178125984563269) (lf 90170758414372) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587355) (lf 909805195020632078) (lf 17114587355) (lf 17114587355)) (node (lf 3309875) (lf 91270471270436) (lf 3309875) (lf 3309875)))) (node (node (node (lf 756688309946753156) (lf 3309947) (lf 909835981346619442) (lf 756688309946753156)) (node (lf 11879686309) (lf 9371927876426256826426) (lf 11879686309) (lf 11879686309)) (node (lf 8707800064226900869260) (lf 15839010924) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114734767) (lf 1062931982679457812) (lf 17114734767) (lf 17114734767))) (node (node (lf 9346855575561) (lf 7526974227183351070744) (lf 9224480037820018114642) (lf 9346855575561)) (node (lf 65424633159703) (lf 88520081440780) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330785989) (lf 747672308289945608) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144052860663316666) (lf 6125012669280108625942) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 972878685320454294) (lf 8043564128240474112028) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228341807) (lf 141303082745876) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 6125057699778824273932) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178773) (lf 9076536759274302636058) (lf 3178773) (lf 3178773))) (node (node (lf 270367) (lf 8855419026968287068190) (lf 270367) (lf 270367)) (node (lf 4899528711) (lf 891803996489564198) (lf 4899528711) (lf 4899528711)) (node (lf 1827037) (lf 6051225688587089690638) (lf 1827037) (lf 1827037)) (node (lf 3195205) (lf 9224254832549881741348) (lf 3195205) (lf 3195205)))) (node (node (node (lf 24740957921293) (lf 878304192388087836) (lf 1126029657402867762) (lf 24740957921293)) (node (lf 11879702695) (lf 9372081009808703979598) (lf 11879702695) (lf 11879702695)) (node (lf 113813078204559) (lf 639585915219591176) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 90163309215764) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 6715425574329711493144) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 945844441829752844) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 7453367386077380771848) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457138711704186634616894) (lf 9076536757075279380502) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120407060603027) (lf 8855274910680699322396) (lf 120407060603027) (lf 120407060603027)) (node (lf 516157) (lf 891801246972297238) (lf 516157) (lf 516157)) (node (lf 9224371956933029609626) (lf 891789696731332620) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293467) (lf 10335174682) (lf 3293467) (lf 3293467))) (node (node (lf 125905692598437) (lf 9150503889449974857772) (lf 125905692598437) (lf 125905692598437)) (node (lf 110514274869385) (lf 141300800766002) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 90169483231246) (lf 1876163) (lf 1876163)) (node (lf 3391821) (lf 129753378816036) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 882795696314450053) (lf 3408225) (lf 9224254833649393369126) (lf 882795696314450053)) (node (lf 22542605918217) (lf 9372026952319524274228) (lf 22542605918217) (lf 22542605918217)) (node (lf 981896882577490058) (lf 909835981346619425) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16711753897) (lf 7305793436785970806798) (lf 16711753897) (lf 16711753897))) (node (node (lf 112711552966797) (lf 7822122127965194256400) (lf 9224480030123436720196) (lf 112711552966797)) (node (lf 11879686289) (lf 1319041) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 1107960283042840584) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371822294) (lf 409620) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10256632915856673923078) (lf 9371927857734559154200) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 67623924949019) (lf 909805195020738574) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901705) (lf 137448081276936) (lf 8120901705) (lf 8120901705)) (node (lf 3227907) (lf 7453367393773962166294) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 8043555122140730982430) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 1157536165243994138) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 9076743917160580661260) (lf 6376087639) (lf 6376087639)) (node (lf 3457321) (lf 9076743924857162055706) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 9076861025044543668262) (lf 40133852274697)) (node (lf 12550791341) (lf 9372062982216054931510) (lf 12550791341) (lf 12550791341)) (node (lf 121509793849541) (lf 1107996569813041226) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091565) (lf 115458251046926) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105863934074886) (lf 7896107262643771342864) (lf 115462277578826) (lf 9961593105863934074886)) (node (lf 103366442524836) (lf 909815644542287880) (lf 103366442524836) (lf 103366442524836)) (node (lf 8929206034056162730178) (lf 8707556831907562078216) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1702429936633724986) (lf 945866977925742612) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 963870386419859607) (lf 9150296715071022415900) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107757) (lf 90170758299668) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978075) (lf 945832893064839180) (lf 67626206978075) (lf 67626206978075)) (node (lf 3178765) (lf 129752439291926) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572614550798358) (lf 7822257243650597011486) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125907840344261) (lf 945846092506480676) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038111) (lf 1107963581577723918) (lf 14967038111) (lf 14967038111)) (node (lf 3359031) (lf 891802890870865956) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900812294652559497) (lf 3416479) (lf 1107994367903711282) (lf 900812294652559497)) (node (lf 11611185293) (lf 9372026963314640552008) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 1157562559026380908) (lf 1695823) (lf 1695823)) (node (lf 17047617710) (lf 738675003700232212) (lf 17047617710) (lf 17047617710))) (node (node (lf 44531361882121) (lf 6862900447727854010392) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 725164211797442572) (lf 135802102669479) (lf 135802102669479)) (node (lf 120960574963908) (lf 91268592222216) (lf 120960574963908) (lf 120960574963908)) (node (lf 68727732019293) (lf 7453178242589612261398) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 32437673631771) (lf 8043591149838238384156) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 141303753916436) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 90169349013516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 7305658335394219212826) (lf 3211543) (lf 3211543))) (node (node (lf 1319071) (lf 9372026940224896368670) (lf 1319071) (lf 1319071)) (node (lf 963883583378350274) (lf 1062940782329954342) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1826977) (lf 7453178238191565750286) (lf 1826977) (lf 1826977)) (node (lf 3342661) (lf 108862657576996) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1206988891270283277) (lf 954870334661230632) (lf 7453376426261984362564) (lf 1206988891270283277)) (node (lf 12819226767) (lf 9372026971011221946454) (lf 12819226767) (lf 12819226767)) (node (lf 14966972615) (lf 639585917232857096) (lf 14966972615) (lf 14966972615)) (node (lf 69827109511255) (lf 11006148628) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46731190542357) (lf 9150395792063801491480) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 10805673996) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 9224254817156718952456) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114816735) (lf 7305658333195195957270) (lf 17114816735) (lf 17114816735))) (node (node (lf 120407194820755) (lf 8043681221830785957916) (lf 120407194820755) (lf 120407194820755)) (node (lf 499761) (lf 1157540563022135318) (lf 499761) (lf 499761)) (node (lf 6241869853) (lf 1125976880844259340) (lf 6241869853) (lf 6241869853)) (node (lf 3440925) (lf 7453367395972985421850) (lf 3440925) (lf 3440925))) (node (node (lf 1026919682362613892) (lf 9372026947921477763116) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119310502125705) (lf 1318962) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876133) (lf 7231871352502177021966) (lf 1876133) (lf 1876133)) (node (lf 3539279) (lf 137449960325156) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 1597573) (lf 3342675) (lf 945847186716246054) (lf 1597573)) (node (lf 2751782919) (lf 9371783754641110941742) (lf 2751782919) (lf 2751782919)) (node (lf 7969930299079227113608) (lf 891820489163980868) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 974887) (lf 91268994875406) (lf 974887) (lf 974887))) (node (node (lf 112709673787531) (lf 1144046259834699888) (lf 111063828348996) (lf 112709673787531)) (node (lf 11745419407) (lf 9298276025712291807322) (lf 11745419407) (lf 11745419407)) (node (lf 5436465169) (lf 8707502788712033533960) (lf 5436465169) (lf 5436465169)) (node (lf 69826975031351) (lf 909818389160312852) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1243039680132513813) (lf 8043618169236979400728) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416622761) (lf 88520215658510) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 9076689871766028861448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105473) (lf 9076545764274534137878) (lf 2105473) (lf 2105473))) (node (node (lf 8043618172539944263826) (lf 8043744272225569259548) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564857) (lf 1157560354231730198) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 9076680866765797359628) (lf 8389369885) (lf 8389369885)) (node (lf 3408159) (lf 7453376403172240179226) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3539297) (lf 9076689888258703278118) (lf 1543626759)) (node (lf 92919941079177) (lf 7896125297933001785398) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 1157540566243360838) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355549610152) (lf 9076680867865308987406) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 7527046286980775231620) (lf 7526983229984559317008) (lf 9224281872839343685702) (lf 7527046286980775231620)) (node (lf 1378133375436881971) (lf 1157502079175065608) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 50033618231379) (lf 7231799291609604079624) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259286072) (lf 945863679390810132) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 100615582834835) (lf 6198817663272125448220) (lf 100615582834835) (lf 100615582834835)) (node (lf 16845889723) (lf 1062938032275816462) (lf 16845889723) (lf 16845889723)) (node (lf 16711885015) (lf 639588116256112652) (lf 16711885015) (lf 16711885015)) (node (lf 3326211) (lf 7453376400973216923670) (lf 3326211) (lf 3326211))) (node (node (lf 990895282853224588) (lf 7822230222052832739358) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1630403) (lf 17248239642) (lf 1630403) (lf 1630403)) (node (lf 8523604055) (lf 675618010907705358) (lf 8523604055) (lf 8523604055)) (node (lf 3457325) (lf 137449289236506) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205152083120300038) (lf 3473785) (lf 891820483057057842) (lf 9740205152083120300038)) (node (lf 11678351498) (lf 9371864826031473524794) (lf 11678351498) (lf 11678351498)) (node (lf 130305886871693) (lf 1157554860700041298) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 738672804676943892) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113811198828687) (lf 9372026932528314974224) (lf 135253487173706) (lf 113811198828687)) (node (lf 103366442524836) (lf 9127075848) (lf 103366442524836) (lf 103366442524836)) (node (lf 1744981) (lf 7231862342004387381256) (lf 1744981) (lf 1744981)) (node (lf 140204578857179) (lf 1062964968028782612) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 84626873552489231146975240) (lf 8043537106642709839900) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091067) (lf 17247387668) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694859) (lf 7305586270103599759372) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244303) (lf 738675004639838234) (lf 3244303) (lf 3244303))) (node (node (lf 122606218043535) (lf 9297996769550045495326) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412634141899923931268) (lf 17248321572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778329) (lf 675618012786769934) (lf 778329) (lf 778329)) (node (lf 3408193) (lf 1125990074983792676) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10403045515) (lf 3359103) (lf 1126010965704917042) (lf 10403045515)) (node (lf 130303739076749) (lf 9150666036628746534988) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300615) (lf 630578715964833800) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132188794928) (lf 909811792090447892) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849072136) (lf 6641584554839210524696) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974287311014) (lf 1157516373094875148) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232641470487) (lf 909801896485994504) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067180253) (lf 738672805616582678) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1270064574955225115) (lf 9371765730346996776988) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819325087) (lf 738678859641421846) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 7453232280287582666764) (lf 138003407855819) (lf 138003407855819)) (node (lf 3424537) (lf 9076545766473557393434) (lf 3424537) (lf 3424537))) (node (node (lf 29140078370853) (lf 9371765736944066543656) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 1157560355305472038) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777873) (lf 6125057700878335901710) (lf 1777873) (lf 1777873)) (node (lf 3539273) (lf 111061680865316) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 106662426919044) (lf 3539285) (lf 1125991174495420454) (lf 106662426919044)) (node (lf 100067236446375) (lf 8855256909476329340980) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486237360290627659) (lf 1157540566109143108) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16175112361) (lf 891790796242960398) (lf 16175112361) (lf 16175112361))) (node (node (lf 95117487743109) (lf 7379382255796850196496) (lf 115461874925636) (lf 95117487743109)) (node (lf 3288670225) (lf 9372081032898448162936) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 738665108095533064) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672215) (lf 1107976775717404692) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47830836387863) (lf 8043681219631762702360) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622809) (lf 738678859104550926) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 9076707886164538376200) (lf 5973401685) (lf 5973401685)) (node (lf 1056881) (lf 909809593067388950) (lf 1056881) (lf 1056881))) (node (node (lf 1286173) (lf 9371927859933582409756) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 1157515274522755098) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 9076689873965052117004) (lf 14832853149) (lf 14832853149)) (node (lf 3260709) (lf 9076689881661633511450) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3375473) (lf 9076707902657212792870) (lf 4764917767)) (node (lf 12416524455) (lf 7822347328837284118582) (lf 12416524455) (lf 12416524455)) (node (lf 59928551661581) (lf 17248600134) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 108861181181966) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43431850270727) (lf 7379508356586416799760) (lf 129755660517446) (lf 43431850270727)) (node (lf 1482805) (lf 725162012505718792) (lf 1482805) (lf 1482805)) (node (lf 185823505596499) (lf 8707538817509052563464) (lf 185823505596499) (lf 185823505596499)) (node (lf 1153058410315055288) (lf 1126007667169984532) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 100615985488019) (lf 7379409283991684235292) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094124085) (lf 1107974028549603342) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 7748272099076415275020) (lf 14564368537) (lf 14564368537)) (node (lf 3482023) (lf 9224263832052555104278) (lf 3482023) (lf 3482023))) (node (node (lf 52228882915351) (lf 7527091324072197799966) (lf 52228882915351) (lf 52228882915351)) (node (lf 46734412161093) (lf 1157562553523453978) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 78068681179150) (lf 8523603999) (lf 8523603999)) (node (lf 3195187) (lf 7453232293481722200100) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 13153894450) (lf 110511187435657)) (node (lf 59926403915789) (lf 8855419042361449857082) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629901) (lf 1108000967859552338) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399170220) (lf 891795194289242132) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 927837191354318991) (lf 6641530511643681980440) (lf 9076861049233799479378) (lf 927837191354318991)) (node (lf 30239992635415) (lf 1125988426656464904) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200349672429731860) (lf 8707601867903835865096) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144052860663513306) (lf 16509747220) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 101715094462601) (lf 6715398554930970476572) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091053) (lf 111061479538708) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 84671790792716) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457297) (lf 7748371185964799000602) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627843104910) (lf 9371864810638310735902) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302198343) (lf 91270270042150) (lf 5302198343) (lf 5302198343)) (node (lf 1056857) (lf 7748308128972945932302) (lf 1056857) (lf 1056857)) (node (lf 3522881) (lf 8707745998485074772004) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624369291) (lf 3506559) (lf 1126015363751493682) (lf 13624369291)) (node (lf 11879702695) (lf 9372062994310682837068) (lf 11879702695) (lf 11879702695)) (node (lf 114912858267791) (lf 630578717978099720) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974481) (lf 1107970178647539732) (lf 1974481) (lf 1974481))) (node (node (lf 7674638256168252850312) (lf 7379481339386699038744) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107989974220062870) (lf 891801246301208588) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038939215151126) (lf 1107960283043086344) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 7748371183765775745046) (lf 2089087) (lf 2089087))) (node (node (lf 102815008792731) (lf 7822257242551085383708) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325175) (lf 88520752775190) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 9076545758776975998988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195163) (lf 909811792090644506) (lf 3195163) (lf 3195163))) (node (node (lf 160532187676709) (lf 9371765739143089799212) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455614661) (lf 108862456250418) (lf 114912455614661) (lf 114912455614661)) (node (lf 1712289) (lf 7453223274187839537166) (lf 1712289) (lf 1712289)) (node (lf 3260747) (lf 115459727441956) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 11074117765) (lf 3391835) (lf 8707745999584586399782) (lf 11074117765)) (node (lf 1384489) (lf 7822338320538517733428) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 1157560357318737988) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081609) (lf 9529868302) (lf 16712081609) (lf 16712081609))) (node (node (lf 95118293049477) (lf 6641530507245635469328) (lf 9076861041537218084932) (lf 95118293049477)) (node (lf 11879702697) (lf 10805583892) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 909801896485748744) (lf 14027448521) (lf 14027448521)) (node (lf 140204310421687) (lf 111055640870932) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30238650327047) (lf 8043708241229526974488) (lf 30238650327047) (lf 30238650327047)) (node (lf 34638576115739) (lf 882794047180668942) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973385289) (lf 9076861008551869251592) (lf 5973385289) (lf 5973385289)) (node (lf 2105585) (lf 1107967979624480790) (lf 2105585) (lf 2105585))) (node (node (lf 51129237069837) (lf 8043537107742221467678) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515697) (lf 882794047985975322) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 9076707888363561631756) (lf 16980353229) (lf 16980353229)) (node (lf 3309863) (lf 111061009776666) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541129293831) (lf 3482023) (lf 9076743931454231822374) (lf 22541129293831)) (node (lf 11342749833) (lf 8855419040162426601526) (lf 11342749833) (lf 11342749833)) (node (lf 114912724082885) (lf 1157540566511796298) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091621) (lf 9076707889463073259534) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43433863667727) (lf 7896044212248988041232) (lf 137452242026566) (lf 43433863667727)) (node (lf 33538661720085) (lf 88519813251080) (lf 33538661720085) (lf 33538661720085)) (node (lf 133604958691475) (lf 7231817306008113594376) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727731871803) (lf 13288128532) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 819742003801809042) (lf 7895918118056491204636) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094074909) (lf 141297310679060) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 76969169551372) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 9076707893861119770646) (lf 3178761) (lf 3178761))) (node (node (lf 34636696838159) (lf 7379535385880762466334) (lf 34636696838159) (lf 34636696838159)) (node (lf 178126521434181) (lf 882795697723179044) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070879) (lf 945833992576466958) (lf 14967070879) (lf 14967070879)) (node (lf 3326259) (lf 9076545771971115532324) (lf 3326259) (lf 3326259)))) (node (node (node (lf 900803498022609028) (lf 3342715) (lf 945864778902454322) (lf 900803498022609028)) (node (lf 11879686285) (lf 9372026955618059157562) (lf 11879686285) (lf 11879686285)) (node (lf 8707854109071898132620) (lf 17248911468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16174932143) (lf 10066509844) (lf 16174932143) (lf 16174932143))) (node (node (lf 26939175854093) (lf 7895909108658213191704) (lf 137454792163436) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 141296639574028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990910679573217476) (lf 7231871349203642138632) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1135045111048782010) (lf 693636809342795798) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 7969822190145161576584) (lf 6862999529118679597084) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341791) (lf 1318932) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 7305649320498383061004) (lf 138003542139083) (lf 138003542139083)) (node (lf 3277077) (lf 9224110711864247484442) (lf 3277077) (lf 3277077))) (node (node (lf 270365) (lf 9150566932148176764958) (lf 270365) (lf 270365)) (node (lf 5839052807) (lf 909818394999078950) (lf 5839052807) (lf 5839052807)) (node (lf 1827033) (lf 6125012664882062114830) (lf 1827033) (lf 1827033)) (node (lf 3227973) (lf 7453376408669798318116) (lf 3227973) (lf 3227973)))) (node (node (node (lf 42333143965709) (lf 981891931620196380) (lf 16509747250) (lf 42333143965709)) (node (lf 12819226791) (lf 9372026969911710318676) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 5534662808028219293704) (lf 14966972619) (lf 14966972619)) (node (lf 16846315731) (lf 891802890870751252) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 7379508360984463310872) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 1157540562351046668) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 7748515291257270468616) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093889002893577273406) (lf 9224110709665224228886) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 102814874558603) (lf 9150422815860589019164) (lf 102814874558603) (lf 102814874558603)) (node (lf 516153) (lf 909815645481811990) (lf 516153) (lf 516153)) (node (lf 6241869909) (lf 909804095509250060) (lf 6241869909) (lf 6241869909)) (node (lf 3326235) (lf 1107970178647736346) (lf 3326235) (lf 3326235))) (node (node (lf 125906229502117) (lf 9371864818334892130348) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 115459526115378) (lf 14027399367) (lf 14027399367)) (node (lf 16242213058) (lf 9076536752677232869390) (lf 16242213058) (lf 16242213058)) (node (lf 3457357) (lf 9076861023945032040484) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1006706695) (lf 3440993) (lf 7453376409769309945894) (lf 1006706695)) (node (lf 26940786647049) (lf 9372080995515052818484) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982089117834) (lf 909835987185123398) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355549839560) (lf 7453367389375915655182) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 6346382602072256233604) (lf 8043483056850111528976) (lf 7748542346939895201862) (lf 6346382602072256233604)) (node (lf 11879653521) (lf 141303753916449) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 1125974681820758024) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371822262) (lf 135247849472020) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10256777031044749778950) (lf 9150666008041444212760) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11585104751533025091610) (lf 909815644944941070) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973286937) (lf 9224479997138087886856) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 7748515298953851863062) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736230924) (lf 6862972508620426952734) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 945844442769276954) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 129751768203276) (lf 6376087631) (lf 6376087631)) (node (lf 3506473) (lf 129752707727386) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 9224434977634488516646) (lf 40134926016521)) (node (lf 11745468555) (lf 9372080996614564446262) (lf 11745468555) (lf 11745468555)) (node (lf 130305886871749) (lf 1157560357721391178) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 9076743918260092289038) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961593105864873598982) (lf 8043681215233716191248) (lf 9076743951245441122378) (lf 9961593105864873598982)) (node (lf 103366442524836) (lf 945844441561317384) (lf 103366442524836) (lf 103366442524836)) (node (lf 8043744303020015894674) (lf 84671522357256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204713140467) (lf 1062960569982205972) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 963870386419851410) (lf 9297870667660967264284) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107741) (lf 141298250317844) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195859) (lf 1062926485121302540) (lf 67626341195859) (lf 67626341195859)) (node (lf 3244301) (lf 9076861016248450646038) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614550798350) (lf 7896044219945569435678) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 112713432342661) (lf 1157540563961659428) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587343) (lf 1125977980355641358) (lf 17114587343) (lf 17114587343)) (node (lf 3522871) (lf 909817289648783396) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597722763) (lf 3441021) (lf 1126008766681628722) (lf 9597722763)) (node (lf 15906218149) (lf 9372081006510169096264) (lf 15906218149) (lf 15906218149)) (node (lf 43435743043599) (lf 16510099574) (lf 43435743043599) (lf 43435743043599)) (node (lf 16107815086) (lf 747682203089190932) (lf 16107815086) (lf 16107815086))) (node (node (lf 44533509398537) (lf 7379409281792660979736) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015642742935) (lf 1157509776025010188) (lf 105015642742935) (lf 105015642742935)) (node (lf 120960776315076) (lf 9076545756577952743432) (lf 120960776315076) (lf 120960776315076)) (node (lf 68727732019261) (lf 8707556839604143472662) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 50029859676187) (lf 9371756723147742019612) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 137449758998548) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356819) (lf 9224110704167666089996) (lf 138003676356819) (lf 138003676356819)) (node (lf 3277079) (lf 7453232287984164061210) (lf 3277079) (lf 3277079))) (node (node (lf 1319069) (lf 9372080983420424912926) (lf 1319069) (lf 1319069)) (node (lf 113263121064130) (lf 1157554857747251238) (lf 113263121064130) (lf 113263121064130)) (node (lf 1810649) (lf 7748326143371455447054) (lf 1810649) (lf 1810649)) (node (lf 3342663) (lf 9076689887159191650340) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1207006483456327693) (lf 1144021519950659638) (lf 7748524331441874059332) (lf 1207006483456327693)) (node (lf 1564847) (lf 9298276023513268551766) (lf 1564847) (lf 1564847)) (node (lf 122609439662223) (lf 7231763262812585050120) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511223) (lf 1125990074983677972) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46732801155093) (lf 7379517368183718068248) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 17248124940) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 7453376393276635529224) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114816703) (lf 7453232285785140805654) (lf 17114816703) (lf 17114816703))) (node (node (lf 120409073901723) (lf 8043699236229295472668) (lf 120409073901723) (lf 120409073901723)) (node (lf 466993) (lf 1062938032812687382) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 7305793435686459179020) (lf 8389369941) (lf 8389369941)) (node (lf 3473693) (lf 7748515301152875118618) (lf 3473693) (lf 3473693))) (node (node (lf 1026919682631049348) (lf 9372080991117006307372) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13490512009) (lf 2105394) (lf 13490512009) (lf 13490512009)) (node (lf 15906676933) (lf 7305658328797149446158) (lf 15906676933) (lf 15906676933)) (node (lf 3162451) (lf 9224480012531250675748) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p35696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199451281a50bda178c1cd839523ae28b422d807318ae18b44f78095013a22cc4b391cd05f60bdc50889e6a3af18ac1d78c108ccb0694388871714761c4c51f8665145a47563158c56942328448e9c1f1058d026e04d800ea3a303cc00746658cca471e0d28c569067019400746658cca00cc0d287110e2e28ec3898a3f0bda17a42f1862d106627bc8df88b3238e116c039809d12ce473426f8a32936b1c4c3888a3f067e161c38b8a3b09260a4c0ed8715147a1c1c1d089b4a39b1c4c3888a3f067e161c38b8a3b09260a4c0ed8715147a1c1c1d08519136b1aa442088430e561cb43bd874d103e067407285d302b606cc05591a11369471e388871714761c4c51f862d13de20cc33280330e2a28f438385e90bc60e841cd8395075a0eec51985190afe1aa4420872b101213440ac890301fa471a332c8330cca47448e748338e221c5451e85e907420e6c17e91d702b2240a332cacd0e221c5451e8a330a321c4c51f87070d52210c396874d0e2e28ec332862b145a18b44f781a50bda178c8e98833080a116a419c073012a22cc0ed91cc8ccb06943888715147a1c5c51d8707158a474c33288330e5a210c8eb91d51466146435451d785f60bf44f38053120547560d28ac5080a473a332c7110e2e28ec3838664a3a70a4414989e700a222ca8e8c1a50e221c5c51d8713147e0eec516862b080a2b128e7c5e90bc6137a8e6c49301d106962fc81a4986f153461b51cb8526124c33551c986721b928e3c967013a069a8e2c33f0b0e1aa437291c39082470642e885aa37f17b41d0839f012a03c2884d109077146f638a87170c4144263ee879303dd2e9e3c887db90321f6a0d2c7170e26192c13281a48edb1ccc3b641a58e2221fc2f183a107360e545d3910903492e9e57f871123762e9c4b351bb8bc60e841ca81a6974f2e9c38885e907420e6c1ca80f3058205545ac8a1101f6240a5d3d1bb174d46e68dc81a5974e2bfc38885e3072a0e840d28967237706445ac51b98e2221fc2f183a107360e54884cb59034e259c036800f22122f1c1638a11056a2ffa884c7110bd20e841cd9109002628cc0ac80fd120546de1ca838d17e20cb28dac067031946ce25788038002200c416871ea363070c0c2484d8e2e1c4432d4737909a1cda8d7c4ff07c546b607b8067001d46ae2a384aca3531c5c3898648a34f0a6c0f8823a929b469c19a83311299469e4a4833d12f1465624e9194a34b1c4432e51a3892e003c8aa83a5080d46861c685db039d467e0ef81a302ef05dc0b9800ea33b17f40fd519b83be068a8ccc5d30dea45cc40d519183be163c8c848678e6a219c37c51978bfa07f28cac3bb080d464e030800ea32316cc2f841898a5613620c3c1890012061a576c3a5092e16cc8c591850be2105c29583ca95d72bac57683a2a31f19cc174518d87761644229518b8b12162c1e54b3f967e2cf41d151898f8e0e0a8c2c497230a17c28c3c3a5079145d68ba8382a30b0fc4242518380c2027a8c0c6730d3945fe3998826a2270834172475da2261d728bec72d108545ee2e9877b10ba20728bcc85d0f49208e42e88088e631cc441185d2a2ef175c24247f9904a1fe28bac7c522e721a44335171909e1d728b7c215047545b67f985491fd545ae0b588010ee320f43b8516980c6003a8b3c5fb079145368a6875ca2cb0a6c1a481f115c72b8c57083a2a2c707840ab85e907451eee0cf82bb0efa21143dd51618ce617da8afc1f122bb0d2415f515b8bf217da8acc6010c0611420e4c1dd0391455e5a08b4307451bfe37f865ca2ab0e9c00751538bf617da8a8c5ff0bed055e0f08156a29f0e94007514d909e1faa8a5c4ad2293104c8a3c7ed1001451641e8746a2870ea420f51418bfa17da3e0c8690f8144fe37d86a487bb0e9c1ee513d8df6196a37cc7090df144ee42e877aa2731c3c3349137870620d441b87ca8e4305ac3b987210fde105289ac85d1061214641e8850a2670e941f983dca263018c12e809e902321a440843e3874e0f8a3afc82d0ebd44462f685e3001e0054887c01108b5309e1cf8395003600641344799a1fa1dc2392c05f22211c8e00087250e451ca6394879897e3080438b87150e261c442f185db226219cc36786d1221e196c34e869f0a6e0c442b884e1059211cc5f891170c12309a5f8c60917e144c63038c608edf06ac0b580bf0ede1d164278744a25f17b42ed856701ea1214896c4ff027d44ae2a49129a1fe105238ec71d0001449e1d591258cee17da891c015001d1fb641e87ec8f271ca43c951218752006422083caa23f1f4c3ff50eb800243ac0f74755909a1d5288ec19102d1445615591150959201640c8804a23720b4401511987e6187a88bc4af055a445640288190f69444e42787aea2230064007510f8e2a1c441cd838d0d3a1a7c28082e4a21b0644083510b81fe2d62884c5e90bc6006c26f5107859e2e1a882c2d10559440e3d6878d909a1e3239ec84d0e791ece41687b2a203104c87fc0010fda43f641e871ca1f7017c06650f9a1ea0ed23f8c8190fe143de2128412a1eb1fa43e9c84d0fa543ce38a871109fa1a72878c05f01d60332877c1ed21db0004875c78d109a1c62874c24f0856439e0c88082a1cb017c00750e38c5e18c454150e18c0e30fa3cac84f0f29437e38b871104f6197286ec4e10951) (ReplayFast.packedGroup 6 0xe6c1ca8903001e005c00882bd143a2f2c084816f03460b364c8858701f62994516814882df042438987110e2e2a341ca8a19110e240c007839b002e0af450e833916ba004438a8a8b05e6248417e852103b21c1c2f683a1073e070c07788c702de05245a38b09155a1d9c16680d90e5a05c63e4838282df1c5c3888715151628644438903001e2d743418a7d072a0e6c00b82bd143a006417989210e262a342f485e301f603fc4c88a77012e02640b7817109ae12cc0dd864f14ae2a1436986310d6e0a9483a4bcb970a2b340a18b5892071c4438a8717151617a42ed83a1071a240c3418a7d0262142c07b81cc94330e8402f8a1892071c4438b82f3124217a42ed890301e603dc5c3850b232d240e2ed83a1071a240c0e6416d8bc60e841ca816d03452d7660187170e220e6c1ca8017057a2f2c5ae82b51439240e3888717120546761968a56867b1c4438b833d22f6221c031800f12070bcc49087110e2e17a42f183a107360e5407a80f3058213640d18a7712062d628cbc11514f945ee388871705e624842f485e307360e5400b801909be0b1c885ca772216287289ac5fb0c3d441e15e8a1c982f0b040ff4bff8e2e46925f3c1d9029a03a45d3c767108a1d323dfc54d15091cce2fe861e85e72e045f382d982121c5c388871515161c1c0928ba70252049c07989dd132229f404686a30a261a0c179835b1756057452b86a7236e212c16c87330f7d2f9e5e187170e22221c8b447bd90d21ef25e1c5e907420e6c0088158974f178c1d08395170203cc0d14b8187420e6c2f4815496ab45ec0ce4ac585fa1a9c0a68849153720943b54a6f959a0fa460a4a6b8e2e1c44143865c94cb0cfc0cf4a5b85ee1aa2523c7170e2a085c313433d97fe2f8c1cd838d170a0b9419e4a3d8ba61d3e3b38845103d1cbe397874e946721a43c24a25829a28b40cf49f78e2a1c444fb4a1980c246824fbc5050d39230e1e983b68c631c5c38987110c62230c54649cf81e2231a4c0cc17084a30fa48ac7150e261c4454786831501230e31789fe8c631c5c388863091071c5c38a86269087300c8838be68c6318ac31889fc857f0cb412541bb8e2206ec1cd8395057e28643ddcbc717fe0ad45ac47b987360e5415e47a5880a0f1a3d1c3b90e972e9c0f6466b8462188219ec2cf01190c6613c821083ef1c44512871714d61c4c5388395073e06ec13489f70c5a2f0c1cd8b5503ee2fea15cc7330ea50a3607d8b5883ef0af415a8a18837728f400b81bb233a0a340dd87150e2e07da146c1bb147a005c8cb41bb947a01cc0f287110e2a1c4c538871714d61c1c0dd8a5b091e0a344fb81f50c3d0a36146862d067a094c33591350f4906ee51e807303ca1c443898a710e2e29ac0dd803300a2230c0ed8293092603a43a5872b0f4a0ae450c81f113ee18b419e825285731c440dd8053122a014415c88c2857717b41d0839f0152029c02f80ee837728f400b807303ca1c543888a6f0e2629c42f685e907420e7c1cd82bb118603bc02f81bb1302029c2c3833f03e2286417b831901f646e218cc1d70f7506ee2f6839f074203bc0558a3d00e6079451287110e2629c438b8a6b0e0e17a42f1839b072a02444fb828d0c5a0cf454d8ac504a61e8c3d387350e5e1e14430815916aa068c37289150286056c2e28b810376070c4e742bb947a005c2f183a1072a034c15d81f10152028c03081a285771c442f483a1073628648dc82b98e2a1c4453782f70e2629c419c871714d60a4c0ed8a3d002e079444187070bc60e841cd8395071a148415d80fb1302068c03091bf0e561ee442d82b906320e0c3e4872d10861a9c33c8177001e291c07982a505d2023218cc7110e2629c43838a33139e05bc0b88a4714ca0c642bd86e094671c444418357146546fe38a871114de0bdc3898a7106721c5c535829303b6220c38387c7070605dc0078a4702da0d5c4e742bb8e2a1c44537852105ee1c4c53883390e2e29ac249829303b628f403981e50e0e176c1d0838d05761ee4395874b0eca1f1c0728149070602ac08481b703a2273a8dcc159122946a642386a8965b17f438b87150452188251ecaff0bfa1c5c38a87110bda0e841cf8621046e03c456688c301aa2cb4140865c83ef07dc3104a3b876a2e9c0f54a3382ee291a516c77b10ba1d92512c5f9235128463978834810b021400749ef802209a24f3c06304d1259e38b87150c3d257e35483ed108e1f8e41b87e2920703fc07e895e9167004400746658cca0fb2046c7110e2e28ec3898a3f011a27bc31691c690ff07941634665875a137a0d2c7330f4102363888715147a023448182fd0e2e28ec3328a250a3a123c0d28713147e1c1c2f685e318ae1aa43158847145a1cbc3f1887f07da259c1d6845a90ff1c4404689030cca2894019803d237e22ca046c7110e2e28ec3898a3f034a315c3158a2d1422279c43f85e90bc60e841cd84df09b2055461380f5001e02348dc4a118e221c5c51d81a50e2628fc4f7862d18ad26d611b81fa92cf01cc388871714761c5451e8665144a1474247870705fa1aa4421872d136a07643a68967012222cc14980e8936b01cc388871714761c5451e8665144a14743898a3f0e0e47144da862b1166025451649e78e22199443f89e722ce001400c91b893cf1c4c3888a3f0e2a28f451987171476)) (q (ReplayFast.packedGroup 6 0x3ec1608a1c81b7035c08487170e261c442ed83a107360e340e689dd01b62a140af82d912420434046819d175e463c367419d8e261c4438b8a8d072a0e3435886b72339037638887150e2e2a2c17e85210e262a3419f858703ae04bc38385ed07420e7c0cd877b0e561d9440e814d0ba600cc06e89ce81b7035c08487110e2e17a41d0839b03ee1c4438b80db033a29dc07e8b3a85b3035c0848b80859b06740fbc155124106763888717071a176c06b8109074207344ee8713151a1c5454587070bd2178c29082fd021e29f4258850b0ae619e4358833f0b0e1b848e186a681b71c4438b838d0bb6035c08483a1039a27740d681d70e2a2a2c38385e90736067453b851902aa036c4908033021a03f4562808d0cf20ba20cec7110e2e0e342ed8109074207344ee85e90bc60e6c0aa8921021e29f425884d8825b12c426b40db8e221c5438b8a8b07420e6c06b81090bd2055449082fd0bda0e7c09780f1118e1c4c546833f03ae1c1c166812d0e562b5c55687c701b60e0a095c7170e2200541df83c114ba29dc09682f281af1c4c3888717151a161c383839b072a035c395885b025607dc19e80d70e5604bc38b8711110e17b42f1845b08ae10c403882d922220b340ce8a770776297216cc7130e221c5c54680d70e561dec0978adb02560e6c1ca82d912420af45128a1c886310c43888717025e0e541cf812b04d227f42f185ed067a115c44383a100ea093c4638b6901da03c40389111048e09240798279236e2eca218c7110e2e04ac06b872b10b61c4c54685870e0e47243dc8a1c867b04ac09787170e220e7c1ca81bb067a09a44fe863100f62bea19ec12b01ae1cac42d87130e221c5c54685870e0e0e6c1ca81f78c524724883412b8e2e1c443898a8d067e035c395885b0b0e1c1c09586290dc904ae0fb812b01ae1cac40487130e221c5c5468587025e221c38a8a8b0bda178c218845b08ae0eb41dd8a770a32134407e8921067a01c4888443183ee04ac00980d70e5617a42f181bb08621efc441873509ae03d407b8b3703222d92441c7bf01ae1cac09581f7086206ec00987110e2e04bc44385e90bc60e7c1cd8395071a2b6c5758afb084a135c57980f50feb01c40074735825e1c5c38888870bda0e841cf80770e691efe095840503ed1cd646380ed0d0701a40074513973a03cc5bc44318376004c42d87130e221c5c546833f0b0e221c38a8a8b0e0e29dc28c86e50a2610c430183ca8a2720243bd858703ae299421784d0886304bc38b8711110e0e7c1cd8395071a03f4490833d009e003c463807100ee2bcc2128aea8793180c1e4433d87420e6c2f482d902a90ce603391d083ef04ac11b888282571c5c38880d70e560b3453b885b0ef61c4c546833f0b0e1c1c372862903ee04ac388871707420e6c2f48159124203ec50e85ed073e04bc07888c714ba220c0ce81f100ea27f20fbc7110e2e17b41cf83a1025e03c44638713151a161c0eb85e314ca01dc0fb845b07762974179c7110e2e17b41cf83a1025e03c446385e907360564556803d12410b3638887170bda0e7c1d0812f01e2231c42d88090ef61c4c546833f0b0e075c38a8a8b0e0e178c28c86e50c5204b453284d100ee0eb422d81f6825b1c5c38885e907420e6c07e812c833b1c4438b85ed073e0e8409780f1118e17a41cd8aa7007a04b60ac892082572cb438887170bda0e7c1d0812f01e2231c06b872b0fea1dec3898a8d067e161c0eb85e30bb6473c1d683bb037601dc246819d15ce10c40ad8bf108122c142ba87be81af1c4438b80d701b328741cd83950581035e3e387870eca1c4c3888717151a0cfc0eb812f0e2a2a2c38385ed07420e7c17b82cd12420bcc2e385130a3a29f452e8b81025604b44ee808d06b60e0c0e080ab01da231c06c87170e2217a41cd8379051e035c4f581c100a62774095815681b31c4438b871515160bcc28e8a5d0a2629f42e38765059a248417b87c70f0e1c4c546833f03ae04bc3838adb025604b44ee808d06b60e0c0e0828f01b227ac0298aa685e71c4438b871515160bdc42087070d510b3617b81d70a4203ec0a4412f8e261c4438b8a8d0e2a2a2c03982f31242076429082fd067a287434182cd0d0645ec3888717025e2774179892103b2221c2f183a1072a068c0ad806102ee0ce40078a5710b205d41ab8735150a1e142d181bc86731c4c3888717151a0cf450e833922f6221c383806102ee003c52b8175150a15ec35b86e08d071c4c3888717151a1c54545833d143a45ec09789dd05e6248417e852100e6221c383839b071a0424086808d05d219e435388410e561dec512899114320184341800e944b07642c380fb14c928662f183a1072a068a3cec8370f391f260ec8a24867b0cf41cd8395165a0af23b3c0f323251b4e1c1814b0f9205be4228766825f286438b8711110e0e6c1ca838d02de1b4c174812f001e005c15e87bb14391b4e0b78a19067a1c4438b82f31242221c2f685e90bb60e841c682e303a21b4c0078725002212cc33a90f3080e2974481ca6f185d1b4e3888717071a176c1d0816f067a0b8c0e682f312421a0e07b84b282df1c4438b82f312421c540b7869f0cea12ce38887170bd2178c1cd839505821364885416f811a286438887150e2e2a2c179892105fa14840ec80730e262a3444385e30742) (q (ReplayFast.packedGroup 6 0x297c1d085ed073e00cc07780911191037617d82228113013438987110e2a1c5c1d085ed073e022446480ef07fe1cca044c04d01120ffc044801301a608dc02c40898112005c06e8b58852319d487940dd8e261c440488a5f07420e6c2f48159124a01342f18189132603f453c83f309bd0246388871307420e6c2f48159124a00f456640898e221c4c1d0839b0bd2056449281e50bc60e540d38091132603f407d8a79143e137c301808900ea27fc0f891bc81130eb438987110e2a2a3c06b839b071a2a9c148803b14be27b41dd916501b901363898711074217b42f485e3073e0e6c1ca804d01de23240448159034e24944c9809101f604ae1608a1e81232b5c55680d51611022e22080650141022638987110112264c03985ed073e0e8402680ef11921c5454780d70bd20e6c0ac8925011604ac1d6829114be0bdc01d89ed01222d3430490df16850bde02687110e2617b41cf83a101de23240448993025617a406b8715151e01cc1cd8159124a0eb41488a5f0bf6022c38b8aad01221882148c52109260a4c0ed803d01d20fb43a987d10fcd04ae388871307420e6c2f48159124a17b42f1840709be297c53c803d01fa2ab2045c7130e2217b42f48019080e240c52f40898e261c44444808b0522277c044812b001d0a46389871111120e842ed838d03a2073c3b3812b8132025c39589fe81171c4c388829114be17b41cf83a1009a03bc46480050e261c4444483a10bd2178c2ed839b072a05640d189250ece03dc0ba803d09b214245448ac114f2129c54040898e221c4c2f6839f0742013407788c901ae1c5c2ed80650112022c24289ff0c9e29c453a862f02550a4602685e90bda101c00c81890e221c4c1cf83a101de232444485e30bb60e6c1ca838d02b22ab40d1892500761d9c4f681d1166e2ffc4ef810d222628fa0c4c7130e2222241d085e90bc60e6c1ca815903462494030800f01ee06241608a7901fe287a048c7130e220e6c1ca899301fa03ec53c8a1f07760b1c0f880a8809b1c4c3888715151e0134259804d0522101417b87110e26024446481db00660f04412875101d2122c41d87d10f4220d441b88470e2a2a3c383843113da014c49285210d51122e06b87070cd110c610b80730e2e1c5438987110bda178c1cf83950446079431085f908b609a4538807913fd0f06026840505ee0a4406b8707078102460268405052200cc38987110e2a2a3c1d085ed073e03b4028804f00e627b449282fb03b2148424591cf14f21cac4ff8091132603f4218814d066e1dac50f88250f721e7c0f282228e571c443898a7101ae1c5c126862f0c9e315a245c7130e221c54547852100e617a42f18095012627fc4c9833b0e5610c607e85810f910bde01987130e221c5454780d7074217b42f485e3073e17342e584930916232453880ed00a2013c04a809300e627b449289ff13260bec19d87c901fa1caa148c0d70e261c44148829313da0144464404d8e221c4c21889250e2a2a3c52f851d01ae123c38b870707360e543138237009a0b1c4648a1f05260bdc3348835106e46a2218c43102121c4c3888715151e297c28e80330e0e076417e814b0ed6209442486a888631c443898b81124a297c01987170e2a189c11b87130e221c5454782fd01ae1c1c2f485e307360e541638a1f08622d641d680ff0e57137c53c4631904a1d4228cc29309260392268c7150e221a720fbc7130e220e6c1c681f689670bec17e89ed00a62492218c48f0a3a257a0fbc2e903ee28fa1e0c8390cd10b662c38a6505b21b9219ec4ff0271037638b871301ba06ea179c3a7002a0fd41e341f78e261c4448a81f715010b6643182cd904a1e020fbc115170d04be097898f12f6058c4a0412f825e27240af8a54833b0e9c2fb419b8776116a097c16102ba276a06dc31d222d035e38b87110bc60e841ca812f01ae069c4c840d987ea015a06bc12f0e221c5c2f683a1073e0e6c1ca838d01ae042406c80f122c6231c49080db037601dc553814315ad0376327863115f5036e2f6812f01b6178c22b86290e221c5438b8a8b073e0e341ca839b01ae042406c916312420bf42908713151a1c1c8e240d98e261c4438b8a8d0b0e0cfc01980dd14ee067416c89210e2a2a2c29082fd033603ec06c419b83ae066a0cec0d702121c5c38885e90bb60e841cd838d02b607344ee815f059a2a1206ec0db01ae042438987110e2e2a3419f85870e2a2a2c38385e90bc6176c1d0839b071a146406e815b039a27740af8a850aea15c435884a50dc2217c396880b099e03f40fb40dd8e221c5438b8a8b0e262a3406b8109067e161c2f483a107360bca06dc0d702121c4c3888717151a0cfc2c38715151617a41d0839b01b6056c0ce803301ba29dc179c1f70a32075c17e80fd03370534516819a81bb036c38b871101ba2a142b485e90bc613620cec0db0e2e1c4406e8a850ad2035c084839f07360e541c6916309662482095c0b31651037638b871101ba167453e80d7021217a42ed859f14e60e341d085a313ba074423a850901b6143433a88870a6e03dc261806f0bc61074095843f09bd04ae06d806f025e1c5c38888870bda178c20e845b0256003a06ec0db02b6067406b8109025e1c5c38885e907420e6c0aa8ad701ba24820cec0d702121c5c38885e907420e6c1ca81551242) (ReplayFast.packedGroup 6 0x1e2c1c14ad787e60f82562c5fb003222241e385230b2217c2560c5270d5d2ab61f28a5a954f007c66b4a8f874a454a546c42514b62a2e87a841095131f4c0004a858a6e104a541c2c91503085c1094a7d803e1c9253cc143004229de090875f0e3d29d600f872294e71c8c3da82a894e31c943f984108c6b1b6c31a4a6f83860322532c30105d129865088430908b180c4224a5f893e03ba52ec6bf0bed1bf637e865a908321048e086e0844b0894108444d889a0f2a52dc4250769296606a808094af109426683b894ab085c0f54a4985920852522c81f147f1054511c4e1143f11741f14a1d8a920f7c1f0845d09c2286620a9147103d27fe1ef880113fb11743f6841493db008439149eb87ca0ed24efc48107bd277615a897a939f0f944c9c45d07bd2646266883c931f007c06a871d0e7e02024bdc2a912bf440c0f7494180c200648a74925855e09340ff49218e6221ba42ec6030795213e301801b079520861d38820908b006c0ff483d895620de88f83b88ebb0aa43ae81208ecf0e9c3b3482d88561042414c6630c65209e15688258f6e1fca410c0170ecd207e2a484ae883f199c508881a83b301bc20f412b83b204aa16cc1d705b11e7e037879e8967146c25942fb8e160bea40cc70d23911f960eb8a648fa30c0488946a98e1a1aa20ccc1d70331067e0eb819e8deb1c2437a46f78e121bda378c7090de11bce38486f281c3076c07040e383b6038a353c70d0d4d03a60ed80e881cb076c072414d83b205320a4c1d90291051e0ec8146829707640a546e18e161b82372c70b0dc91b8e38586e28ccf1c3c33347a98fa21ea23c1c7d10f051f0e41287e48f1720943c547258f861c923dbc7c30f6d1dde3e187768ec31f0c3b0475b8f861d6a3a1c7c30e851dd640c87748eb320643ac474190321d0239dc8190e751fee41b87fa8fef20dc3fb47a7906e1e9a409c8451025202e422880a8fc321143f0481790ba205a3b9c82d0ee51d5e4168756903b20f4414473f907a1cfa39cc84f0e71174e41385d2903720842e947cd903e174a3e5c81d0ba51c9e40d85d287071f341c147198f960e0a000c71900011c96393800083ab0e9439241bd83aa06f20dfc1d5037d039e0ed80e6838307540e0448f812e123a045c01901150f2600d83c8851b0e9414641a3874a068a28cc1db0a31245638791ca92070e948c548c98a564652463c307234d22de24e918c915b005c8984889874a459a443c30722bd03c60f180f081df078c07743c7874a0f1a076c1e301d9106e1d4841a83a307740e841cd83ba07321e2c3a507890f2e1d283ca89830eac26044bf875612fa25ec3ab09790f0e1d283c287c30e9c1f043df874e0f7a261c3ab098513161d584c488330ea420c415983c205620a9c1e102a505560f08154883b0ea420e46ed8e261bb2357c7150d5d072e0ee81ca839f07740e747058e221c12375c7130dd51ba638986e89013018c40442f7874a0bda441c07122851e6e422879a8f9f0e0c2e9917f0f9d1f163e2838290d30e0c3e887ce90b712041f1485380be03ac051484381e6070c8da473580ce1cd23d5c8690f5520d6220826887430e842f4839b02b204f2048c0690121107e1d4841f02fe0342404c26504911f9e4df8a49016622da38fc71f00011f2613c82148f8f2fc40fbc32b0e261c440fb47bf80d203423d2c0d501791c6e38d80008f43437c5f18609185d1e7e2b4841e8f3320b442947858742176c1c681cf01e607423c0c08f04d11dee3bd8c3717411dee2a5854717391dae2f185db0aea1cb607b856e811b1cb43958713011a1cb435a8a388ea71c5c38980d715061ad45274751847a192a3a7c54d08291d1e3a38b6d10860b4c5e8474790860b4416a8b708e6b070c068473397be31641688bfa8e5b1c4c0468a210d66288a395c6b90d6e0132334c713037629143598a428a3b27c435a89fa89a32c142158c5c816f02d445480b7115902d605980b5134112de5318a610c5a27ca25ac1ab004e02fc00090fd0e8d12ce0eb80fd05f20532247c34d034d122e24e858b0be110c6387866887831c4c18486ae834f077c0d342fb867e1b8a17bc0150bf61e92146c5ff078d068e2ff83ca8313075c19d8075033d05b6000879902c904ae17e85210ba61d3c0a4404d851a0bdc026805f01561c4c388888901ae0e842f18395031200cc075800f119204ac0ed82930926039c4c98749034605dc0b6817510d2056c52c89df15121e141ab85a3037d0626388871307420e6c2f48159124a06242f184df14f20bdc4448395159a2d6407e814313262e143b381a285ef0624008801705ed0a363898711237604ac4c941f78ce61b42095c1890e261c442f485e307360e5426f8a7916b204040954189809a07dc034818883ef1c4c38883a10bd2178c1cd8395002a006400d81a7058e05644c98a1f051a24920c4c7130e2222240078b590e261c441d085e90bc60e6c1ca82fb080a056449281f714f203f44c98189034d07de2f485e309b212dc25a80f509a207da17dc5fb12cd024613c824a81131c5c38a83f322690136044804d01220ffc1f982f78e261c441d085e90bc60e6c1ca82c702b2137c50f892516b203fc53c40918122035c389871114be123c38a8a8f0a3a01341e683eb0fca209442480890e0e0e6c1ca82c714b6287a048c7130e22)))) (q (q (ReplayFast.packedGroup 6 0x13c38b87110cb617b42ed83a10909189e86f921d009e181c5ec43a194d6308a0fbc4ff0989013e38b87110cba487452387a121be0a04027862703ee0e845f58b33003200a453390f31835189e02787110be61c4c3688c628743487491285ed0bc61dbc57f404f948e018c90e85ed0bc6013c8ac801704ba2bfc124404fa1be1e8452387110e2e196c2f98715073e0e6c1c6804f000a00445e1823b074227dc173862702750e861cf90df0736291c027801104761c5c38887a10cb61c541d0862787b6189a1d0c04f000a17ec57d86b121be48742f987150e2217a42f185db07360e3434e82ed09be13042b787470742151c62643a1a44a1c5c3898a291472475451b404f95f61ac452390df0be61c54388839b071a2bfc3b587330d3a013c1769208809f1e841f085f30e221c5434e87170cba0a042fa8a4700c6003c3c290df0bc60e6c1ca838d01e6466c17380a1027a013c1d047338bea291c031800f0d621dac57d8aff0bf6437c90e85f3244a0e6c1c6924916260b9c04687330e8e03d43bd86691302013433f8a86962717cc86f85f5148e018c00792490e221c5c3d084e10d621dac57d8aff0bf61974140921d0bc60e5414889f70ef619a48cd80a101a62c4c91285ed0bd2178c2ed8b29084a2c62589c7170e221974135865b08ba10543f587ef0e8a446c05e84af004e2df257fca4700c61c5c388865d0bea08f4053919f001d2bee2f6921d0bc648943b74a67a44a2d5462e4a63a48e299a3b5d21d0bea178c2ed876b232615d23b7c5fb08a119a638981bb14c61ad433441f78656178c38887130be61b3c90e85db0ae22fc436883110a6e1c5c32e826b0cb611741cd838d21be0a040fb8b931626073c173876f225e2db225bc7170e2612da523ca470bf62baa523c5fd244a1c4438b865b08ba17ec62b8bc7182a2bfc12784110fd21e343e981eb076a0f945234aeb873e0e6c1ca838d15f610ac575842515f74894608842715f5492638a87110bd2176c1cd838d01ee03cc28582e50d3d214e008885295e710bc57952478e2a1c4c536862d13e949162a484aca48745f43e648678f660aa2319c2930926219c21840db8a96036a06bc81d0c65013606b862b00991dbe013876ea48326fc4d6811511b9272635989c8a47f01c4124523d80e2092a91dc0650882106a91cc0550c2a015a91bc26b0cb948d612e801703f548ce33b819ca46310841798b54a45f19e437a522d8ce6142a914c01324512d5662184251835075e0eb833b00f62d52915c4e1095d48a611381faa44b4894913c0890f41489690e87170e2617b42f185f90c961924911c26508a52d665ac8c1483ef1e8414885e30bb615bc0fb85709847308c3048bd8a4430cac404519f800a1e841d385e3072a467a543c7150e262a1c35a8a50a407480c333521da43a1e8290fc3e30972220a90ec7170e2211cc32d521b849a07aa90cc7b50559485e8d084a8a42b09940318246a427109c4c852118c0217da907d1c10f95213e21084c7109d48362a384aea41701b4195824a96b331342668b58a4131d1c04652078a0a1a8a433c867105d2f2e2a38bcaa40b1e340f55203942221b2900c227042147fe0328447083547f62758990a3f706ec3598412a3f3076c40d87cd0e5e05bc073837f029947de2c48574a3eb006c1e351f3845e084a8f8c371039d014e029830b02b12c6658b8b190be147be33b856b01ee130a680c0231a0147b6011802d195129261358a48a3d708a48cb821303fa0bfc1b582e8a3d31d0c3f951e7a38246228f2c4250772104c8f1c4c70a6e130a8f0c2c90425477e0c891dd81061cfc38e51db804e43ca8d6c3ab2359476638f877302cd475e1a482950745474621291cf803e43ca57bcaf715ea0e8a5d0cba1173e0e8a37fc2850dfd473616882a8a39717942f781df03c6114405051c98a0e04e28dac42b084a358a5e8d1b50fae1fb4208845d17a20f8a8e3c0010fa645fa8e2c52f02a9470e70683e918f946fe0118724a2eb45d437b51bd8fda104a544ca8914ad46ee276918ea3730f945d951b587620f941f08bd189c22f428d4c5fd046e0ffc31151a78762469625591a187ca467627083e0a32f08a4108519588420f2a8c7c2d314f1264e1f98992a2df45bc1074b09880a2c228bdc4ff235e0f8424b917aa31b183c32f518b8a6e104c3f487d3077145fe21283b8a2f70f8460183fb0abd43ce38e8bb30fda43ca8b3c2ad22cb1ecc38f40a98152000c05251638cee130c26084f30abd457e36c86cf068e1bb28a9c5770771453e32b8626a2930c14357513587320ba2898c46d07ee0f7a889c2d305592ab6108861b0cbd0bbe22e8aad07bd0bae177838705d544462fd83f3078d442e54483b8a20f009c39250fd8fb61fc41da90f3939e104262cc6050c0e408261bcc2f0985157e2a9855f0be130be00283ca980719dc2624bfb845e08425efc7d307692f4625588010ffe1fb43e98411139e0ec25e5d149095d2ece54483b4975f008438e42db845e0b6c109439780421c7a13ac415228e12b2115c389072e09d411582e9041d2e1e13a822b04212e060c281df034217c250cc54914312dc68a3841496d3200c2554b658e861f725aec3e307c211741f28b4da1f210425a3c2fd0f9d2d0e1f783de96770fcc1ef4b37843a07aa584c01511112b9e0128ca495b7) (ReplayFast.packedGroup 6 0x33c06685bd026a0db403381cc8e2b0dbc34d87048e2710fc20d45358a6a0c3c0ac4711854603c2383c53502a91a1e30a85f68cff14141f1467d945a05220fcc5fd03f1100e20186248cd309ec90a462780c6091c1b282488be319b432f45ed8b16164426145e9814e028414e80ee889f17e422785e38cda19322edc0270e8a45c405f8a230245157e11782dd0425013602691d689cb01348bd44d1809a2b1225bc04d1701122e0269162885301342af4423809a122a1d1c04d15d90e7e0269190873701348c24395809a17c2162c04d07450b0e162838f0585096612c8246871b01341238211042a096418083a285771e4c0f5424389c20f620f9c537110506ee1d089d88133057c4bc408d940a281c3598a0281131d2c1db404da43a0132027c24d048d013691285ed0bc61e843a987a101321ccc51b80990e66489c60d824301121ccc04c8beb0e5601345c5808d0f42013c38b87150e22188430f83ff042e2b4452d80230faa1e543038c650c4e0b2491b820a8113090c04c8733244e306c044804d17161e8402787170e2a178c1ca861f07fe2cb40dd824d0cfa1d9c8cd82ba83770264399804f0e2e1c543108b2d042e28ec5e6408981321ccc3d081bb0112306a0ddc08d01321ccc0dd804f0e2e1c545b0838d08ba10443f487d303e60ed21c6c04d0e6602645c587a107c646bc270899118a5090e02787170e2a07ce1f2861e83770264399808d244a299c00c84d0813302640f98785037507ce91285ed0bc6115c00c8450837702640dd80190bd2178c26b80170e5602343dc8b5903e6109460a41f38f76285a0ddc099009e489438b8715073e0e540dd826903e618820ddc09908461cac0dd80030f420e9c046804f04860e3412785f704920cac36684b708520e6c5c78549177d10a638b871514c50e6e04c800304920cac8db808d073615245968b92871b1cac0dd871513ea0e341cdc7a1074e013c2fb86730cf631421c6c72b0e2a27d40dd8099000602343d083a7009e17dc124867306561b3425b854913f1090e1cf839b072a0e3457b809900061cac3d083a7011a013c2fb824906561b341218ade88471e84046808915d5090e2a484b681330264121876e82af13641e54099813203cc5f890df17c502665c2804d8132108c38a87130f4204240ab804d0ed629fa211c157009a1cac33f809902121e8402787170e2a18ac53d85db03390a462d783612331055e33f809902121cac39987a1009e17a41cd923102ae2b44148814316c10a4638b87150e260a42026c67f0132042439587330f42013c38b87150e2617a41cd804d2462055c5688b6102860a4648f862b12450136395867f009a0a4434384e509da19e42d3808d085210ac211809902121ccc38a8707073e0e6c1ca838d0f0a2bdc3348a990e6221bc3a382e913661bc61b086f68523138439987a10de2138c3e382910f0a31923e3cc530f8e3142378c73309c22134395867f009a169c046842908461c1c398886f0de1213655087c7153d19fe3d092250bda178c3a9867e8f8f1c5438891808f0b1e8402792328ed70e9c3b545db8bd2176c33b922c8ed7013c2f485db148e48b42fb47478bb60e340e881cd0f0a075233fc67f244e1d1c1f2873318361e841ff8ad100422eca3a3c04f12cd19fe04c81090f420e9c027871507360e342fb867305d228ac86f87468cfb1cac3998b05049e2f3204cc67d01321f1a33ec7a101120e341cd810905d221343b5872b244a17b42f184510cfa19ec4c0467d8bd204242ed850b18c219f433f8a26909b1dac39987a1052227ec33b884c91af24dc08688d6948f013c8924a39a2e61bda51bc08914cd28a64bf89cd02ba290a4fdc04f033a1e824cec0f70ad60612121c7a1074e013c38987110bc6176c03685f70cee15c436a824317fd2666494899d02c226624fcc67b175527de075805693e70cac124484d8cf631923e3c73318c51e16389871102fa05ec36a477b90c61b823b7d1550f411dae3d085ed0bc6489439581bb0ea70224228409981321e820ddc04d037512de38b8713096e27cc4fd862b13f112de12687170e26438c25b47338f42013c38b87150c3e18841ff839f07361ccc86f823a8e672cb4399860717c51cce3d08089182a02343d08089009e1c5c38a861f0c42085c1f285ed0bc64894228872b165a1d4c3998be28ea71e8402787170e2a187c1ff8acc8e67109452d80230faa1f5c39c87ed0092011c8fd87170e2a1c4c5348a6d05fa148424982930d4e10c450888468e57489462b4669a44a311c2128c0e8a3b105422e922b07c5023686f808c8133013c04bc673033902360468c2309022132046cbd9011a310c3e390e0811b2f6404c8b23011a2f6401487170e22025c32e45138a0a0b9a04bc04f0f422fd42f186b10bb615bc0848bd90e2e1c5413586690592025c15687af0f2a147204bc7a106221cac18e8b9d0a2601b40c5809722a919a687086278e2a1c44903408d97ea1ac45ec8029009e1c5c38a87110bc6176c1cd838d16f20b9416780990ade023418882ad0f5e1e5432e826b0a3b082c10b862081331e8414890e0812f02649128c390e261d4c334804d0c5e1474613809715e6302a04cd2250bda178c04c84568743294c0ae898c809f1c54388839b071a17cc90e804f0c4e30fc34f83a113ee437c17243a1a43a)) (q (ReplayFast.packedGroup 6 0x2bf400889451556029401d803507260e6400b839d07162cfc4578199169106fe1c98399073a0e2c59f819983c6077c0008bb30f1a10844b181ea814b2bf4457894500222aac00281dd03be078446988df0332057c48781bf0b0202920dfcb4903ba078448583b7025a1f7409c872500422cd2052c945033207840ee88df03be234c0af815d120a243c05286c51402244443182cd0fc9029657e8945115e2d240f081df11a6077446f819902be243c0ad815d120a06fc0018779072617740f185e50ae6129405286eb12221f943be877f10161cbc26785cd047a02a4475842105162ecc05680e48ef307840ee88df03c6032447780b1160d02960f185e5088e02920dfc1e1121e077446f81df11a617742f285750d621b2c3628913122216bc1b087e514721de20ccc1e103be234c4a288af000a000c0ee8b39030a06fc2c08198837f07840ee88df1692242c1db812d0fa604e44868b35023200020ccc94503c2077c46981990efe1cbc3be880b0ef228cc48484a51672077446f80050006133c2e385cd12a606fc1bc80e492a707740ef81850ad22d3c29b81e111be02b405991289213000c00281df03ba2bf44a28b39030606140f088df11a622bc2f585dd03c6179426b890b0b0206641668863140215bc4a980b1016623bc484823d082e02a2500c6b10d8a24444f0c33f0dc1254e0ee8003128a078c583847b0195251657e88af128a005c0f081df11a617ac2f289530202137c485495387320e4c0f08952934b00043c681e303be2ecc0f7842112c709340544953857a23da4a2cafd0022005c4578005000627844a28ab9006a050c5b98953056a2fb24a9c1e103ba04dc1648a7317d92516001800515fa005c00889e1128a258c07d895303ba2bf400b83990726280405689a4940300ec14782f901c21d343cd82070441269615e89a492c7000c0028afd002e00444a2803b13c20e640ef839314022ada4a9c1e303be1c940008bb30fba1e3421083b7015203fc12681ee928b27841cc81dd03be0e740f089e5154a24bc4a2823b12a6083409b8963021a2abc01a800092a7077c0ee892f13c20e640f183930192254c0588b1514030af415a895893c30e640f181dd03be0e740f08ab3028600ec5b3813713c224bc4a2823b041a03245f5895293c307840ee8ab302862d9c09b803b0732078c1ce80fb15b227844d2823b041a03245008beb81622c3a56cc39907260af2552c7d30f1a0edc07f81ec93cb03f407d8088825b17ac2f2812c91ff140417348b183c607844f288ff007622c2474c0fd095522be00280030732078c0ee81df073a078400d801500322b5455288af113624bc469814300762b644a28137047608340648bf112a522be00a8019154a22bc10b88e8915f005400c8aa515aa006c00280030732078c0ee8393073a07845f5814301f62b6409b82bd115e26944f0823b041a03245008bf181622b4a5f5c01900362faa5f1c7390e3523a600c801b11d22f8c5f5cad507160e741cc839315c6078415e8ae9056a23da5f1cad50732078c1c980fb00760af445748e995aa0e641c981e111d203ec15e89e0860f0c1c17f821297b3005c13381fe979b152c2574bc780ce070c42180f30306163c0d34bc387fe0f7a5dfc02b08be29c25d5c293092610c25d3c2fd0a42052c5d380e6973b14942834b93874e0ea424b8484971f152c2564b8b8a56148c1f04b858956447c1db4b8180d611d420d4b7d88f6106a16fc2df04292de627584aa96db1d6c3ee4b61844e004c2fe919703fa48a4026c21306d60bfc0264b598c0607f25aac063166709741244b2d893603c211fc2290bfa000c0fd823f232d2c4e12e8b129653097c300864c96470c141624b198bfa4582589c2470492189c54c4b0584ba097c22d45b58b6a1b2c3824aff86d60d8c91e4afb8dda1b52568c01b0c0601c454f81ff03f609241a08ad095e716fc1b7c36f0e092bb6038885d88b2006c301885d083a47d429585b30b12125c1ca4aeb88b2220c515c3df07c616c45154ac5884e0ed2328c25f0c02194254cc01704ba48d454c8ac503fd2b7e1358246959b092412381fb03fe2a7c1a08acc958b0d045624ad1a47e091c566c365158b0a5c1624aa18b32069a54fc1ff060e07ea54cc25d002e48d418381fe950f1ddc3f943498026089c1a44a7f8b220e521a4c1fb069207f253dc50502751166038841a88ab11642f0845494db0d1404f4835887e20d2535c3e9076929a60a1804894cf151c5134a6380d209e44fdc9fb0121291e1258343048d0a8613782a1042128de13d8246945b08c41084a2b8a4a108a513c415228e12ba511c27b2415285e229864c940f098c4fcc323049105e610889f9049502961328809014a0d140bc919a940b10f41f8839493f708444fcc24706c60c044d949f58496091c4d9c29b06860b124c0c1e303c2004c113805492cf078c0ee8922923f247c1dc492384f2032248fd11f095921363048bee8fab0a040f181dd01911f1e5f78609179d0d2e325864d06961eee2cb86e88f7309ec10a47a18a461e562dc83948f0b1bec34e47818ace10723b7c425082105fe1b385b702fe07323b5c29d0f011d9e02f80eb0022214c0508753869a466a3a5d1490d1a456a3a3c69322911cce29184b10a151cae07a85010cea130238ad17904a116ee2dd87148e2f) (q (ReplayFast.packedGroup 6 0x45f435444ef8e16077c0f1889f011a07740e986790d4e20fc425917310d20a24149895513121954379812e81bf1b6c42480df0daa023462d81df03c6227c0ee84ef131218ac3168a29129614f4567803d007625f430e89468a7b078c2f785e503c214f430e8405221e015229ec1e307260e740f0805d00ae08dc4f744ef83be078c44f81e10c32185c4a380e380ba00ec56740df8bd60e6435781dd03be24e4424808d03c21a443478965027a043437d8b88811b17740ee81df07160784358808d0e0a038c348868f027a037c277831d109214f40ae898712ca046c5b7453d83ba078409e89b113a604545b744ef83ba078409e89c1149a288408d8b8281bf1ac42ee838b0e0a19e42f283930dd607740e981e10a7a152c2a286dd0df2026438580df02be1ef492089bf0a2a1f3440984ee81bf1c2c0ee81e1027a078c0e981df125a22644b08971021a0bc41ad851509de2dfc40a88110dbe1db43e2872701be052a36ec1dd03be253a071c08d0bca0e4c35886eb03ba077c07186dd129f058c0b086b7127d1b7635885dd07161c1433c81e303be211c36e87bd02be2264249848712ea194c4b646dd8dba1be2468c1e303ba228c14989c2908f07740ef89c502be25da04cc1dd03be02623dec1e303ba228c24984871386194c4dd46f983ba077c0f088d102be237236ec5450a7a074c37c43158a3206440a442d783c6074c0ef81e112e626344c5889f11b2262418a831b0e160bf4290829310d2212c35340e38d6217741c5808d0e0a19e42f283930dd607740ef80e3063a0c5418d86dd05ae16a64c5815d13ad0b5e424867903c6074c0ef870d05fa1484353883f108e212c3de8a1110d2315c37c8c5d02ba16b42d481af113e260c4c382d70512196434d894e98bb078c0ee88a917560a244ea86551341315e0f181dd18aa05744548bab090e275432989d098ab078c0ef889f1756121c4c4865313051b762f283930d621bac0ee81df18a6263436e8c5498a705742c389d8909307740ef81e111ca057446c46f98e1a0bf429092430d4d038e0f181dd03a6077c0f089c11172294c4b9890714a21c2c2c382fd0a421a9c423884914222eac5278653149616b42438730811b17941c986b10dd6078c0ee81d303be07840978709189a311c4e088b914a625cc48385af0b0e1be4149828f0512293c4f4808d0c32186c32b8a511482292c290803d092202cc40d91f90e5e064407146f983be25cc2f283930d621bac5298587067e07744e085af06c2078448381e311721c240e98c5310d221c437c8c57149e19ec52886171482124428f87ce98af074c434883b03c62eac45c4c5383ba27042d781e1120e078c45c870903a60be417e89e914a2186452784930c3a10c452088390a3e1cc2628c0e70e5e1c6256dc10d05e22b6c0e04c4d83ba077c35c86b50375311e0ee81df0d66026604c89c69887078c0ef8393073a09a40318019014130fe5cd8add08562e8a61cc2310426016c31283030e0d309e5c58394984704041dc4c1b852a09a260ac3df07c60f942708b84982339f42668fd08ea7163c3a94a8b884a2a2c52b4c0f87fe287209ac1350b7b16f40e645a58a2216942e94c0b813a2a82601c29d01e12ffe21f841c97eb0a041254bf187c2125c1f14beb8a5214bc25e4be58ce61b625d4cbcd0a9645aa5b9c41d092a450a5a4c58b08ad2b6638f87570f66041c55cc16105552ac63f98414954b001400191b0952f0edc519c7d9223625122e1c5c30e091e7e009868284fb0ea43cf427184fa09c4162444d803211320b9c00502e6029a500c2b5134b07bc4b1c2ab12bf09344a9c31104911e8624a86770bda19dc60187a10985251626684ac922713f41f143c9874a0f22488c01121c9243e140920a921b0fcc2fd8622921700140504909849e07aa289c39903ba0e2c0f081370a2604e2482c311055523be13d865e91d7181c5ea48df8c1218145f248d38c122f82460c4cd123d22fe0ee81e101e622f61718136917717bc2f28a8f0bee17e422d48b583c6077406548af8c122f6a3f2c7e5184922960f181dd050211ec067489b83c6077423a80ca911f2c942b48b0c90170f9402b47e58ad22e623c4c21d14751e1e1cc8393073a0e2c57b856915b91df65cc83e9156119f64af82aa8b9b0fa405245b58502032219ec2b505550b36557821d16cd087e15a88e6837f07740f080f5067906f63048b9883332f5c55e8b37177505165cc8605175102962f581e303be17940f088af014a226c447814501fa137c45d414583c6077405288a503c2223c0ef889b15fa004400b88af000a000c1cc8393073a0e2c5558a9716922cfc2e681bf025a051445d8b350b02146c09b82cd0cfa06640de8b390b5e060c2da88c08333078c0ee88a503c2223c0ef889b03a60e2c0ae88b50b6a23042d781c1003e06644d282f9043e0cdc0a4877982de05c233ec7870f1244ec0b7819f06f605222dac69b0b690b361ba83770cfa067a0dfc1e303ba22940ef889b030a22fc0af8b38828b0e6457e839307160e7400b8b3f00222aac00180a5115e2d240df821d22ae087c0f181dd114a0784447810b028a00142e68a9703be226c0e9812d117616044d28337033e0b341c181b712462c1a0dfc1e303ba22940f0888f021606fa2e6c1e303ba22940f0888f027222f40878b34814b) (ReplayFast.packedGroup 6 0xd540f088cb0b3a24dc29e893d05fa078c44a80e31276124c14981d32271038e06e80cf02c2058c0ee81df01c616842cf812f0ca624ca071c0dd019e058c0b0819b01c607740ef826d127e0cd42bd870b011a074c398877a833707740f081df1196147c290892f0c2e24f2071c0cf03ba03740b1816103be09b449f83350e16078c44a81e1119602340e985c9090e1244499892f0ca6195c30b812f125624f41ac828905fa45d206fc76d057219ea067c0cf03ba037437c80df108e148417e81df125a15f4046826d01320cfc18a40df81be077406780dd03be10c40cd80e30b3a16844df853d025d037e0ee80cf0726179438580de8337077406780dd0df2146c28f89bd136e066c30b88d103ba270c21881e3114618744ca803b01d218c40da419b83ba078c45181df125a17bc2f2807300ee066c4dc443183ba078c45183a1892612444e18617136d038e06e81dd03be033c496857d03a61cc443180dd03ba077c067892d0afa02340ee81df125a0e4c2f289e101bf1bb44e340cf83c6077c06e815f1132038c4ba849305260774067812f01be168c046835b8dee298443640e383ba077c067812f01be078c06e815f1132168c37c808d03c209b437b86d510d645f41ad88470c32185c071894286b70bf429086a8819f078c0ef80dd02be22640ee835b12ea19543298951019e02c4595435b83be03740af86f9011a17ac1cc81dd03c20d6c42385a50a7a258409e810d17121bec357435b83c6077c0af889909260a4c38785a30df2074c290835b03be0e4c2f2857b0dda25e21adc731036b20e421840df83c6077c06e815f11321be404681dd06f20d840d881ad06ba0d6c097895112c219542d28975108e124c5d3803500761c8c4a18797041a082c5f486fb0dbd03760ee81df01ba27040da8a4f01be05c61b0835d025e195450140df83be03744b981dd138206d4527826d07420cfc2c381e1120e037c528852105fa05c40f188b9011a074c316812f0b5e1bdc43788710e6221a424382890d4f292c32b8a028c5b078c45c81dd1382074c32a86531406292c14485ad090e1f3a28cc5af0de10c5642086a8836b078406e890701be29440b881df12e6078c45c81dd1382074c1c985e505221baa0c9c1b509260a4c3e783830326065c3188a9b0a3206ac0a441b5852606d2148c2930a420bf419f8291036b06d40d981af070618c454d831485230cfc2c384930526148417e87cf0ba606c40d682b90a32064409540df82e203740f0890703be25cc0f188b903ba270404685eb0732074c1c985e501be0be417889e9144218642d28a4f025e124c37686af0c3a0e8433c8a410b0e147c148417181ba07744e081df0726179438586ea81bf03743bc86f301be078448381df12e6078c45c81dd138202340e983930bca0e741c1918902e218c42e791c10f36290435389e900761bb41d086170b0e0bec1118a4f03ca124c31680e913e201cc13446a781ba1de437980df0d4d1de60ee89c103be0d841ad812f0b4a2882379c1df01ba25cc0ee89c10726179419f86eb8dda0e82353c1e1120e077c4b981e31172074c1c185cf0c3a29022e7ca9b0c62147c35340df83c622e4147829313d2186452740dd811a078c0ee81d303be212406f815d066622a406e85c70b9e145428f852113a6272c4eb83530a7a04bc34786e110d20a3c14989970c362752370c1dd05f218744cb468f8bd60e64438862b8dea19e4357453d8bd60e6434786ae86a707740ef835306b226c4176c5a5025d03760ee80df02ba078c4548333109202341cc81d303be0e4c176899700760a3c17c853d025e1b844ea870f092613bc1a989b10b4a275c3158be701d203ec3a689ab0f3621fc06e462b85f20a3c01d81dd03be0e4c1ce807300ea06444cc814d04d21da40f2879d01b913be17c828f00760e0c27786310c551b860f181dd1152074c329865513a2033c4d08487016a0d5454a8c508a7b212417c81e303ba0574454828f00760ccc0e9870906b213bc4348383032221c431880e90b921bda176c1dd01be05740f188a9109202340e981df0726179429e82ed06ee0bc417e89b113ae18644ea84930b4a04bc2d586790d26274c2d386f510de1cc43768c528b5717ac8a445a58bd61a448a442ed81be057429e81dd1092077c2d5837906aa0d4c1ac89a1136204bc106865513aa09b436f8c5305da16944e546df87320e2c17345a583ba21ec34b868685db078c0ee88a90cb22744176876914222eaa176c1e303ba22a4248803d0732074c1c586a702960ae408485a505da1a6c4e945ab81be057429e81e303ba22a404681d303be0e4c2f286df05120a4c4d089d50c36195c32a89cb13a204bc57d84910b561bac37b8c5312411b7e06f815d03a614f4199886910ca0e4c2f286ed01be0ccc0ae808d03ba314c37089d88d4f00f4248867b829a18ae0c880e88a7b0774387870d13aa18644eb44ef80760a3c3bc814c81bf077c06f826d1319119633d86f484db17941c986ec81bf07740ef893906ae078c44f88490db60cd406f898b05fa148427786d504da0a2414989550caa2622136c6db0daa0bf438581df03c6227c0ee893903a621a43e287fd10761eac62a91391312194c32a898312aa16b405984650c1209b2277c1df03ba02342ee838b09de1c1409781dd03be24e42d786f710d6))))) (q (q (q (ReplayFast.packedGroup 6 0x64c0ee893906ae078446c81e3113e033c0e981950d6a04bc0708983016616b456d867b12ca16942d440e18d6217741c581dd03be033c0dd80b512e61ad409787050cf221dc04680e105ae1a248ad419583be02d44b983350e16077449c835703c22364067808d0c5217ac1cc81d30dc62164432917310d20bc417e89650b52169409785af0c55064e0ef80b512e6077449c835703c223640f1889f019e023431481d30ba2172c2468493090e28a443d89830c7e18ec0dd894d01c21b8c432886905f20bf44a381718c3216a2070c0cf03ba077c35a80df8ca604ba05ac0cf011a18a40f181dd02e221240ae88a90326065405a837706360d541a985a90a42094c0dd8c5305f6217c430886502de1cbc148814d01be052c0c88487096a0382148c0cf02e205740ee81e3115221240c98195016a0ddc04686290636094c62981bb05f6218c2e789cb10c2284401d89970c36245443d4253819e05c4424815d0326065405a83530b5214840ee81df06b204bc1aa89a103c622a4199808d0c52074c32a887b0926094c4cc8647139a01dc2c28291107218c43fc873101ca10cc230865913a10a460f181dd122a22a2129c49300ea09448bc88310ccd06560f181dd019e05c40ae88a9011a077c387870b10f6276431d863d139a02a403b8a928327078c0ee80cf02e2057445482890526268443d865503c60774067817102ba22a4149887b011a077c14589990c7e273403b863d03761b5406e8809160502d60ee80cf02e20574199884903a6077c1c985e5016a171c28a85210a3e274c2d489cb0a7a1b8409788690d1e1ac43748c4c816b0774067817102ba2124046862903be02d417882fd05ea26c42d489ab0b4a04bc0c481bb18a6313417d88630326169c4e986930b55064e0f181dd019e05c40ae88a903a61cc424986df10f506262f583930bca0f045f286e8816b078c0ee80cf02e2057445483331092023431481d303be1c64434918907061e9c3fb8a1110ca44ec2e7819309de065405a87cf18a61614514863b0dd621ea05ac0cf02e205740ee81e311520ccc04686290b8a199c43d818903761b8c06e86530caa02d44e8418983c60774067817102ba22a41998849011a18a40ef863d0c7626644e6807504a606244f28434832b074c0b883332312064c38c8a110e5e078c0ee80cf02ba22a4046862903be039403a8077133228a431f86a910f5064e0f181dd019e05c40ae88a90666023431481df091a124c514887b0c7e266403a871482e3078448387790b521484386874b032a078c45c81dd1382220406781d303be0e4c2f28171149e0a4414984930326294c1b081b1035a1ba40978ba70d7e00ec01e89e90d0e29020b8c1dd1382033c0ef81710ef216a4386874b032a078c45c808d0c52074c0ef877f10d21a9c43289f100ea2bf4054863b0376161c372477f83c2241c3bc85a90a421c340ca81e3117207744e080cf011a18a40e981df05160a244f88a03110e18fc32a81bb148604bc2c386e5091a16bc90747798e9606540f188b903c2241c067808d0c52074c3bc8a9d0dd6293c30c861713d2017401d8ac88e97078448382fd0b520bc44258881011a17ac3a546a7910e06ec0f188b903ba27040468871149e18fc521848d00ee1dfc39780e5016202cc353477f83c622e40468887037621c4527863f148601dc0f0890707320e4c3bf8a2505822852438c5870e1606540f188b903c2241c0ee89c1019e023431481d303be0a4424985a90ef2245441c883b142218c4434887105e227a4425861d0b4a2904097851f0b5e206a443c19503c622e40f08907011a18f43238a4f148601dc2c288870efe067c46280fb142923161cc83930581221e0f188b909260a4c0468629066f28443334195819e078c45c81e1120e02341be833b032a0cdc19f89f1142a294c31e8a4f118a00ec44389e8918b078c45c8493011a18a407486311072199a43fc1df03c6227c4b980cf011a0a2c149894b0c7a21ee0ee81df131205744ea487180760be4074819510d116a606785a914a106ee06781dd03be06ea437c3590de921b62f583990726179407e80fb05821364509486b84be09122d4c1dd03be16a2425c0cf03ba077c51089ad02be2582420c1dd03c2001409c483f80ca1072409c5f90cda187a3fec6590f5519063208a5c8f7b196436a47ab8bf219b48ad86f30d7e19223cec6fb17c906f623981bc8f37117c894477d83c607744e888c5016228223bdc67522b51bce336865c8de319d427e84c48dd70a4c24991370d511b7e336808c8d6f11ec8a146a98526199a20fc2930926107a33dc521168d18b60328447083910c609b8b6286b70ea42fb431583c6078411b8054814b2e5c2f585ef0efa101c05241b580d2032a0cdc27b0421038e5cd8ba303c6077c2108c3f084a02a44568c43172d037606e86b70d6a276a06ec9c91381033e0ee81df030e2e92046c1dd03be061c5d281e303ba077c04680dd019e058c0b0889501c624ec1498493033606d4097835906b506d60cd81df01ba033c0b181e303ba058444a80e31276124c38781d3072617941368bab10721cc42bd81b484db077c0ee81e11196145429089370a7a24f20cdc1df01ba033c0b0816303ba0e4c2f2819b066a06d6376893e8337033c06e816302c207740ef85a1025e167c49986591256) (ReplayFast.packedGroup 6 0x2d40ee81df125a15f40f188a301ba033c37c85210e1a023431481d301c219b420f89c281c3033c05a808d03ba172431480e10cce19b44e140e183ba167c4dd854503be24b42be88790c520e4c2f2883123820bec04c86e90c821ff206ec0b5019e023431481e303ba074c0ef81e101c2057c2be8161114623744e280dd0c3a18644db83a11386234428f870f122a20e42e7873105e21684176884a81bb02d406780e102be07740b08995019e02d4070816103c207740af88dd03c6228c01d828f138a21e404686290bd60e640ef86af07420394074807300ea01dc4cc89b90c8e22ec04c86890d1a1a2c33980dd248204f45c440e583ba078c45185eb0742078446e803b051e17943a6863102de1f8441c84b30cce26f44e18617136e147c33240e1816a033c046862903c6077c0b880e101ca1be444c81470312124c24889750c2e25a20c4c1e303be22644a1803b051e0624073414783c6077c44c894300760a3c17c81dd125a0e6431481d3072606ac0d8866d12ea1c3c48a86eb107220ec54d81a5028e088c0f282b7058e255a0cac50507c106260f181df1132250c01d828f03ba24b42d185eb03a617940f0874d0c620ae43f088390cce25d430b805d12d22a4428f83ed0ba60eb42bb84df12dd039605a80e50cf2033c04681dd03be058c0c48927032a19b449d419583ba07840ef80cf016a058c46581e3112a00ec14782f9011a18a40e9870f092624544178839107645cc31881a501ce03a4111822100521c7c38e87570e7e0654136812f0d7221ba0caca9b05f21cc40a685790aee44340f3808281c3033c05a8171011a18a4070861d032a078c0ee81d303be1be444c892d12ea25a42d1870f0526124c48a851f007a20e431887c30e62039c1f685790aee02b48854195816a033c046862903c607740e981df03c2058c44a88cb127624bc38782930926245428f803d1072284431887c301ce0fac1f6802b0e4a1f740c4881b0af2454a0c4c0b5019e07740ef85a10b3a04bc29e893682e307740ef884702c624f2072c5eb07321aba070c1df01c218644bb40e1816a033c0ee81df02c6186449e40b5819e078c0ef80b512e6227c072828f0526251c43d8171016a039406781df12e6078c44f829310f606241478947051225541bf81dd1272078446c838b0a4203840a58109021a1f444b240e1816a039443f81bb03be078c44f828b129602340678973052621ec31f897f0b0612341be838103ba24e431481d30eca05bc8e087cd0dc616b40708982832706ac0d98a3d029506260ef81e3113e0a3c4a381e111b200f430d897c81cb07740ef80b51272078446c81e3113e25cc0678399072603940c981ab016202cc4aa89830cb206541bd8331065e252c4ae81890b5214840da814b0076474c4a341b583be02d40c981dd1272078c44f80b112aa02cc4c1865912e6033c09781b503660d5c51c8762832b07740ef80cf016a03940c9893903c6227c05889550166260c32c812f0e1206d40d981ab12e60d5c0f088d90bd60e640e981c103e216a40ca87c522e618aa0f8c52105fa1b4a0e0c1b503be02d40ee893903c6227c0c980cf036603944b9835703c2236443b81d3007600f44a3897d0c3a16a438682fd0f8a45cc0d786f7038204ba0dac0e5072617940da419381ca0e4c2f28193036b1ac4374419383be02d44b981e111b2078c44f8193006600ec01a89470e461e440da8331065e252c0f5895d118e07c40488b0e836b07840ef80b511b203940f1889f032600ec4a3803d12fa18742d482fd0e1a25cc0ee893906ae21dc0e983830f1606bc0da81c18d7e1a1a0dac1df016a25cc0ee893906ae078446c80cf0732074c1c5812f17ca16bc0e08adb021206d20d7c3930bca1ba20c9c5eb073206bc14881df03c602d444f819303ba24e40f088d907320e2c5d38109021a06d61748964835f077c0f180b5113e064c073874922e618c44b981dd12720d5c0f088d9019e19e40da85a9174e043408781af12ca261c37a869b025d06d607281df016a25cc0ee893906ae21dc04681d3032a06d41c18331065e252c4ae864303121a242fb41b583be02d44b98877019e02340ee870f0e122a8c43d812f0d7e18dc2fb419583c2077c05a88d905e20bd44b2895d0b4a0622072c19303be02d44b980cf03ba24e41ab81e3113e06ec0ca85c50b0615fc5148985036a039409786d504a60c6c073874905ae45cc917431b83c2077c46c81e3113e00f401a897d17660eec60c42d783be02d44b981bb066a1c2c0ee893906ae078446c85eb0732074c318838305fa0a4635785a884a702d40ef81dd1272078c44f80b3130602c44aa80cf01ca04bc0da819312e6023431486570a32480c43d40e583be077405a893903c6227c072898304a602c432c895484a702d40ef80e5130606ec0ca857f130a07740678583145217144b983350e16064c49c835703c223640f1889f03a62b6c4b285a50b520bf438c83830e5e1e2c07381c1006600f4087897d130e0f6c46440e583be02d40dd81950afe26140ee80cf0b0628a42e28973066a1c2c0c9893906ae078446c81e3113e074c0598adb12ca16942d482fd0e321cbc3fd80e701ca00cc01e807312fa22dc4648409079a118a0dac1dd03be02d449c81e3113e03844c180b3036a2caa0cac1df016a25cc0dd83350e16)) (q (ReplayFast.packedGroup 6 0xb43924377840a0aa21bac4dd0bbe136a1b9ca1f08210d8637d832b0db10d7e2a3835da2fe10941acd1bd0fad0d5e188835584d6092a1a9c5f30cb6182c34f430b8df60c2a144c33f1c5e2cac14442fd8c5a0bf219fc6091c0d0bf603285f305fa107219dc2ad0d7a0b2437786a483e711740f943378cb21a9219ac24d13b90cce13089f8865f11141ca431b8ae600d2187c31d0a964452185c0650ace1e0431682fd888a457a17dc41b2286108429b891e85f313346dd42ed8e4a201c5c742938a6e0a4a16cc47305af106c163ca2b22850ae62398c14856f00bc2758b688527108420e4291884246e2145c25704e6091a144c47315d509b640184ac83af16140eb425380c212da128c365153108961f78a0482f305e410a4223867e0b620b9c00902e508862fd840283ef09bc11241f1802227da0e9c0f503ed070653187c8837716c439941b580d2259a0d8c069124506be339913e835b19cc3c241a584f6198209ac36d0269064e1a68c0a831301a45fa417180d6226a0b7c60117b105561b985c2829726045b041478a4e1d1a097c4a30e2104ae03689f281d30c3c38340538a66014a073c595091d0396185815481c301c420e40df8cda188206ec1ed056a36ea067c2e3042902d62c686e881330d1c36186e8811b456c376403583ba077c0468629019e02d401a816102c6037c09780dd013217142e4859f1266038449f83350dc6218450881df03c6077444a86530d5224ea070c1dd03be033c06f812f016a00d40b18161011a037404c854303c6225443981af0d7e19042fb89310c8626640548079247e2bc206ec3930bca1ac437486dc813307740ef80cf01be04bc06e80b5006a05840f08163119614840f188950e1a023431481d301c20dd41aa892b01ca026449f86e310c61cc424986551275026604680dd0e1a033c05a803502c2058c0ee81e103be232c29080e106ea037c09780e501d21ea41bc81e3112a18a40e98099103628440958931028e039c4cc414780f20942095c0990c5207740ef812a81cb07740ef8873072617942bd8579127e24c432086e881c307740ef80cf01ba02d401a816103c2058c465852103c62254386808d0c52038441d80e513320cc414580e90b9615ec2bc893f126204ae31d8667127503a6432862903ba074c0ef85d30dc6026449f40e583be078c0ee889503a603942e9848d092624c431f893a81cb07740ef80e881c3037406780b5006a05840ee81e103be058c46582fd03c62254386808d03a603944cc80e101d315ec2bc893f0c8e24c2070c0cf03be077405a803502c6074c06e870d02c2078c44a81e111960bf407289990a42023431480e1127e039e31e841f12750396198828b10d1038606e80cf016a00d40b081dd03c2077c0b188cb05fa14840f188950e1a023431481d3066a1b8c434886305260a2c398893b1332123431f893081bf037406780b5006a05840ee81e103be058c46582fd0a42078c44a870d011a18a40e986b90b420d6406f893f0af60cd4371886310ca1cc4434848d09260a2c498893b0c7e266206fc03506b202d42d086b901ba033c0b081dd03c2077c0b188cb05fa078c44a870d011a074c06f8579126218ec323893b13320a4c198917481bf023406780b5006a05840b1809906b2168435c80dd03ba07840ef88cb0a421c340e9872722e6119204cc1df03c6077444a848d092624c431d893a8077208c3b2403583c6077c05a80cf01c2057c44c86f907261794072857b0af215dc29c809912de1ba406f803b006a250a06fc08d019e02d4070815f03be078c44c80df12ea124c14980dd0df20bf4290862901ce06ac0a583370ed100d60ef896b10ea078c44c803d006a25a45d98687077619dc60640e783c6077c44c84930526039c3188839122903960f181df016a033c070815f1132037c4ba85a301ba1be4290870d011a18a40e9841e81bf078c0ef80b5019e03840af88990b46037437c82fd0a421c3404681dd03a605c406f894301ca174c39882b910c6051c4a4828b01d225ac31d812b0132253435987cf025e0d7432a8950828f05c40ef862907320e4c31e80991032474c4ab40e983c6077c44c828b00f203a401e861b12d104ae0b8862903be18fc31d894d0dc60262072c0b5019e03840af81df03c6226406e86f905fa1c3404681dd091a121c4b5896d0c7e2524329828b025e0d84072812a81bf023406780b502be05c40f181df1132168c06e86f905fa148438681dd03a6051c246848712d625b431d809902de1acc06f416f82be077c0f1889903a61be42d18171028e12344b5863b013218fc4a6803b051e18a409586e3035a217c0b7814a82e3077c2bd8579013218ec4b5414780760a3c0c985d30572039a095c1e303be226431481d30b9612344b5863f0c76253404c886910ca1b8a070c1dd03c6228c067808d03be0384468828b051226644cf863f1372123432a812a81c302d40ee81df125a15f40f188a301ba033c37c82fd0e1a023431481d301c204bc072812b091a124c24389b9138626ec31f863b0cae266404c899f06761b8c1af91e68257033c05a81dd03be04bc07285a1125a15f406e86f90a421c3404686290bd617741cc81d3072617941c581e10e62218c17d80990dd22f9436c867710da04ac08482e90a164902072c3930bca1ac43748c4681c3) (q (ReplayFast.packedGroup 6 0x62414091430d9619823a4c5f92129174e2fd85d28e63182477d45d38ba61cc23a3c2b50a3d1cce01587228e631824609864f20311cbe3da879114011c6616782ac8c9f193c13d8bfa8aff00242bf4715863a2ea2388c4a501f11c3e2fd8f208e1b17ec75545d38bfa174a384c02b0e491c1e72580f31cc11ad6266910a8ba7174c35a46f99c8e03cc72e46659dca2d9c3328ef48def050409046f58d5a2bfc17246eb9cae1afe0798e6c8ba700ac35f86050c123a347678b570cc905362e9811f02461db40a642f185ba08520a6c2f1029913e627c81ac8dcb39ac0798e548dc7050408246e1836a1b7e13c89fb0f911ad635a80928db31e4c3db834c8d6b11ec35a86090d363a321cfc025073d1ad6143918d063105f60be80928d6717ec2fc8fce8bd30014004821d166e1acc023439180ae01541f28217147505d637781a4824b09ec125409d89d646ca049c0dd024a024c2208e2481270014004883f0836027424d80ef0bd20e440ba80928b1f0b8c109434d80122692197c2d11ba502760028009065e028c050834d013905f60048b7c824b002409286df01d60cbc35b8009082e05f4065432f800a002441f81750141049636f80090be603ac2c7812501f21b640f086b5228611e45f5832e8d6b105c35a46df8bf6037471246dd8e4a2b6440384ac824b0024075858f0db207840928151019611e419746d9800a48e22c7c0eb000a002441f858f0ecd0d662a4842506b2295a2ecc02f09d610d228ac5fb210d0ef61f484cd0a2a0eda1b8c3710baa17642eb876701ca0ef436ac5f908a10396075800501c91b4e2a4826c8d7f133439283d0839b002435f85c1039a0d9c063824a8d8b13ac50c40e583e2039402c46bf801203ac2da46b996da0ee235ac0090d69035e06b87d68b1f163c05046b581d60dc42db80ca86e300241b846b3849a034c05146a9899a3ada353c281048d0dc607590f101960dc40e6469b899a0bea349c26510a50bee00482fa813b466c04e86928127466c04986938b1e20fa347c09f014616648cd468d8b6647da2d7c9fd07c5051e5e182310422084c0a385ae8d131f6c402867ba34a0eda333c3410491195627f83e08c8300b487f463d8f221f6c3f891e48c5713841bd4627884a43ca307d143083616c42c585728bdb027c52f80a68b5300141ff805a86d3077c0f1809e841f0da4107860f0cb9168e29184de8b4300bc3914553845e083a27bc54922950d863048e2e81bb0d8406e84f688474594155439f87d22eca1c7c72517661fcc1e7841081bb0eb459584c70be618ec2a985a90b5618ac11580dd07c20f8c5f8837b097a13041cf80ef0b6600240028423014103761d685530c7616a46fa85f30b5618ac70b8b2b098e161c2f984c309f6170c2d5806302f2190413b824906220aac3d6878d01ba085c109914905d216bc1c783df07ee122c1ca85550659161e5958583801215122a9c5831bea18f470b85c30c76131c2f9866709862cac2c385e10bda15542a9858f00c617d42af800f0caa004431385a08b0f385c26385f30c76199c26085c309862cac2d180630abe195412482470c4e0c842c345a38b622cac2ba80630abe168c32a86268c83095c32a83870c81199e31e8b2b0ccb157c3274655849a098412b897b058a0b24329c2770429193e004859f04f60a2c10a824b08770d8c162432f88760cba321c23104251906126826112f60b1416491f28c7b390c3028e2e8c770be471e461986c6186231bc5f30c6d0ff61fe83e08c631b14318463789e62e2c2604631868e1ba2315c0f509fe16b2310d14316e61e5230cc3650429182e1548115020908b611682c48ba317542eb84de8b9f1bec367422d85ba08b410945cb8fba0eda087ca0d1346043c47a45c98b8e26a408688f88b8f046c08a88da8b5b13042d684c48b8b0a6407745c39b760ad470b45af87b6453a06ec0dd1c2d16b62c484de8b5713cc1fd83e08b5317cc27e83e107c6184430a869d0b0b196410844f786c237d42c28dbb09ee38d2199c0630665169e0f685a590ce1e3a2d1c333170e0b122d0c5a1072209bc15f45a181de0b1413080a88b3f09ec523458784de0b122c2c3610b070194595857f84f648f41238211042a08bc57f89b28afb2cbc3028b1a8af70934188923e8aef1e4c3db85188a8b09ec0bc44f79c2e0ad429e917f084a1f7427b87a28a7b17e472045338cae193a293c2e30426184c35044f78f6e13da290c5490825147e3c887b50a3313dc0f645158fb2446c5bc44f7842e478415444ef84f6033a26ec7ff100e1e3426dc7b7140112de118805a89670a4c1dc44938df60bf21e8c8070fba12ac1e883b6891f09ec5164049843a0122246c3e9076d11a61fd84f707c111962c485910839118e212840c886b1c94403881e86c30d8421a44618a92105221ace430867181c703441f8c0e390a201c06508d210ec20d43ef8bea22ca1f6c24d15bd0f062b387810f42450a1b0c5f906c10e862c48394866f0cdc1f1438384120aa21c0c063035e0ccc59181ac86ff0f940ca437b87fe0f821b0c33f05120d8426382f91c6a381c7178e411c7a1094395837b1ba10df6212837b805a43ca1b9c54922010d8671a8e2f1c8210948bf87d70fda0d8471e84fd06e50d863ec911b0be612b429b85470a9239141b08de0854f09344a982a686f3) (ReplayFast.packedGroup 6 0x18a4386804917da182432790008e1b250c017870c929741ac07b8f749293252483040938092024c831494981ee3dba4a1c6291285251e61a864f2051250e304804901262fcc3279004926f24dc07b80f51da524de7a780f31ddd2486193824a8d6717cc8af40499242012449b85fd0d6524fe0798f52927b3ba40798f4892773bb40798f4c926f17ec3148921009218242fe8bb70c9e3eaa499c0f701e63c7a490c92100921d22497ce4d01ea3a9a496ce4901ea3a22495c45f08291fe63fc8e48924317ec49080490c124062490c5fb1241249e7bf80f51db12486024862903ca304c32747498bf61d2248ace8901ee397a483c45f0969193e32787948f4717e43d148f99e6a03d485e48f59fc603d4776487f90fe03d446ec5fd1de523667f180f71e9923462fe8fe6919317f47a948c7907603d43bf48c5918a03dc07a8edc918b3e4c0798f30917317e481d48b7907603dc43648a982d614dc25e48a39f2e03dc85e489b9d7a03d472848999d7a03dc733488794da1a3a440c0f71cf51f8644080f50fc2180477947e1910203d479e43d3910203dc1e986011ea50f4e44080f71f3d01262fc804907a61e8e2fe8ff487a70f4c3f08049056a20ec07a87a30e461994153903b059e3cf21e9c5f907a51e9e26682b687a71f842668049001217f47fa87a709ba0f4c2e548758bf217f47f2486782b603dc43a483b8bf243323f0c0490e751dfe2fc8f3c8e7717e476646b98bf2430a1c7c5f91d7d0dc673380f31ca101261b88049084a2efc1c786b900621e8c07a88688d7313341ea437180920dc474680310e190dc63658dbb00561c320f8c42f0d724432024c5fd0092024c31486090f2a40b20e6c7410f2101261b8815b01263f9c0f890bd01ea3cd43d18ec1056a1dfc81682cf054e1cec3998e35039a0124686477f81261b2c33287331c6907c60498fe700123b0426685cb0e5e0ad41f283e90eb21ccc686810503e20372332c2b50f220a9c541876c80930fa40a18048839b024c0e641f1828207c21b8c5fd06e105ce004825d02e62cca1b8c09306e21dfc3328f4d084a0e3c01580311075199607b887f012603dc0798665084a39f44c884eb1de519966ac8fe31cf23bb421791fc86e31dfc7a980f301ee1dfc049887f1cfa3f9c21289910c1218142758664839b07341b842a780121e443da82a703dd172e26684db0b951dfe3bf80931f2e1c3401580310f4603d47cd87a910cd1dfe079877f0f4700ac018802f0fc11dfe0498723069a0ad4760870d8e4a0f3e3ee87f3084a10441e783b48aff0c440c440938bfa15fc07a870d012600ac0188025005e370c7728ca30d5708c418c4093812615fc07a80f70e1a3bcc73e8f530322059c304882e81271c340498d5c82cf06ac004871f02da1dcc1888167049614dc3bf457f8bfa1c343d18bbd0afe1aaa440cfef0c02433243fc5fd1fdd21ee0798f6090f303d478a408396ca020a439cf3b01e63e6a3e8c5f920e11c363e880f50e1a3c543e880f50e1a21cc01580310fc121ce3e880f50e1a1c8c72b8865856a0d323e8c7a310e621943e848779e2203cc7b84865805600c480386cb1c251f4643988650fa121d672980f31cd121ce3d18873005600c443448738f463b243d3c2b50e460d32386c7a70e1a1f462fd904e8e1b1e9c01787d10e1a0ad42fd874910e3093c875486f8bf6423a432c7a3012621946cd486d8bf23e7a434ce3d0d9640d2433cda90d96397a3d3c7d1005e1e9c432c7a320d603dc2fc8f751d3a41c40c8842f049e47723d3c7a7056a16841a647d1805e1e8c0498d9b1af603dc6a78d41056a174c30487d090971d6488647a38bf6212c3d18bed0c1215fc8004863899a3a72425c7a31095218670b86cb2015217e3aa910c90b33c540798f7490a710bc885484b9d3a212626683d1108f0f5439243d78eaa1eb21eac3d707aa2e1240cc009103120f657f8305860a0b923cac0090f2907660c4828108f6076241dcf450d96375241cc42f176520c62668ecc905f37d43658fb4904713346a047a38c121e8c2fe85fb10462edc2bf8faa90471e8c30480931062208c217882e906317e42fe8fb3178215fa417c5fd0bf6304441e83d72215208e2fe8ae10afe355240cc27b0ffb091c0fa82108ff7440c15547f981e6397a3fbc2b51a811f866e886cb1e090f4e1e984aa8fa335b43658d308f870b243dc47a38c1217ec00487a30966304c3e147a396ae1e8a259c4cd09b613743ee84b312891f3626684db07a11f0e2bf90188f53133437083d08f4f2d5c30487a38afe3a323d0c4cd07a11e5613d859f048e084414d82688f171d1405d478582d61dd43da47818e46147a3bfd1430e9b09ac22e84b48ba700243b281ab08ba1c7487591430ee2093429b8249062205aa049c5fd0126174a185c6091d190afe15a81ee82fb1ccc3c840938efe024c30282bf0e99024e049817d08f60a0404a90fa857f03dc2f9864f057e0c2c62f477f801200141b4864f048e0a04049874d8c123ed4805874d1d191aae3048fb089f31aac27c45d38ba63124327860920691de62b691428ecb00243b2476d856a07b23b4c031004a33623b2d0eb07da12d23b1c2b521d51d3615a8733069b1e443da834c8e970d5c15642bf8012193c13d859f07160afa370c2b50db1136e3c984da8d970024370466188f6)))) (q (q (ReplayFast.packedGroup 6 0x17f47ec4665828619941cb4861935a38f2406ce11200a2fcc36f45d38ede43d48bf43f9821203e2072c0eb01ca02841fc89c48b0f050c08242a7854e174c0168587101a1f4470b89ad0c4e418a406c2a71361161e153886913621f442c38e9c8ba70a9c43480490fa2218474e905b0b0f276483180270ba626e40808166854f21a42c3894b059e00b439182a7056a1cec4068dbb135a189c760480d901a1cea4a5c2cf005a1c8c02482a70e9b0ad475b46658eae04122c3c8690e9a252c332815b0212161c2de8e068b0f21a43a6894b0cca1b2c2c3480fa1fa1d1a333c42521f909de0048307057a457433341c983ba072413b81788ecb10841da466592d2009c391873b056a19942e990eb0eca0a9c126845d05a6203c013871f0ee606ac0048249048e0c44135816b096a102c8ed497184260844164898a92d327640138723101a0ad433285d30eca0a9c22e82d3101f0f8c27e902e901b2764013871f0ebe000439e81ab05f6012476085d31372059c159858112d2133c407880d0f061f8c0cf842f049e257441c808109220faa4b4c50f0a36047a4a5c9710092009c3918eb70e8e409245bc31102d9228e2fc90ae8e9b0bec83588690e9a0b3c01682fb009220ec85488a30c4e42f2451c04905f642a401689ad1c7a06ac38f875f0246138423fc47307c511be23f846f0729140e281847f07c51d3643482fb009220ec854874d217a10948798021206a051c689474d80920bec85489ad1c7a012417d90a9001240d4624874c90d30bec434899f12960bec45b80491f1a0b3c451842513b239b46f082b505521ed43ed83b507ca277a451c0491f1a0bec451800912d1267e17d8869116e267c0168425009203dc87990a8933f21a417d894b01ee0bec024800500120b3c854899f13ba093412788a31b360da416c499f81ee0bec764496b8ada18b2434c8691eca0bec07b903490d325ac17d8049116e21a47c689d9133d21a617d80f710d20bec01387231d921d1c83549d9884a476a4ebcbdb05b125ae17d80490012228c4b582fb0092002407b90a918920b624eac42113790bee2fc82fa93a3137439749cd8b1a15c23c2c785055927160d08394938713743a342fb8bfa0bea28fc5490a3d268e2a487250a3f201c3f98a4489b71524216cb7112890bee17d89c50b9630544d1842d0e76136c2408e1489b7002426d84811be50bee21680491fb64164024842d1d6a1aa44d18e2d05f6001400482b50c1610842138d8b138600b401090231a06147c07587590142063c08349a39346009c216872512aa172a4e5c3951393140c4e3c47d07c5268e21689a293871c8c3da842d00923ad482c82b50e8e270c15449bd8ada1072116c26f04590bee17d842d0d710bee4de89c508e60bea4e2c4cd085a1cea4e1c2cf204526f621685f913470124857481da0aa18d62668716885b270c4de89a3085a042431a47d7899a19ea31ac4a5009203e44e2842514ae1f5c3ec881d2236251429b85470c6a417c4c68e1a938b012482a898d1c2108b613b822c9387270c4d18795899a1e524e1c027137a268c0248a892145020e217819101060ee24e0c8070fba442c1db842107ca10741f0853721b926f64de869b134526f621689b0937700b488540d781ae0ee24dcc009004e06ac38f910b0ee6108420e841b0a6e11740b5835786ae12d24dbc34f0da126c6024905a876310942a485210fd21fbc3e9911b242e0ec24d6c009058d26ae2128bd0931310944c4474d95d61d340bc4147828e0dea4d4cc1508e63a5a4d1c42d1d3926860138bb28f2b441c2e5442d885a10943ca84cd0c160ad42fe804917a23f7231ac5f3065604ac36b824d0c691c5e2408c1480a3216c24082870f920c6438b805107bd267e4ba8de08f2b17f43ca499982d6046e08d82ac932b1dcc0b5498b84d6176a3cac42d084a1e544c5810923b62654746802d06e616f46f04997943a00841ff8cdc932b36ec4c6c189050212040bd87be9317012475b49898a4228743f483e517bd1e561d68629085a10243ca460b93220ee43ee875b0f6e182a4bfc4a5021225da216c5fd08590b1e0b882c692cb11d40b88aea8d13002423982d9083617942f781df03c622b422d442d92ca25fc21688d08cf71c942e5c8070fba19ea216c96512fe10b226ec4cd0d1110b615a84a5021203e40ad84cd0092002439785cb09ba1d643ed83e50956041c08283b909c2138c2738115085a0f840ebc9dd1842075a4c1c47b1bd925fe4bc897d0d3711cc34d497d80923f724bcc00909650a4e1dc8293095925de0ad80f892eb002442d82870f92120409a80d08f2b0014004864f23961e522dec0090902062442d828101a20d9c2de474b8e461c6c3da874b0bb525ce0248fdd00122f1416c4971809240943658e2e82ff05fc3df496f89c246ca4abc00912ad25b60f5895f055925964b28ec092d73e344b4cba505b1259600480491d6e25865ab82d889eb0fec27a83e092bb093c4c7495788ca309a1fec4f507f90b1e5c08475058d01262fe80488127152487b4049812601224aac4cd0e75012602487d0812717ec049494d88be1c363848ab0812701243868093209d250e78580f31ed521de43b80f701ea3b5a049c093084a01244a1894d12a321e4835494f9d3203d4725494d80920dcc015803110c1250e02488588e1b) (ReplayFast.packedGroup 6 0x431a072c503000a00241fe80e4938b181c83246bf8d7e271417dc40905f5271635f8975854e39e421283ad18222f4235fc9750d7e0a9c26689c5182a1174545893a938b0a9c0168a891fcd1afe35f897580120b64148817100522c3a35fc2a7099a0d7460a84810d7e37ba4abc23701d30ffc07485a891eb15342094349863a459a153c9f100120d2415388f512ae251c23982d904520f8c5bd8133042523d60b389f106920a9c47a8005126e27cc4eb80f31e0123d64f8815b01f20a9c47a89f3206923d60ad89f1054e0d2447a8fb1127e189c4ba81331be2084c00f823119990a9e4f882a7001211cc16c82911786008c55f42a7869227c415388c5084a27044c68481178628344e249c1805243ca153c2a713e2056c07c8607026227040148e3c9383059c0048627186a42fc58981951b260f9441c42a7869227c449b88f5054e181c7f8434993e20d244e08a1180120b641488171004e2c92148c00908e60f7c148841a9383059c0028a11138210944f990f3004e008470189f719b1284608480f902b600b450886271291284601682cf02ce001400487230f2e1ed41aac2ad05520c4415781fd042e0d5410549d7973e01347b049c1986a01348144349821227c44ab8fe3084a43cc4e089d700420144666430787fe30e2074c0e90c490a561a49201044e48a410981fd052a0dac18382c4941b008c87949f182ce27c44bec00d12f928261c5913493fb181c77149f98c0e3d924f8c167001a27c44f789f913e627f450280f50c0e3bfa4fec00d02ce03d45028f3693f327c40b3800d140a23d24f8c167001a27bc4f889f913fa281649f8a03897617da4fec60713f727cc81649f993e6431c21290f3004e00840168e0919be27de2408bc293e708a40cd49f182ce00342fb84bb127e3f9a4f7c167001a27a633a85f6809b465c11481fd009a07ea4f2c16b022e0ab217dc009167a0bea327c0f91d9625d433f80cf0c9e11f48f849e1804229a24edcb1304ba0da24e2ccbb01e632b24c6cddf01e6373a454c481050e197a3b7cf61205203cc4c684251e02476c70142ef85de1dba098c131138921fe43f88a90cfd275e777802d1f61270677780271be126e6153906c9363193c067887f0cfe17048f8499f82661ee24bec5f7097611fa49fc42516b923e60b388dd801a4582153c425054d231e77182cf1ecd0a9e0ad8b5d0a0a13f407c416782ce01241538eb690e7393c07a8eb2896700a442943b1876203cc07a8f8887633b6c07b8f2882cf0a9c024905b054e01240b388a301ea21cc1d882a70092002437084b30fba295c851487380920a9c432c5fd1fb90ec602482a721510d667ec83591fad0d762a4835c82cf0a9c0b380491e590a9e15383b11d392036126812a87630a9c0b383b110b119ee2668bd087630a9c0048865099a231c1d88873182a19ec2398201101a051c00f8ce6918f0a9c3e8487390ca133415383b1118e26b44398e17119300a480548c7854e418a43fc67f0c9e031c06748798a0a216a432c86501ea0a9c835487380121c944e04865854e059c0ad887901f11afe014867a854f219443982a70d7d21ce0b38e5710cb002443289d1054e059c43980f701ea3b8243ac42101c121a62f985050d4121960b382a7119203cc46e4819927e3bca31ac505035d0a9e15386351032262439d47e1899a305422e84da854f17e43f082a7056a059c36c894b118d1f8615386350cce2192153c16710ea1f84266894b182a1204720886110d20a9a43ac63502ce21fc1d8c4cd076118d631a873b11f218d44a586e110ea25ce26682b891f318d40b388c6915323e4067481982ce2062327c2e30a0a22a40ca46358c9e18d40b38819001211cc8a183df07c6116429b83e509c21084417c4af223e0ed240ccec901ea395a3dfc24b0d370c44156464f8c6a3b02098c4810502216c09887be8c6b206431483ad0d12206434d882f0c6a18a481a8c490c9d251e00489d691f30b8c282819508e247c4454c21300a604f240cc6351152206481648a98c6a18a40b388a911f2252c3708faf1776193a47cc629128d22a631480f51dfe2ddc32746358bfa18d2430c0290e4918d641788f9005218d40048861096622a231ac8f9005220bc00490bd09ba1cbc31a8dee91f323e441787230e4a252c432895780122ef416c48f9905e002485e89d111a118d60b3863511f1252e26685ca905f059c07a80091e6a2e0c16c41678bfa059c4be42a79782193c7d9416782ce0a9c3d141679296059c21282a70bfa476c417494b86fa0a9c2fe88a992e62342434c81920750f4e1678a7285f70b6473c4277859e459a0e4ce1301ee37620b3c5fd039221a407b82a7009217cc0048fad1f5e3d147398bb1135a2bac6f3845d08e2119c01389b9035612d44ab871d0e36059c135877122e203f4125811f0622138445441c98bfa267c4a58869054e20bc01382a70d9603dc17d810900120f4c43a81ab039209dc73e89b902ce1c6c08080fd22e225c408f88db09c2014c1f0499f929601244be8601215d25f6153897c929717f44a547fd80121ff24a5c629054e2f1432748699296267c17d8869021226c470189c5931a16f24d8c2fb054e3ec43009033084a476c434499f90320a9c17d898b801225a65de8544929721a415382fb0bfa00245de82d91fc521a615382fb0092)) (q (ReplayFast.packedGroup 6 0x3cdc1bb8e3689770c74889802722c90dde18e802708450ae60f982a7056a0ae41bb8965129e252c00482d90522251c0148b2486ef0ae43658377054e07cc15a86d905de42fc303902885df1f743f982ee86ef0ae40e4815b01f2059c0068505032a24fc1f29161217a0a9c0f982b5039213344a58089061e1edc1bb9030857307240ad81670e0e072415c815b01f226c4004896d0a8a24fc61a41c982ce07244be86988393174c07a80f7094a12ec4a4887713b216f40e444bb8ba603d407b81f3054e0ad443f88c705d625c444c897b05521ed43ed824d054e07940b3800d001217dc12384bb07c60f84161865707ca283c31783b492e327f476a48c7801a059c4f485d291330b4c463487f8ba603d4407c1670edd1a662e98699101e226443f494f8f261edc0f788c58af60aaa44cc291005a251a43fc6990ba62594407887b14a2263234cc5d314ba174c0b3835b149a1a62407c5d312e607ca3a5c2cf05a640da2e9c5d30e96203c83089d9026207222d2c5a50ed9203e0f9874b021203e415382b50ba6059c00680050012203c61a876f026240a416789dd0552093412787ad048e09246c9878d04fe09cc0bb83210eda181c2f682c5042e42fc1ff86ad0c49203e2e9874b13b204c471e45d38ba61d2a3b7c6990339174e0f9894b124a11743b78481099a174c8838e108edf07cc26682a7056a0ae43058421085e10944a580a7856a0014004875b0f261edc08381ef0552063c12682cf014e359a3a5c74b101e1dba43dc87b1e011dbe462842502621dbc4e0898c901f1d2c4628425054e07cc40788768e972164365c1f312960a9c37081f285730a9c4e181f380120ae45a282d9057207cc5a284a5129e002474b837d0c9f151474041f38572059c00680090c9e056c0f986cb129e3a24084837d06e23a5a365c64f057207cc740898914a63a5a0f9c64f05720a9c365874b129e36dc4ec8e970012009c0d5871d0e3600044b887710f1a085c0f5824d048e0924135831103e51d2e15c864f13123a5c0b3815b0e0f0034004837110fe297208cc11902d5193e15c864f1d020ae4383802d05220ae43838e9713b204c46d7464f85721c1c3658daf004e27641488e968573059c00685f7057212ec4be893f1d810ae644c864f0572056c0b3800d0bee0424004837102621a645278e332052009c0d582cf0e95293e1be89d91c051a663dc827b14121a6434b82110cba186c1f04899913203dc73648998c9e0ae4530889912ca293c6db4a618c9e0ae44ec81311b6d267e76580f71cdd226e23a83e28c9f0ae4327892d133e294c44d464f8572267c44d81670c9e19e452ec47312da0f8a51ccecb01ea3962327c97d0c9d267e0b3800d0bee0ae41538627127e199c25d87910f6a219c496864f0cf225b64cf8a0890cf0024104820712d9193e433864e92c3009c0d5835586aa1c7a15cc2b90c0e29744c48a390012258251cca391d0d297615c860714b9297e6d380f31b51297615c86790dd604247468a098012151450487b8858f03cc73842b985720b1c4c48a211d8507ce25a81f302d50b1e15c8875058e00b452e82911d85297616382b9084a27040988dbc858f0ae452e8ec310ea00241638a4f1b7929767478875084a1b2c8ed8dbc881b00b416783488573059c00685f70ce60ae42068ec114a725946dd8a5180520a42206c40d1da10ae60b3800d0bee19cc768840d1d823a3415c8a4d1cae259417c8a4f804e0a42206c547081926562a5831d105f009c0d589950e3d1036212882f08ba10343f487ef0fa6446c1da91a1095d20be1ef83e307ca13844174a4d81e621fa454c481063222a430d83de94973ddc0798f16948b15b4276841d0842264243ace6f01e639623e7c4cb09921f3a1aac75f02450bee7aa80f31de90a9e1aa82a712e60bea1bfc53710e90bee1aa82fb06fe0d52521cab5162631b251ec8531a9528564298d449357375c0798dc492eb371453e8ca486ab0d5415389751356290c5258a45142a002452680f3147929360048b350a89292e153835512ea290c21289ab148a19ec3fc4a45854e0d544ba8989148727cc5214a39801228e2521c9ab02ce00247438eff099a03cc7af80831ace2f5c589408382ce001404149ab935629064f98e8c947b2ce42a24a3b89da46ca51ccb4f0a8928ce1968034852b260414a49ab942a27cc49284810f2a38024bac2a712ea26ac73c89890df126ae15384cd13560d540048bbb0a8a3eba4bac975054e13344d58a2b924a12043ca8dee94533bdc0798f56944b295c2a38a328d7f0c7415643558d7e0dfc1aa4a2180122d6c16c4925899a30520f8cf1901e63de2041c1f1124a020a281c53701c10dfe31483ad0d110dc623982d907c617dc30785dd0bd648b21aac2a706aa0dfc2818371084a288407986071cde19fc24089c11b5128861aa837f054e1afc2818371084a059c4ab8a0d1919140e2818a15884a19ea281c4cd1296305428180f3090221846ee4503890221846e6437f854e262476084cd182a0d740ad84a5129603e44308503142a2e3c3ff86070fa6284c1bf83b6942b120471c4503899a0d742814a13890238da281c167001a181c28143558d7e0a9c016862706a927c60988e1a93af0abc0824729805a1f5a1aacec120c600b40b3800500120b3c4a587290f6e0d52281c5f70ce6) (q (ReplayFast.packedGroup 6 0x102c44c8427025231b21a6c167113204a466f40e993e601441a681c901d24314303902a869b0d3426689f300a207240b380050a4a03a42d8854909ee1b4c4a284270046201c3db88d9239a0abc0ff825d025231c246cc1c902ce04a468b45b1869a01444f985250392181c0748fa101e63cfa292c4cd02ce0014004852509ee109c2d8869904be0da457245b18392059c002800913b635aa292c4cd02ce00244a5812902622f444d5842714fa290a205c4cd08221fa43f787d32236469a1d9c4cd075a0f7c1f183e509c2149428584ab0baa16c43ff84d70fa628bc518840b07651fe67af80f31dfd15667b380f31e0d04a64ab837b046e04a42d4434d80a227cc0e4834d0ff23b0a1a6c1c9069a152450e85590ff3181c74580e98cda03a22acce8f0ab216be01185d28ab30ffc64e434d90ea181c3fc40e982ce0eb400280090d32097c07442b9800a47aa148c38b07260cb412440e98bca17bc1b48a1681cb0ad42bb405185720144508829112e6014615c8109052203e40ad816700a216bc07288d9056a156481482cf05521eb43c6876d042e08740748d0881cb16bc02882b902120a4407c85591fde0ad41a681090e4643f44f6802d004e10842138cd917b635a40728e02901f1e443da89a48ab3059c028880f0b5e0ae4148898b0e8e1c8c013800d001217dc2ac8b250a89231e21090f2901f16bc02882b9052207247f682b5101e40cc1e9c02d07a5203e15c8109101d16be02881c902ce16bc85d8c350d3116be02889f30b5e059c39bc00512e116be0e482b9206600b40e48167000a00244ed88771b31029e12f8a3680a30a4415c894900a216bc51584cd056a252c305875b0f26108408381ef00f6029a34ac2b505521edc4a545af80a2252414882b9138628aa028c94911f20a4415c85af00a1113e132844e8b5f16bc0b3800d0bee13343eb802d004e156413a8e0a8b5f059c00685f71386156426687d7004e09d46fc405180a216bc0e488c70d2a2f0a2d7c051004213340e485e90e6e40fc10e8ff880a307244e18ff90a8e174c2d78027199e01446f9494991f20ae41488963129204240b389571a1925260b3810912ae25224b8c69904be0e4c1cc8c1692c70ae444c8290929f2b240264949899a09d468e49478392249434ac94b0e4a120434a48c78392336c68c8d0b005a17a244cc4cd02ce00140a18737072e085c3ab89d703f91cde01083970002446c39b84ab2342278243fc58d0c9121ee3e182ac90ef109c879429185223b22433d0eb0f6a258a34ac02d004e381213bc02d04ed0c1e0108baf0e3e46cc3b887b313310b5e2a485ae85230ae416b8307135a0a42183c8670212059c0028877005a326c1838e8c84eb09d460a45598902216c33686950cb50b5e27a82b9021203e4010887b0392002439285cb10622d5c2ac82d690f70ae4010886710ef17a4760486782ce00342fb86731da10a4600482908ab3119c23883950886156420e46f9884e2f42148c29105b2009c58345e98a8e174e39291b30fe628fa2d7c02123662ebc27085ae84cf099c1a5816e85731be42f4867f08ba174c15c8167001a17dc33990d308e63b2415a86d90fe61d3c85e46f98bd203cc2e98f9a8bd33cec2e9c2b902ce00342fb86730df217a433f85d308ba21dc3658e8d08e63b043a787e90fde1fcc3c687b310ce1c9243bc6e51da117a637c815b02ce003415c80090b7a0dc479a8a1d07ca0ffc6588023141a000421084270e6e1e342f48d488b7b16f478246f98df20ae23b7c2b512961e4c3db876d0552080c39246f98dd61b9615a86d912951b2e15a84cd061d0ae60e482b9219a059c62486991fdd0ae615c819507ca19fc22e8167001a17dc339847301e6072436586e50df20c742a5876f099a25141878801055e1dc43f6911d0e9e36540b78fe68edf059c73e8b570d311be60b38ed109b63fac62086988dcb072407986cb02ce3e9c372876f12762e6c34c46e581e6059c37c8b390d311b2e41886cb21ae2e3c40087ed0e9e430a365cf951f461b2c372476f899a1b2e2a38a9685730ae4777816703923ce45bd8699800a002412f8acc857325dc15c442d80461b4a15cc8f9057210b44b989ad14a2297a216c6990dd603e42168ef302ce0014004825f049207fc54f8321058110b60e481671de23ccc2168957195d1a660b38ef712ae396c65991bf129510b62668547095a46fc40342b98d321b2c2169035057219fa216c6cb0cfe065422e80f30d3223e443d87f91ed20ffc65a842d1ebe11d46eb8707803e1f5a216c54708591b2e34c88f902ce3b947808f0912ae25dc3fc86cb1dfe26b44ba894a8d971fe42668ed50a8e25143ff87d30772108421381731a891a662e985bc86370e2c2f28393065a0c6a2e9c0f3136116f65c1858286ef2e24002804d1ded0ae622e84731d1a136c81642a7899a249413ac54708ba09d20f9c0051de22dfc02641c982ce07244be81f3054e072400482d908e624945fb41c9854e0ddc15c9005138a27bc0e4437782ce003450281c98572072415381f320c24014492894b0902218470841c98392262415390070c0e26e215cc2a702ce00243b787b90a8a04cc49f8bf2854f174c00681670572449407a82a703e60ad40e4815b0b7a25f42fb86d90cea0bbc1bb862f8c0e40b22e9c167057203d43b74377a196) (ReplayFast.packedGroup 6 0x140f9835f12762ddc02686090ff107ce30481f287ab1a1415a8969044d0a46113853f0d0a045400484cd06b2059c00287a10c120f543db81f3052203cc44c85b113b628f2148c00905221ee413d82c90f7d0a460b38005001216c44ed8a1483e707cc07988990b620a447b141f3801a17dc37087b904f607cc4b689728dc31f84781453f92f21a12113c1150d0a0d642c1853f044e1cda29fc583099a059c2a3835f128a14fc37088068e6f3c9c0798f86844f13341ac858302ce00240b789790a7e11ec41b884710a612cc00f8737113209ec07982111dd6089c65448479b9603cc6ed4837800a002441b80f317323d2c5898d4c906f3bac4ed8d468e6f3bf40798f5c8a7f14fc41b80f31dd62dd434c453f9e5603cc7c5428385c20a0c10a41738f4e1a1208ac685099a0adc08a858320b5045634281150a7e13341de84eb13222de440387ff0fa60edc1f286e1094a042407c8167000a05cc39b8295129d1cde61c8cd082e73ed421081670e6e05cc81d842f1ad914fe304811489c713342c181670012181c4b18fdf18621d2c5898d8f085e26ea08ac68506b225c408a89710b06059c00281d7a04a24547ee4115899a160c15a860b12ea15dc3a388070fba211c3ac894509560edc08381050a8e14fc2718489022a075a4bac2b5099a160c36c8807108e25142a3901e92e3258c2668583005a059c00280091fba1cdc4ed90af10a636324b1c02d059e1a52375c6051d3d1a161ac86eb11b204244b889630d0a25ce00488990f7209ec1258211064a29924b8c00912c63a343dc827b05ba0b84123824b04222d5c4d9496d8d2e1bca4b1c60911b1252675c860705723a123d4c60520f51b7626682b50db90d660ad88990f520d640ad81670012258c7dc8be91d220a44266903f01062c4c6b848478fba201c00482928f53211c1ac8949108e0d644b187a91d2125a626686d907a1258e304884692931824807484786b21b2e2c190b686b3252436583590a96211c4abc6091d011b2e365894982b62262423c4cd128a211c40346cb86b21b2c304815b02ce00247468fb517c213341488b132076020c6b646cb86b21b2c1854287850e17c24a3c60720b924963038eb89133002444c49159856013244cc7b90b3e09ec44c824a919309e452388c886b30d6446cc5831d6d232604887c911330d8c196486187ca26821acc89910c2160c85784cd0a9625143ff87d30772160c0b38009094a45fc2179055183e36243658b1306b12186266854b128a1ffc3e983b90842056c00484a502de03842d985730bca13342a589450ffe1f4c1dc858302ce00244308b13215e10bc6c648618b0621847ee44db89b60ab244cc58302ce056c148854b128a1ffc3e9878d099a0edc1dc83e508422162430c6cb20b5216633686230c9a085c12681eb1fb90a46004869904be0a4241bcb991f161a647a547e196d61a647724795a0462f5434c8fac8e9730c485886991fbd1b9626685028d0b1814747464f899a193a2c1c4a50b05193e01485028b070144327858302621e5470b45838dca193c028894b0d0a259470b872511922ff42c146858fc2418a281c7252216201c21085030959193e342805100123a7c5a286070c9d1a160b3800d22c20144342815b0e96133407c819507ca0edc3ec911b171e41e23a5c0510e96218c4d4474b80a200340b391611d42218c13a468580a21a1474e874b12492066131832104911d2e23990628d0b059c00680511d3a13348b086e504ea1a1405589f08dcb014442c46858f2a386a2edc051039241c21a6c547128903a60118c7c80a30d342ed82b500a203a405386070d091b3633686228d0b04c40048e3f00521c8c43345db82ce072402880e90bb6029e1a680a701d20cd481a44db8d0a1af219ac0090f7209ec1648335048d029e0b381c901d20024366896902ce072407486cd0012029c26d4695856a29ca26dc005188a01347f6434d80a203a434a84db069a181c0988a211c7e42fc4e08277084e0c444048d9c8d2b136c0e4805101d21a2630390ce8bb7181c34a44db89b60d3434481c901d240cc028874b02b604240b3800d001204c41b88e032052009c0d590f30e36176c213826b242a35a2366cbdb20661a647d846959fe2313c34c90ce89b703a426d8914869b03a40288a39069a1a2607484db80122d442a2434d8c0e24b2074c05101d21a241a684db059e1a5430381310d99136e1a686e5069a1a2407480510c0e0bec4a5892510c211746fb896509b63fa21a6c34d0d132064372868901d23ed240cc6891d191b363ca8df68d13014434481091411058e27682d30e3e46cc3af87b30246058c88946898d9a1a22394c31d171e201c3db887a8d9b03a402886cd1386002440c89730e5120662668549128a1ffc3e983b707ca25b41f0472997761512366c9c310311a260048b570a8916c677280f31e890b1e1638e5a82df133420d9143084214dc0b740e981d201440b383ad06b6002416c84730d120e2c1c985dd0bd60f8c8a1825f0a1648fc07986cd065914962138d9e876706ac2ed416f906e2512074c0e902de1ca41d9440b8c0e43121d9c16f069b01443038ece82df27cc0e4816702de2f5c34c902a824300840a1812082df290426689f300a203a408482eb128e0d3416984ed076612ac22e88070f6e0aa4157816f02ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1764304902c817302e404b414d87ce053205cc02f0dca0c2a026c5fd0099025e05c816302f2025c27682d312c2051c18f8c88812f025c05c816302f2390c883894b1d9d05e613c81b500d205e20b1c0b9038213b4169896102c600840f88e2e8383025c85a411980c62c4a08ac25f21b1044e8768b3681cb1edc35f40b9812e02e4072811302c6431c36984cd1d9d044e0168113205903964b280e509da0b4c4b0843281cb4104721864f1d9d02e604b90b50c0e409204bc0e50172025c08a82d70ce60e9c8ad81471312345208ac0e50172025c08a8549175e0c1c39f87ed0622024c857880901223634717842714b2093445191610016092208ac0e50172025c08a90af084a0dcc682802704620c6471741158ce6456c0058a071a0a001c1188211045a07840f1805481cb025c07289a3022700b44cb40e5812e409401686a90da502e604b80b901ca044c08c815b0da6009c08a8e448227152418e851f0eee1562072c0b9012e03940898119899a3b42089c549063a09dc1838c0f19b903962a484ad0da62004403802d0ee21edc07290428173025c2a480b9216e0c741838d050462084c16480db055a1ed43ba81190e4502e623a90b6812f044c05c828f0382234404b4293a262272a0fec237002607f20e0c2931876070471a910712963b02158c06904910a4e81682cf0d0a172c3db82a9056a3b02141c31904f20a0c4fa428f8226428c05cc0b9051e11cc89e860d07bd02e6158828f0df6219461585f90bfa01c40e0827b0526167c123865d017219c429b82fd04d10ac60849025059e01c43308e2f12c213840d686f5035d0a3e1d49160817338bc013871d228a1c8c3c89107100e06ac0388c2d185212bc15c84e706220c5c189824b049209ac12680b9096a43ac0f58487051e0ac43e74293985601c436f81731c5d075e40387dd0525044e08990c9216e11cc252815b06ee391403884590c1e108443083dc82270b6c089869306e1044e17d847303ae0f7c1f1861509c2044a17dc5f3063a152c08482fb0b0640945e682cf09c20ab43d888510d7a1bbc352883d0d390b6e16d90a30c161a4e3948685899a3b02305c31d205a0b3c06d82ad09c21ed41bd89ed1a190dc618e827720590b6e30584a502b604241d4807106e1075e5e184a502b60ddc18e854b05b606ac38a816b09c21dc40eb87b10e31182e17d84748b07201c3db82ad059e40922acc7b713ca1c9204cc07104be0924326864b0886026223ac31d04ee40921bbc06b08ea183c44d42fb863a152c0ad811505710b6e18e854b060e322215cc82f1c5d075e812837b060e33720b9c0270a05045603488c88227478406d40e5863a2792041c083022603942c1811481cb05cc15c80830226059c00286090c0a21d42ac84cd07a203940eb82fa8573160c041811303e50456148811511f2181452541f39e5a03cc7c641d783e60ae2082c01f1971020e082884901060ddc082c5830226020c08280091e1a2fbc13d82db03ae0842082c1051092182a082c1050c17160c041811502ce400c46e89468b63181480641d785be27d2082c957010700140b384a502b603e408281f303ae020a29cc607066b458485241d79092075a0f9c04d04520b6c1c982c103f9020e0eb84cd001204140f2858302ce0cd429c80830c0e07ca29cc1e50c0e1e5219ac115020a07940eb84cd0b06059c0048335010605cc6188b131b1d0cd600691610e95041619a81050a72075c266811502ce003430283d122c21c247db8bc9038237da082c1d7099a002415a85b10d261b640838105100e1f7446188e8866b14e4342860b03ae160c15a86d9100e25142a48335203d1a4e3ab87590f1e1ed4500468583ae25e4305c5831fb914e630485388b631b740eb453983ae13342c180090a7215241ae86d3128a00a401187ff100e1e343e987b70772280421084271fb637b466486931aad14e62d881d7099a044c2c18c21183a3f5c15a86d9100e1f744a284ab07720edc2a085390912144439388110c0e13c22d8c1d70b0600240b789790c9e260a29fc0311005138e8a186c70cb508be0da827901220c641238327045e26ca0ebc1d711b10f568b08ece86ef05cc375411382261e9c08981d78c0a05cc76741138b06044c74a837720aa13340b9905d09da12ac3ff87d314ae41640eb90030f1a04240b38991076e10841f282b910b1075e2c1811302e6251a089c1130b06059c00281d702e6138c46c411382e623642c182b502261ed4154874705a60b3c8134113899a0ad4089437786ee05cc2c1897f1d2a04540048f6d148a41721bbc37707aa04540048109094a03e42b6841d0842160c0b3800d22c2264427690b487ab0454084858302ce39dc006916112910dde46c81150212002425284cd056a03e44ea860a86b300bc0b1431f8042058a0f9cfad17aa2c4c6b241f18d5634120b9c8f9022b0d6408a81730b0607cc0b381f11452001430483d506ee03cc5d6804c858f1f0418f41f18b060d6408a817303e60b1c26681f10c120f4407283d59e1203cc7b441f39f2203cc797417382e6045436541138eb2201408284ab02261c8a08ac11503e61a142c1835910920a467b680f31e19089e3028f0683e70a4411383d5022a1a14266835902ce001429f80f303e60d7c49d8b9b009a18247af453f822a1a14266835902ce) (ReplayFast.packedGroup 6 0xe460f181df0012242a05bc1e303ba02dc3be42cd800e17da13ec5dd03ba077c2f2818503060cac2b7423b87320e748b7417d8bd617740ee81e1074e00341d5813702720b8c283411387320e4c1ce838b0d31029e1c9839d106900fe00f83728073093421085ef0bca0eb458286a50072020c02b803f01ea2afc5fb8051073e309201fc24d00ae0eb42f583990bde0e741c5803f04760b940538ab316ce2ed40898bb1059e05c42038bb907d222c2053c39d073208ec0f18393057a05f45578b6b059a2dbc59a8789014e0ad401e88aa82fb020c1cc8393073a0e2c15e827d1556455c5a88b450f1203dc0be83e90cc109f613e8ab7156a0ad401690ea84fb0e641ce823b02862f84053c1df03c2087459b88cd11ce1e443ed8c22807f078c0ee81b1049a044c01f8aaf16162dbc00f8763166900fe0f181dd0362080412681df03c2029c55b89ed00421e443928bb321d6442c5a281eb0fba308c07f803f1115029e04183ad0bd60e641c985ef03c205f407b8b51057a2afc0538c2502860ad420383e911ed05f60be8aa900421d8c583417d804e01043b18b388083009c0f181dd03c206ac4d0872321d61e4415a81eb1556010401f888c8227020c1cc81dd03be0e4c0f08ab3177a2d9c58780f7167a0af45c6814314fa06ac46d87dd1846232a02bc083000a078c0ee81e100ae0e441f28bbd01ea2d9c08981b113422c3a089cbb107fe189201cc6a500e20ea41d685ef0bca2c1412684210bba07740ef8393073a0e2c0f08039022605f401a8185047a09f409b82b9002209a4322863f0cba17dc364869284fb0c440f181dd001e0044064827d048210c4588802d161510c6014802716d509f61cc8393073a0e2c5d88b0f171a2d9c59e8ae3005206ac0c8816c82fb1a9403883a902fa003a120c1e303c22ecc00083e50f1a295402e417d80721a9420b83ad0bde17945828393073a004413486450c7e0d6c0be823d0cbd05f603885dd03ba077c2f2838b0306138c32d85730cea1c12089c3ad0bde17945828bc5075a17bc2f28b0507260e7401c86a5075201c4007801104d218fc32281dd049a10840ef8113082e00d40c28311047a084410a8217059207ac3c8878f0e821ecc1568ae9168a439c5ca411380e2450c0f181dd036209340f0811302fa129413e888f16722e5415a90eb13ba009c164843082fb01c40ee81df02fa060c11e8a2c82fb2ce40b78b9e822701c48a183a90bd617741cc85e502b6044c2b991610d5e19aa089c07122860ea42fb839903ba0e2c0f08675097204e417486428137008c0894039849a0eb42f785e5160a1a941208537082e026c1c9839d04d2191431f807103c6077401c8ab301962aa41d4842111761b1431183df042e2aec0be81ea8d8b0eb42f585ef07ca101c1da83e30fb2487c270911b095e2afa01cc07107520eb421085eb0bde1b1c36586c500721e440f582170c4622ec1f284071766007c90f8b248d9701c445a46c787320e4c1ce838b15c6263c4528b0e8d8b05bc583898f15a900e63a087db0e460ed400f803901022b4a04dc6a500e20ea404d46bf83c607740f08bb300021e3459b81eb16222dac01f804103562232352c3ad0c9f17bc2f2864e848300d412083a901361a922e7c6730b9d1a961d685ef0bca2c141d6801d05711a66592898f15ed1a4e34b87048cc305c45a5464fa4461142326c537062200d2312c60917710e460f181e10721147640287f10a3918862c884d88c1f17ec312452f8a624522294c5290a5e130214fc29f01e1166e2fe89b486db148c2c9839483970db409d81ca8b1f15242a38f908a9f1f2c40b854e83f718040fd44a38b361bb2151c4a3054510ee014872283fb17f40fe42ff85fe10ea08dc11b23650b7e14282de845308a42c745c980d204c4007410f8b92043a306cab909590a3e13f828e8b07160c305c60b0a92152c845460ba126153484245839f0a3dfc2a38f7c85430a8432e45598ab23d5c7a785471e9915668b6854d0a963f8a2a0c01b16b1132e23284ca844704041114503a0323a34266903485470a8c07644f588fa1bf2276c5f90cda1934324834f0b261ba2273c5fb22c1132e29186208993109c20944878b660e5223ac2170b4d10ce8c383c70a4629fa1f3c441078d0c4e8a287a485fb182417e802d06261aa4281431380060c4a149c4f5052508be034822e86ff0ea489243779266249a111c70b044505ce034817286e3180434c40df8bf2037a145c0630515036600a80d886b301bc4de431f80de1de218bc06d10310c4e2399143083614dc21091b3176613841f283dc8617181c6c743078c0e3e3a17ec08305710bee29b818c85e3133473242db874e439216bc26b10d502463e48319012205cc1b18a6485730ea43fa428f84e60b12141c9cd0da108b600585f683830f943b2417384f206d4178828282c701c4330414d88be1b1205cc6051fd1025e05c80970bb20d640a690c68173058c0a68097017205e42ec802f09d6343471a83e90e1226543ef90c907b2117437d81a482c7123c05c414d8172025c1168179005e13ac0e081730992132c266802f09d62b2c5638c8903561c7c8d981630ebe15040a6422d8172025c01784eb0462190c18c82c912c20be4281417389d605cc5c283e9191107c63028fb683830fa40b1d1b306fe2eca05cc0970172)) (q (ReplayFast.packedGroup 6 0x2eb425a88a516610c6e2838bec834703dc0d141fb83c6077c0fd41f5802207d405642e78016001c1b442c1874a454215dc5751465090e01f8b82834707740ef81a2841b01ac5be41fb814207d601c8368837f077c0f188ac834715a4037818482fb097c0fd413d874e00fc2f585dd0bf62b5c8b091270a1504b62ee85e507520eac2b840a797c6010a023cbe3008d00fe096803f0752029c5f7813d01e603d4024831b0c0a4584600413d825a029c5f781dd03c218143048c01117a2f3a09bc45d0485029e01f8473014d02f605e83ed00f9029e09680a7156e00fc0b88b15003e078c0ef8459084204dc5f6808b15d2035409e80f3168a00045ca873d032201fa09ec12d026e2fb401f845900e20ea400783bf07bd04de09681bf17ee00fc03891430a6e029c55b8171162a007c0ee81e10a2625bc09c40a7807e01c409b80a7146d04de096813717da144c31f4137807e01c40538247025a17ac2ee81e303ba078406c801517de0ae402a80f301ea0c6c3048bcf02fa083409e40a7825a00fc1d481e303c2029c5da801313020ae402a80f301ea144c0fa831b17da03648b086a4814f00fc038812d0bd60e4c2f2839d03ca029c0568269026e2fb400a81a3057203d426c4137807e01c409681e5014e106c0708b45049a078c0ee81e10a2604e409b83db037e01745fb8217099a0aec0eb413783c20774289813909c214dc0968b4517de04dc5fb82c1099a1b74254853f179d04de0f081dd027204dc01f83a907320e4c1c585690ace140425c832d09620b9a289c12d01ea141e0418bf6815b078c0ef80110141029e01c80a717d900fe09681e303be2fcc0568ae900c616d458a803f17de00ac22f850701421084538450795d2004400c8ab7080e2fb201fc12d17e616d458a80ad15d2018c0ee81e1074e06fc5fb803f0272003c13e84e100222e5455b85490d3100fe09681bf17ee16d458a81e3015a2ba45f981e101e60e440418b9508422fb406c803f156d02b60968bf30bba078c0ee81df0bca141c07980f5168a2e545fb85710322152401a889f12720c4431c80ad0b6a2c52283c12d03ba07842838b9500da173413e45078a0e17742f2815b0ae207740f085cc8a0f04b45f981e303ba078437a8b950a262f3c0d88139162a138428381bf17ee152440f88010fda09ec05b86e588ba1182283c1e103ba04b42898bcf026e0b8c28345b583c6077403485b48a2704b410085128dbf2c0c2a38af48cc32e645a5819115dd18fe5e785138a26213231cc71f0ee644722e6c139025a06fc28085078c7e2fba203c5eb0bde0f34203413d8a0e04f2203c4070b99137e2108bb2896326041c9839d057248fc008823fa2b609a20aec393073a09ec47791270496091431c89e6825b04b40ae81bf185506d60ee81df07260e2c33b84b9006a0614196412d825a1b94247815d01ea12c426f812d0dca07740f081371082140425c800312ce0eac0da82c9002e19820dad141003904b626f815d01ea0eac096800f0bba179403682b90ae904b6096815d01ea0e640f181dd0716078409b8055027208c447f412d82ba03d41d5839903ba0e2c0f086e9025a1cac09b82e7001e06d40ae867707560e64096872b071607740f080f5026e0b9c8ad82c907260e7411f826904f6091418886de825b057426f84b101ea07740f0812d02711ba60ae80f5075645a226fc4b102ba03d41c9838b006a1ba41968677098617ac2f284de8dd307740ef815d01ea1baa36fc6df22cd169615a85a48963057407a81dd03c21ba437e84b102711bf601a839302ba03d42fd83ab07161bd4892832c8deb07740ef86ea8dd3057407a81dd03be0e4c1c586e9006a130c33b832d0dd701b40c246e982ba03d40ee81e1027212e4547428d887e0a32372c15d01ea0e640ee838b03c2210447f81368cc31b7c39187b50552198415a860517911b8658382b5161d1b7e012802b15511b7645f817d06351b2e10e90ee8d8f458418d469ba3661c8c29b87b50d3600d20aec15d0d8e1b2c45f88d28d971b1c0ae831b11a605f60ee81e102fa0b8c09b804922c11b1e0ae860518bd1b1629b80348d5f09a412346a58bd617741cc81dd0716078428382e702790b062f585dd03ba07848e4415d82ba2d5a0afc3f31111057662481dd072607840ae80f302be0ad45e28c2b10420e9c2898afd026e04e44c082c909c22b2416084ab100e1edc1568311006a2f1c29b8b2b0d33007c8d942c183c6077c0f084cd01fe0404609888b0036035419c8b2a82bf03cc62481e303ba07846158513026e04e416484e105521ed440284ab099a304c06c81b5159229d4595415d974a31240f181df02ba0ad45e28c2b02be06444568afc82bf0ad45e285e50bd613640af82c10a6e152461d847311050b060ef81dd126a078c44e85dd0bca26142568571100e05c439280ad1655057e2f285eb09b2133460983f3079105761c98399058217942f584d903c6077c0f0815d099a304c61580d91592057c4678897007a0fcc4ac415f8bba078c0ee81df0bca078407e819111b62bf40af808b0ae223ea0aec1dd03be256c4d3815f02ba445218dc5dd06351a4e1f981948cd7001400185dd03ba077c2f28035030615c2330c60516b5191655e8143169d18fe3028c008c4b0c4401a85372365138e33b915a8863078c0ee84810195) (q (ReplayFast.packedGroup 6 0x15c02083590486038422c85b50a6e159c22e8075164a2c3404b8b1480eb090c038802700ea1c94403838b07260e641ce8ba1128a2ce203ac357105d010612181e303be010403a807715ba2e6c05485b500c6099458681fb015a038c01390f3014901de03a8057073207740ef8393073a0e2c0368077133a0e44085407783ba077c036899d04f901d6020805700ea109c5cd81dd03be01b44ce81bf04f901d62da8057008201d45d28243004e01cc0ee81df00da04ac195899d049a060c335898f01062afc18a811280eb07740ef8b0d00da0cac4ce818301062c92020c5cd00821c743b885b5016e109c03c8b2b084e090c0f181dd03be07840d58075126201dc4c7819104be2d4c55588390026202a05bc243169e2c7c0c8807b8356059432680b680f32cac12181dd03be06ac03a8931131e06445558241167901d60f181dd03be01e44988075114d01e60f181dd03be01ec03c889482272ef40898241157d04b629b84c8824b109c8854041824a1734121805703c6077c2da8041115a2bc45698725105e1fcc3ee854915ea0eac33b915b0bee059c0ae404195fa16d409285cd00822cac03180ad072217341218057007e0e641c581ab105e1c6c29b9171006a08ec17482c90ce6258408e84e10c8a13142a48c488083018c0f181df01520994056824d0b6a090c1cc81dd07260e741c581e1025a06ac000878d047e01045dd8ab3167e10940a188e08083090c0cc8abd156e10940204199807e2cdc35f842517ad04b601f8b1f161e2c9c55484250d7d04962e6805703c6077c18880010f1a16d4092812d15a62c440548063115a093405682fc825b00d4000878d0e4a1f743f985dd0bca056c2b8867703c6077c31f812d072202a40318265049a02b411f91e5033108fe5618bc1166e2f72096c63f006a17742f2815b0ae219dc0968393073a2bc4572861704d608fc12246178cee090c3038907096a2c04577845d09fa44f437d83dd0c2e1a7231fc03502b604b40f181df115a2b943038b19160105768f28af8824b0c4401a87250fba1fcc2ee85e502b615c433b812d03c6077c09288ad15e209ec90885f715f21ff48f24125862200d439287f30bba17940ad85710a6e0494578841508ba0572092c063024917362da85078486009c59543bf8042009c554431b8a9a20ba17ecb0f166e2aa203bc1e303ba077c4cd892900ee22820dec243005a00bc5ea40b7804e06ac8ec405783ba077c0de815b00da02dc02b8311006a060c25880f7010648f418d80510fca09ec4574057837a015c17e81a318750bf628381bd016e015c1df85370486078c0ee8c4905fa2d144a288070e4a00b40138bcf03622c5217ec06d04fa11642f585e509ae144c12181e303ba0e2c1c982fd073a0e648ab81b1160e009c8d984eb08e62d2a289c24303ba07844a284cd100e1edc39282ad0222045c4714507837a02dc02b83bf048617742f280f70302020c2b7831b247a09dc13d8bda877f01b40ee81df01c2061407b81bf810630d2085c08315ed015e0de810b081202dc12181e303ba015c21283bf037e2ba413b82ad15ca1ed40d88723004e2b4a0dfc1e303be02a40df8265049a2f045fc89dd16a50efe0de806d096202dc12181e303be0b2457e80a904ca08ec5fc82cf17b9015e03684090962078c0ee85070362173402b82c90a261c8c3da82ab04762b4c12181dd03be0efc086893101f62b5211dc1e303be02a40df81f5047a08ea02bc1e303ba141c0d882430c82078c0ee85070362077c56980a9049a015a1dfc1e103c622440ee88e1016209ec478410b837a01b420484b1016e078c0ee81df03c2109c28383bf0592042c46a88e1112201d4476823d00ae02c4478410b83c6077421385070362090c34c810b0c7d1a660f181dd084e141c0d8824303be229c498807500ae1906013863f80da459c2e6405783c607740d8806d0486077c58a82ad0f6a1fc44f68413155214dc4c0805703090efe0f181dd037a02dc213850700da1024258824303be0efc320810d114e24c403a863f133519060f181df03c22354448807511da18fe11e82148a27090c0ee81e10a251736121853f162a441c3f9450780da00fc1cc838b05ca141c1218bcf0c8214fa1dfc06d048607740f089af1202042c38e87ed077e14fe602841303ba077c29b8547030a03dc5fb4507848607740f0827717d20efc28384130fe61c94289c111022e2382283c1dd03be14dc2a3818501ee2f6a1dfc24303ba078415689af12021ed40858722816f06f4036824317da0efc05b8bd309620c4413b44b18bba07740ef85e5006a1cb40c140b784f60efc60481e303ba06c458b8c19037a2fb401f85dd073217941c580b7042a0b2417484b10ade303401a85470622147490c44b18486009c07b84fd0dea0f8c29b83ed88ba44a205bc24303c607740d88b17004e0efc6048c19037a17742f78485180e117c05b8c0d01ee1bd429b9128816f17742f284a50a8e15bc05b43bf81c214dc22c81bd0ad2229423983be86270c4c38e43bf84862c5c0138c0d013a301a0dec38b07260cb42ee85e5006a15d491e826b08b2117412181e303ba06f45ca84b5162a06c40b887c6837b0e2c1c9832d0bba179401a8575247a09ac1df827b048609ac22c845d114a0fb420681bc87db090c58884b517210efe121845908ba) (ReplayFast.packedGroup 6 0x3ec13e818301c60c4456981b104ee2b9207dc04115e2032c03c805701ee03f206cc243019601e4017804100ae01b40ee81df030a03dc05b8af48197010402b806d03ba077c29b8187030a038419580f70dbe2bc2020c5b5008102de04e82428083032c121850700822c9407d805703ba077c29b818701c20cac58f8547166101062838057019600e412181e303ba077c0f080410e461c6c3da873901fa01e429b818706220cac0868547180a2d7c61980d904ee0ab45678be9059203540a180b6821b032c62440fd80ae01b4204827d000a00e42f585e50092055a07dd1b309d601e2020c04100f214dc0708c3a8083141c02b806d0072090c0ee81df0e4a201c07d8537030a03840028049186a01041e540fb8a0e1c9440380fb095e312207dc24309d63122065c057034616d40658c3b01c7090c02b80f70dea14dc03c802f0f35032e121805701ee1bd429b8079005e07740ef806d03060c444ce81a3162a2c7c59885a10e4a1ed442a82ab0d761fcc37086db082619442158b26816719dc54740a784860084016803903c607840de80d9156901e603c8c2b007202962708ad680f3015c03c81a30072078c12181e10b9a029406c80b301c6029c07d8143019503ee53b824281c746cc5fb40a78592015c03c81a3014a05c42e680fd03c200e40f180d90166077c045824323660b3c57a8bdb01aa084c10b80e30286029a071c07900ae068c06540a580f2173402b81a301c501e601c824303c607842da8079004e029406c8b1a80f3015c03681dd00f2077c4ce8039027a038e8d98c24819700e412181e303c22d2c07d80d900422aaa05bca81008502ce8d98abe80f3090c2ee85ef00f202cc2428b1b004e1c9442b8c3300ae090c03684b117de0c4435e82770dde06945ea40b3987600e40f081e301b202dc3f6841508ba2cec01c407980ae01dc07b80390486078c0ee81e100ce01e405980d90c8a032c22e84150fda02de05b871c816700e41d282431696050c55d80150d0501e602b8067048601e44b381bd17aa29dc1678bee80f301e402b407780ae00fc2f585dd01c6142403b807980ce10c203bc07903c200e40f1803f0bba17ac071850901b217942b78077014a03f40f181e1112607744728679048606e40db80b30162245c47986570cb2246c319891c81fb46cc592407983c200e40f1803f0bba17ac071850901b217942b780350622090c0ee81df016e03ec0a18079157e2adc49c810d222d03ee8d98b5080f3090c0a180fb01fa01e2071c5dd0bca15bc01a8311048600fc1cc81dd03be0e4c1c581e11232274c4c3810d146a0b94071814301f603f450d807913020af2071cb51222e2d1203bc243007e17ac2ee839903ba0e2c0f0850b1232274c08682e91469015e0718113028a015c45280570072077c0f1808b00ee181409140778072077c0f180570116038c0b2405781c6044c01c815d0032015c21085b50afa090c08980e3220e1fcc03b8c3d1862058622f841080ef090c013811302de1c8c3da8077220e1fcc3028c1f082605848898bee82df044c071814482bb044c071814501c605742da860502cb2c045978b5b032201da0aec5b50247044c5cc866100ee2c6a089c0390226006c00c8003071617741c985e502460cb401a8575247a48fc60d84730e25048e09e8038822700e41c9838b022600d409e832c8227038c01c803f15ae06ec0af410f8a8e104a071c0390bf600e41d285dd072617941c586c70cea0d6c8b082ba81774534091407b89fa2b5a03ccabf222a2ada020c4c716f100f6336864a807300f403c80391826020c0d18c48807b01e401c806f034607740ef8185007a31240ee81df00f200e403781830622061429b81a3182617ac2f284d70a262d5a01ec04100f2105c01c806f0346304c5fb816f168900e603c83a900820e4c1c58039007a111c03d88bb017619dc1968035082e12e41ee40bb80f600f401c803f0bd61774071850b07c101ee03c8041007205c4609842107ca0ffc0528bb280bb12d45248960807b2e9460980790bca17bc020845b00ca07d401c8171014a10845d983e50e3645c438e9145048601740878b0703560f7c03d845d007a02ea087c07902e2090c0a1807b03562caa03dc3e50486467408f405d808201e460985ef0bca116c03281f5159100e603c8041182600e42f785e500ba116c039806503ea0da403d8407159101ee03d8aba815b050c1cb87570205017602e80e3186223ac03c8041182600e40388a3680bb090c0f181e1005e1c943ee80ad01c6043c1f2805d0462237a087cc130eca0102085c0130b3502b660980ad07d22b22071c0790bf20ea40208447117619d436340ad848600bc60984df008101ee6098407185501e607181df0bca17bc0208453015a0184228807b00f2078c60980392306005c173827d0bee0e641c982bd048600fc0ee838b03c219d40da8b57178a2ff417482b5021d038e2f285ef0daa0102056c041182600e42f285ef08a60b9c22880ad22b502de12181e303ba00b401080a503622ad2056c5ef0bca010422884531012304c1c9838b065a090c33b8bfd1892025c5d240a5877e090a03dc0410bd617740f181dd03be17bc2f284530c9e094c002918280f3060440440418082304a03bc243004e1c7c3b9807a80eb0eac271405783c6077c03180a08083)))) (q (q (ReplayFast.packedGroup 6 0xee07f82f5099e00ec0a44417856a3c52207cd5d0fee35ea203c5fd224d100e21b80ca8803119c5a143f589f60f6626a80ca814702843a980a287af0ed44e7840e879311ac20d41df8bf60f840ef83de878b03d423f81d2839b00640e643c187d200941ec841509c214dc1db84c7097d0d163af811e834f02d44218345034d0efe00d804c874704ec29a86a0852711f414940c589360312022cbe300890e868b886f6873b0ea4419439b875617da119c233016d0e662f3917680b308c402c4395803e03543c5871a87270f642538414872300141c6c4fd0717131426083e317e216cc2c48b8b01950d0633a84fd0b590bce15a906b099a413a108c503043a0a3a0d1c341034507862fd8171802a0dec58482f31786148c2c885b903c2032a076c06502e1030629681ac812b0ad428c408785520f5c2c3405984220e94202801516120bdc04a8059093e003c060808701d90e062138b4c831b06340c283451541031606285c486e311cc08d42e780b647141e442978bea092412381ff153e0a5c17341c581920714068436d80e205c20e8c18503a2062a073c06d23de15ac095832b01ce062a037c5f30ad201bc262409f8be6027a1b2c3651e6e13fc852436589fa1404793406f8be615a403781b10985029e2f980a709890a6637d865c81db0a64076412f856a3d4a063c4d506ce0d942f085d507b617ec22683cb186e000c00a86770cea10742428281018d03c63048f8a818f17841ed85d50bbe143424280c7025e03c432e83890e09031e06380c886d30b445394367878a0f0c00285f309850d9625e84bf0be630ba1abc5fb223224341868ac115ad055e1b18156867b17d4311861f052e0c5618680b685ff0c9c05b42fd8bf60f0a0e8c36703a102d6552833880f3127c03c408d811a1b0405a42e786820d9405b42e584f6092c3dc836302250b660368186858b19b432d42bd8e2617fc5ff80e305190a7e18f920b0ada0cac3de41c589360a7a063c069038a070c063824b148e0cb215dc5f90d990ade298849701950a961fd80ca852711b406541cb8396073a147cc111fdd09f673682b51ee909c676082b520c5094e84a88312199094676682b520e1090e1ff8194823b00b408e42419f2e3e6c2a38fa6847f01242fb41d3a35e074c27f811108d216cc0ee8bf10aaa032a112c2e30a0a089211dc813172617c2112c3e307c20854109861d0cb21a8a0fdc183057107d666881e399da0ad464d41e1892a10041e341df8b720f1c24a81b683bb130434684c4810b0e9c008810b0bfa08dc0948085037d07362fd83c7089604320dfc3ff00b106f67f886071f6106ee2018557019506e62f981d309fe029a01ac035051d06de01a8432836b00d41b641b1806a132a0d1c03505fd066601a8292809b00d40264187806a15120c1c03506e1046601a8118830300d42374171806a0f020b7c0350701059601a82d882bb00d41384157806a26ca0a2c03504a104f601a8ad0824f00d45764123806a089208dc03515d5045e01a885c822700d41c64111806a1392086c03509a103f601a848a81f700d421440e3806a0e8a06cc0350735032e01a8394816f00d416240a7806a0f8c2d98bf1098218dc1d0409f8a02149a04ac643096e049c18191c4811701ac35b4079812a300a02bc0112325010601a858909ae13f45f8848707c500fe09c830302b100e61fa8654806b17bc0ef81dd03c617742f5803900ae010400c8061014210842e6803501ee094c29b87250fe6104c020805700c2078c0ef803900320284210808b013e077401a899d0b9a03dc39287f301c61c8c3da8183062209745a7833d177500d62e680570072077c0f180410116018400c80a108421c943f9803f01c60cac01a853708262fca01fc0a70072077c0f1804100ae018400c809f04ba090c05b8079059e00fc5a082b5176101e62e687230f6a029c121869b055a13ac18886c500f100fe02b803903be078c020808b00c2006404f80a10842077416482a5007e01e429b8215047a061a05bc0570072077c0f1804100c2006404f85cd0e461ed4053839904ba457412181dd03c229cc15585c70c49029e01c81df03c6010402b80610032027c1cc825d22ba093412181dd03c22d445de8bf7056a277487581170222236a020c05700da010203bc1cd14b1010602084210486029c01780b7019613ac312803f879a17742f78057094a1f54242803f0bd6142412184eb005e1c943f987230f6a07740ef81e101b20cac03b80e3056e1a6c15588d702022d3c2a38b5e81c7038c02b40d98486078c0ee8035137e1f9c29b811b1629032e0208421014e02dc121802f0e4a1fcc6248c3b00ae03dc54286f4816f029c02b81a3048600bc39287df007217ac0ee81df0bca312427580b70a6e061444180050092117426c83d907ca461a053c1e303ba032c05389230a0d032e02b81dd03be01e429b818501ee061c188804100720e9412185ef0bca032c22b85ff0e461ed406c8c1f184a2fbc2a391131866458461840d980ae07740ef853701b20612071c53f17e5036602b80f7007200142f585e509b2057a065c0790a6e1c8c3da888308e607740ef805700f214dc0c3831104862fbc156827705921ee45ea404180ae056c1218041019601e401780d901c602dc3c340e380ae0104574806d0486078c0ee81df15e2) (ReplayFast.packedGroup 6 0x124022801f0259011608d84d5017a02b426887a30e921f44392873b12960ad441d80450129046e05684d10092046a096c4d50237018c1f740bd815a134403786b9016214f43a4804900c60fbc8e784d4815b01bc35c8749084e02b408d8791017a228a08dc06f0d7202c45df853c817b01bc35c8749084e02c429e80bd107606e48ed877e817b01bc35c8749084e02b43da80bd10da12bc39d40bd8f4601b43e88a010e7502b603786b90e9201242f987db0fe20ee426380ad11460f5c29b84c309ad02b605887330a790116010842121d61994056824d075e063c02280d3015102c60588179117102c603786b90e9217d402480b10046135448884d1084e00c4451802d0efe06e441d87a300d21cec26683b90fba1e4c3db84b6816301bc35c8749009217d42f984c509aa244426884270e4a442c39d87f3098e133441d812d098502560dc877e80df1d2404a84cf00e201ba04ac071099e1d24024886d026e0254451896507de14f408d84d10e7611740c881d700021c6c39e8745017a02c425a834483af0254451873b099e1d240eb83458efe06e42714095812a00c401584df1171025630487a311721cec000878d0e3e1ecc04a87d0816309ac05888b7049504de26787dd0e92135427388b9026e20ec1a288a307d225541db434582f20d1429e413782f214f426584cf0fba1f7c3a484e5009217cc1f4839f076e10842638459026e1302273c4d5099613163d1821d0e761e8c000878d0eda1f420ebc027005e1312037c06f1076075c39d44e591460d1639d84cf0e920d14271c94b10750d16265804900de06e4053886d0efe13841a241d7899a075a26bc9551075133e26b853d12ca228c26784d709bf05e429e44d78f6e1e4c3d18725005222e43e88519056a1cea26ac5f91a2913462fc8d9e899f182445c44cb803e0094262c53d12ca228a25bca010fa112be2668549123d128e02485f3090f1c7439287ed08f31f748f2426184c2018c1244475869e191c60d442f885e093c03b890888cb17e42f14337866e08521eec3e508ba0f721d0cb73083a110c06543978092002489083e724761194295847901950d461f884f307c10d160d58143068a0e5a0bbc17702cf00b40b3417782ee37140118c7682ef00a40138176860b0c14837854d20c10c162a4854b20cd06b600f878082ef007c6524167804e008463d40c586a2128a048c2c908e901262fd8048810f0b4c4b04049835a021c02480f502ce3c82024c16710de05dc23e85fd02ce02447d58305009102460d68177018a056c15a809082ef059c0bb83a101e61c3a1d0c1671f0105de04381ac8093059c02481771f910ca615a87fb0ed90c160b380490bfa3f2428f8a1d237e0ffc663428388560dca0d6c167209d05963ce81af035a0ca418240c582ce031474941338be60a0a062c16700923a8c0628ead026614140438e4c826704cc0b380491d4600240b28ea5000a00342e48db108fa3a0c01483e308ba0e8475783f98a8e44a21d0c16700923a8c1f080c51d5a087e30881ac8267059c043892e818b059c23e86071d05024607c809102ce002443787490db2201c06283e109c2207c0b28514818b059c2f9800d0012184434383ff07420b24099897b07c609341278249048e3614062821e874321a410990990c0e4062137c60d020d087e0028009110d02460b380492101021e0b380492102021c25b816701220ffc10f84e109fa09ba10fc167096e02441ff861107f604240a985fd0586087c67c90991d5609bc15a81430d0223f210fc3e3096e02441ff85f30c22003434383fb0212054c2fe82c30d3a16140b383a119f23aac0a1821d043d0e860b390188123021c25b816707c2138427e809104df33e484c8eab0042050c16982b50eb9024604383e109fa12dc0b3814701220b3c24342118c0e3f4a0bbc4af1f95021e04382d3059e0b240b380490be6420480c90990426085430986150d3e19641ef4087896e021c048c16700924204755814706f60ad42d2901909c20aa410b802d0f5e0e842d4408782ce12dc1fc8749021217f40b3800d000a00247558cf9056a16944ee8087049a093c108824704923614048826f02ee17b225ec5370f3912e60138a72896f059c2fe8fd08963108427b428393921bec141879c895f00240b244a78aa2032a119c2350465127e02f824b06660572173c01505cd02362c6808c89370e9427340458042011201dc51b00750246034809082df0a2c0b7429780160a5a172c59f05c9074e07a81d28377158c0dd423f801a08fa150c26f05410f9e00c83e6852b004c14a41298bfa04a2088c0f50221055e1808156872319d41c8406f81ee01ba0dcc0f50371125e2c68630892b09bc12c41838306003a022c14300890ae600982b8891700140ef448785a6406a23fc0090502034223ec009030d11ce302901a88df0014026446d849e2cda235c42b08b7151c88044578c123ada228c44d20b50b1e16387c4889b1d347ee444b9c06375c6fd8dc5012e37f221bc56101950e4e39287df0fe60e4c1e842dd85c20b7405b42db80220b6a146c43f0bfe0a3429583ca886719d426241458c0220240a2921488630cac3ce4079850201a41238079019910a6012872283bf0fcc0ef441b875627a2073c3ab00da039c00742f5849e05262158a5881ff395c79084cd1e75)) (q (ReplayFast.packedGroup 6 0x17c465c845d003e44a2178c2f106bd08be0788f97045e376c1cd8f8b084a09ec5168cb9003e29d44ae8725105635343f98063082228dc22e824d105223ba1cdcf97045e376c334827b1a9a28b42f884271972117400f8a7081f703ec7c042cd803e174a07dc02101f603c47cb82cd028e05e40c3827b0f72066c03180bd034a197422e861b07c213845338de51f46330c1cd8d52859b0b3407dc0f102f203ec0a38f971f3e37848e88cbe873710944ae40fb874e06d48ad402180423e6a005c67322b6002c50384950abe02dc16e865280433e0407d80f108fa03c42628f970a7e138c33a80210a5a00bc2438045073514b676f8425090e0e7c27386ab194100867c58edb090e009c0108ddb0d5632e2273c02f00563702272c0bd0cb90fbe03188b28703009c2434161833602443dc40fb81f605841f78f8282c303ec7a980f11f2e13947c783811f4210940bc8de302c21fa43e98a6b091e33021c0cf971f1e03c4334827b050e3544516838107d23302143c45d050e072a272c60509733db43dc819b0592085c2d28e6481f703ec7c042cd81e20e9c16640fb81e23d4c7cb80fb1f3e061c0cd80630cce085c3c889091a9d03ee07883a701f60b3224ec2d309710c56210846484c70edc24e841481f703ec13180fb01e23e5c03a83151f063e847c78401884a08bc5df8de2862b03ec18a83ef8c0a3dea18ac0750cee03c47cb822f224e0c5413d8a2d0c0a01246ed8cb9003e121a18ac6051f15098e2738f9c81f703c407d8f9a836b19b45c3827b06de1bfc5fd824504c602da07dc5ab022219dc8938049014e13ec898827b0f7203f407d8bfb05d206d430c86d6859b456c13ec3150f7108ee33985f922b60b3411d40f181e23d92097c24f013503c607884e50c1204bc13e8f8c8733008c365427d8d2607847ba8cbf1dc209f426a412f9e8e3d2c3498ed3005a0b3c0978e5c86fb2c2420082f6813b151c04e40c3880a030a078c0f11f0104de5e183ef06f503c61cc80f109ca3e9c29a8f970a8e14b41be867f032a11741f281371f3d14b67cb85470a5a3e5c7ba8ee1005a1c7413b87ed062213244048d4e8a5b11a433f819508ba0f941c08293089e353a254c26508c903c627280f11efe3d247b584a90a5d13de15a82a8895319d40e984fd1db20dec1678cb7043a169473141dd83921312078cf9b09ee0e64272852d03ba3e5c07884250cea0eac2fb80490952121a0eec67503a613f41bd81dd1ee63b7c65e82cf043a1694735452d9ea214b40eec67509fa07240ee44f789ca14f427b853f87561dea29ec5f9033a19d47cd41dd83ba244a1cccf810a6a13941cc83a722c2087c1becf971f3e0df477043998ce617e40ce8534867b09cc162c2070412169a139d0ef040a29ca11dc00b140e19cc2fc819d0df619b416286f3050209fc1398399067a08ec8d1405584720152254c4a9005a00c476d421f8a0a087c0ca45358c123e32297c6091ef514b63048f4a8a57000c0ef4527856a1b2a291c4eb241904be0978a728a3717c457986f28a27120414085f08a1b1f6c10b824d03830aec0e084648a1710940b0450986220934122450780a23dc227bc6091f11139e3028f88878b13fc1e244e593f23e921b7c66d0bf21b2436187510de50c5613d82a38de60dbc2f841bf8b7e12120a8c2bb0a5e037a061c01500b6054418a4085802608dc5e18085235206fc06182a288a7165c22944e38cea0eac04f85f689bf19d454744d98036077a26ac21d059e169a262c675071912762638537087b13fc07a84be85a30b441678f36886f0ad421144339c0a0e546b541b98372404a0e5cde308be3e6209cc1cb027106c633a84c3036210ca1b7c5bf06dd100621084c70826451c8d543f195ae2cec1f7c4e108ba299a181c4ff01ea00fa0a9c15902a60c0c1f743c3863a0aaa09fc3c3027d0fbe07a912c81c3116407180e08787134c1f8843d0c6e0f0a09fc40109aa0fbc23884c4807f00fc09f43bb81ee135c24e83bb07e210dc25f41439a1e050c76144d78b16164425f4467802a46b220ccebb1cca0c7474a43db8ba212fa1ecc52307b10e261c4826886cf106427d84f30792119c1ed83f507de0d9a20ccb4309f613cc1e4841889ab100420cc3ef08310e7600b839c899f012450144cb9e6a34340a18ec0887b0014024918688071d0487343c9887a100a035c06b0791131606380ca83032cec2348180896f097c42244a98e561404263918b086511e63f98478854b2fc415283e086df1a5c1b744a78c0e389a231c6071c7d110e2fe81188873181c83643ef8aba129a1ebc4430872032a1e8c60721210c3616a8960847708ec01a86ad0472037a11dc6f30e021c0c5c9823b016e0c3415d436b86d60d8c12543af87e6277a146c06b087e0a345ff83cb120613621a2c61507bd0c568c38621078d0c2e14d8314838f15244ff84a881a301ac106808b08f6162c39a80d1038e15ca0ebcfbf1e9a3f8c04b8eec837340742a39014826f109487c8462825b04b4304830a825b35bc3028d64814f0124053411b805200c469540bd8b762bcc1f1406f809201ba058c071030d01be27e80a6808b01242fa80ad09a2018c02288b309a901163a480b10a7a0114451802b00de1ae439287dd0fe61f7c22f804907d20f041c9883a812b0e4c1d783d0808b02b426880b10a7a) (q (ReplayFast.packedGroup 6 0x74c1bd84e109fa3c3c186906483b74584118416b99c605ac6b941b3806a248405b414185ee0504584419f8df619cc3ce86d10b1a1bb20b5c063025904be303908880e7182403940dd8c0a419203bc549129901ce03b80731c7901de039807700c642a409683a700521c8c3cb8d13043a026c303824d048e0924135831104160b2406e8277096a41b422e86fb0ce60d4c2fb40dd9e7618d4868407380e601dc0dd8e351c5e0e9c06e82411c49037606e9161083d02966078c7e80e701dc03981bb014a080c01487230376018c831872f1d8104b61d388b2814b00a405283a5003217ec29c81038da6131c1e5842106e5029601487250fe6428c8578093210101ce03b81bb00e617e41d391610406029207dc36f1011029601487230f6a418c4048311220a431a039c0290e3e1dcc39187b500e6428c2a48809062220bc0b4816b0366416c8d982ab220a1b4c28782b30b0213c440a8783056a067a03bc10301f6029403b8e2b1c7604b40f08c84825b04bc6974077814a03ec08181bb21520e942fd81e1025a366c12781db085601dc68941db81363422096d1610d11029607d8103037604b40ed81bb03c20fcc0528023143a320a052c71f223609bc0528d2c84df1c7c88d87230f2209ba0edce291a5638b421585210fd21cf48748db2825b03ec08181bb025a00a438f911b0e461e441d285fb04de02948b081da84df07842fd83a5014a4584686846d081504b607d8103037600a41d282010bf6428c1379161025909be14190ae84830fcc50e4141898e12c207dc10301f60502052c0a5103d03ee2ff83a522c203ea0a0c5ff074a046e8b08240820706ec08d81030282360c8428e21211a00a4000873d21d23a9a0a0c1411b0235fc69482038052268a0a0c1411c3e388c21585210fd21cf48748db0828300a484382832129040e08d908f0236361408d81031c3a0e9c2fc9161094d040e08d81bb005242044d1843b0f6a00a48248ea500021d540c882b502060f4c53991cd02823c741648a7b211107b615d830b1025076e3038d968383181c71b411b823600a471e80290376076c6938d2d1a420ad42a489450ffe201c3c687b70381076e01481db0a92109c4608dba83b700a47088db5056a133488687570eb21e3c3da81c183da080c154411b823606ec39180010e4a1e443e9826f03b634f46bc8d93056a1db48758217049a0bbc0e08d9883b706ec85e87250fe613240dd90bd084e442c5d980010e7a150c29d8ec9032201fc0ed84910a2e312c179881b0fc60d62137c1bb0e3e446c137836d045a25146a0436d8e3e446c34284ac845b1c94116426f83761c7c88d80010eaa1c8c3da854906da34ec6bb84cd056a09ba1b6c54900021d54342836b9d8209c488643598d960faa08dc1bb06b200a408d8e291c5636cc21384ae86b306ec000875506b20dac8548549099a362488682b520a90dae75885491d650d661ac8eb706c70ad4139435986b200a408d8e291c5636cc21388c086b341546ba90571d2a109c35a4331859e258212cc6091fb103b612c80ec80ef093c03b846c863f182482b425980920dfa0ddc25903760d64222856d12d60c7c199832b2416196457d40e38032038c1f341bb83761824198435f810624f212cc60903760964198434781e6448a198c3711f190a7e6d984cd056a442212cc359241604ac23a829e80f311ec03c820c82bb281c05b815d04b10c8e1c381ce85e30ad41b442e18cee08fc1b642a1898e2c220ddc609037508ae011802918fd06ee1b881ba80d711040358396837708ac15083a920b609043399161151e42042498097037613e479642c78032110491d883f0bf6038c1e342a1875208ac1208673151e456c0b18d8d1c5e42bc84086a909650a660148e2e850f00b451d42418c0e42d2115c22b06e242a2118c607215508ae1bf804906d906be12680cf80d21a9a04ec331058d00860d7802101e23e5c11580cf02e605e47c684e71f36027422f83f91f4d02762738de5013a3702117c27d151d033e01084df019d08ae07884ef019d06d613d822b0f722fec174838506c6092c4f38244835f033c24d8020819f06bc0678fa4835f03c4010817383be04ce0018186822713a48d940fb8cda0d5a067c6051f1900867c080fb004203c47cb8113026605cc0bc827b019e139c38f872522360f3c7d185231dbd05ce010811301f603c47cb827b019e05cc3dc41a580560fe20b9c5f90de619b42f88a2d0d22187c22e83e5036a0e4c0178ca08267044c1e680fb01e219cc0b986fb04f606941508299093212142dc85b3035e1b3c3ce834705b9044e0108f970266044c1178f8b05e23e42117cf97026603c401080fb094a0894454822e822703c401080fb0266044c7c684a51f2e0894117cee10482378401385d2845b1fcc26441339ea603c425c80f101f619cc01084a5033a1bec13d87b902660a845fd82e1064602da0e5c673074e456a07dc02101f6072c3028f8283973e5c11680f10c0a3ea42a381791f2e378c0e5870c822709e403487c9148e0dac089422d81e23e5c116860508023e82116c6051f2e0a1c0da8cc104620c6415d8de307ca00ac1c941b5804a0fa41c941058bf20b940da822c81f700840788f971ea603ec7bd822f0b1e0d7c7c5842504f605e46ed84130fda1c74516810486bf09ec0bc8ddb145a) (ReplayFast.packedGroup 6 0x91c12684a50146026c09d8d050a26345209dc189064e01a41408a47048e27dc79690af047617c40f6815d090608e40a78b9d02a204ea051c093084a1fa41b9820724090046304805f037600840398011014641f41d3848100d20a0428985c90397091c52381c78ed60332051c04f10b6277c27083e50d0a2e12027ccff00d20a04027809a802327dc83e80970022028c6ca40558d0a172c3ad836a8023004416d80551e4d028e7588069056a1334425872e80bf18240dd802100e6017c1d285fb01464584120894681470ebc82a405f838e413c2a4886306ba247c303842700be10b46728ceb039633ba02fc54901460b6c74a84cd123e108402f40a39a6e35d426680a2838f3a5c40e90488143008c05040a387fe0dec27081c6814300b4655405f80be004407589110ece028c0508595110902b62a48219074a17ec8b080ad1e1a0a1c82e4219a08e02b6120904e80ab0ccc03480eb0d1e095c056814f00a902b619982ff093d01ce10d81bb0082008403980f301ee02b47098db712c6373a08ec049023902b603980ad0431086e10d80ad8c1202b2137c609128d086e0dd8041004201cc10c821b043200a4024800d0e461e4409591610c0e093415f899e8437008407b906a8433020c024800d22c2181c84c416b80da003a039c60900e602b62fd83a5037601040108607015a07840b591611a3502b62fd83a522c242d204ec209040e1692039c09d015a38940dd8041004201cc0738e3c80e701cc0dd804100421824252821900c2086c4e8812b244209346dc85c30c761094884421b825648841268e2d084a0a7a10cc4a504321dbc690812b084e09342e1863b2211086669584270256093414f409d815a01cc0dd80410042387c35880e71c662c8458e809d1b6904b684f8075214102b60dd8041004204ac12680ad00e600a4875809b00c204b40e0c609089904b609681f4813b0ad426681c10f221ed43b681ef0436086404e42038c12427a0e0c7db100a0ee41db84ab038212b204ec2a905560b2c04e414383520bea056c073015a06ec0208143004107062ce85790a2212242a7414388761e4415a880d03dd02b601480ad03760104010812b049a103c87540ad8376010401080ad043a10ec3c8814282d704ac126809a8287486c09540ad837601040108143193606ec02080210c0e182401487250fe602b47518eb9065612f426440ad8e4a1fcc1d38bc308ba20b430380ad07a9050e195812b0c0e3b0c062c23b032501ce0dd8041004201cc0b586090189047e1d28346818b04ac19580c50326050a062c0c502560cac08f819308710316195806d0cee15ac36b80c50315047e095824d0656047c0c9860720ba070482881e1013633ba0e0c02915123a7a08fc12b0656047c0c9c6730df626dc0cf416b8c1206ec11d81bb0082008433685f900da0cac905812b062e09fc0f6894709ea0fdc1fd80cb0ab61b9c0c581930c9102961d2912280e706ec8314041808201cc024912680e7182402081bb00e607040b580a500461c94101848b0a3e3882101c049000a38ac0818e1c814b05ac101848b014a3882101ce2b1902050470e41db87da2f0a0e0c041037601cc0b58049001a0704245904f0c0e076c1f1845d040645848484203805244aa0e0c02902d601240029081020607020edc02909c20cc421a8f1f0a0a0f420e0c049001a076a0b5c083009242a4028811d91ba10e2039c07300920034002811d03be14e208ec049001a458409740738106427c02890608083182403981bb023a0104717821d004619dc059807503a605ac39187910382080c3b68e0c84071c8c3c884870eda38520e0cdb1090e36e20b5cdb51b9a384415a84d48083047403981bb008232041008c830cee02cc03a81d318fe321c0bb8486808301cc059811d00e619dc0dd80411c3a36c470682b507a6074c6e441438c0e3862020c143023a01cc33b83ab03760804717804100ea074c1f782eb0586170c22a8e41090e10940168a0b065e371a0a1c11d00e619dc0dd8e290082070208fc60720e50476304816b005201cc33b81bb023e04740a180b30405050e01486770756456c547844d073233cc2438d02823b00a438f875f0cee428c0e980b301820bc40d582cf0996047208fc16b00e606ec08f8143016600a403986770407181c89380c1008a121c84c40c18cee13f41a080c10981050e03980b3037601cc0b582b3023f415433b80290c0e080c0d5871f0ebe0e2c27084fd0286047a101c67703a63cd20b5c26f02d601cc0dd8609005219dc1d5820305e601048b08a8f2102121c02242f3805219dc30382f3066213841bd90b485e70eac8ad8a8f1e7e121c79142038cee0eac0ad81d307de0bcc280872b151e080a179c0290e3a1cfc3038eb91b1e01d487490b080830784020426f82d601cc0dd8609005219dc13782f31e4e0bc4185c06f03390bce19884e106f6428a178ce5105e23cda137c0290e3e1d5c1d5810903a63ac41f782b51b12443426384c106d20d92101c5ad0ba214a409c416b8c1205aa020c6f109fa0ff402084c082d701cc0598033005201cc33b81bb040609bc392871d0e7e0acc0e9807506f6138427e82f308f243a40b542f39e260c3483942b3805219dc03a9047090e4162137c1bb00e6080c01486771d2a01d40ce8e9309463a6a101d0550cee))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec0e680030cae291c357410d86ae057c56b866f021902a60548356828b181c01f4061a3de0184263812509a101868f780610b4504a633a830a821701bc2fb40e78a9a1d3c18e87ef0f661e6419d408f89fe0f848d783e508ba098a01fc03f13e6023a060c7f30fba10441ee83b4811f00fc2fe9127007e030404784d920010306047803f010a03042128dfb239e3352060c0c1007e023c0428dfb19aa403c77c801f235e039c392845d1eb203c63f9874e818300fc04281670c4e023c804808f007e17f433680c104ce3582060c03f010a059c43b408f807e27cc01f85fd224e00fc060808f010a13645538dfc811f00fc04780c10e4a1fcc08580f10bfa19548d783f308ba20b408c8d62821703c432a91af01ce0fcc22e8f5b0e9e4072078c4d91df5030601f8085018205dc32a91af07ca1174546803f010a03040bb91af08ba19541f2846901ea13fc07380f1003e38147058dd7028a1d3c69287e9084e2f7a078c08519b6097c07840e7a35e117423480f509fe021441082930aaa135c21e830309da06a42198cda8183189c38f87b30e4a1fcc047803f01ce042c39287dd0fe6051412f80c102523c246b88655084e27aa094c31511e9042e781903f1ec646bc22e874e81cf03dc0738e051b8a097c27f91af08d203c623284d70525039e03680e704be0c5c1248311064a0aac157823303f1039e0428f0319b646bc234882108ba0c0c6b581a90729023e047803f09b24062047c08f084a00fc042816721e502160948084811f042401f903b011e097c08581770a7e1c7c3d987250fe61c6c01f81450182039c7058d25084e23d2073c0e702a24112073c2d322260ecc18882d6818321dc6a5408f807e03dc04281c9011d02161d38013010a003a047c10902ee1c7c3d9825f00da09241889113208100fe01f808f00ea0444893806f0369023e01f80b3022201d40608677224e01240479001090e4022060c409007e02cc08880e701e2449c0248f05018200fc893804900ea02cc33b81cb203640f41c08e08839700fc1698e0712c213840e3d127009219dc1c541b78106141a070c0e1078d02662f98098834f0d7c49b41558bfe0a32086c4d307e903be1d584ce800f001c14b401183ca004206bc2d90f72008416480cb863a209c3a7403f834e00fc0f083f30caa05dc03d80cb15ae1384054900f1e123384822918f1d21032e03d835681530fcc32a85fb09161024336866f15ae13cc27d83d9021a032c0db82fd1692166400181d11676008422e854d225100fe0d38e07038e13fc1f1845d06f6069c204803f0042410c2a69129003e337201fc4ff01ea11a41f1829309ae0f1433a837b17e20eac2aa843d007e131c2ca84ed02aa01b4007818b003a0a2c07780a9049a08f432e8663203240ec21280d6838f071c0d38e06838f069c82181a70812071c27e837b02ee0724010854d09fa287c89441c98cea03dc1c641c7834e071c7da8f05004e410474682d30d29071e80581a7817a13fc1f08225030309ec0cd87b90c3613920aec1c9090d02f623e827b0f72131405e86f30369054618e831a829f0eac07b800f029e13ec2b083da829f032c030801c8263264c3a740c789fe00e41a883bb06061704063412d856a3b4206cc0cb01ee155425f859503a1033627f837b0b5603d44e382df0272073c0a940c781b21554063408f9bf6009c77c406180c203dc2ea81a10aaa0742025c3a70b9212044ef80690502197c06682470942012c0478c0281cf03dc073411d898e1b8a08dc32b004102b6039848b1d650046304801080e73acc0288ea6802302b40088073009200348b08131224e08c2056c609015a0044096807303760474245814f02a20ad42a481890622046c88a8023054234120a7c11d0022122c024800d22c2249208ec011010601cc0989080815b02b40088049224e0472056c609029e00440968073037602b40a8c90f004102b608480830159053e008812d0c12020c0a782910916250a0a7c049001a45840a7848b128d053e041821882774584828412d8022012400681bb025a181c8939161217d04b60088049001a06ec0418607025a4584844412d89161824024800d06690046008890f00e503f674e84cd20d502d60ea80b50b2a069a051c94107e60e9403381c30302156c0c680b50b2a0bf202fc02310ed013e04e83628023013c059860900e6013c00885fb074a45841d78230809f1824039804f074e01a4051404f809e01cc0348281048e093404d8d04809f01cc4fb908100e627dc0398069009e0044854867700ea0a041238451049a07bc31e90ae809f017c0dd807300d2013c1d380a3801e01a414084810a26072a02fc07300be00440dd802113ee427c1d589111b123ac415a80a3213e19dc10482b513ba0aa412687b505621d643ba8311221a478c88e40a3a1d6093c096405f837641240dd801100be41540518023005a34240888caa814701cc0dd801120aa44c44ef83e50e4a1f741db84c701fa418202fc1bb00e627dc82a401180be06ec01080110146182408d802300e601a405281f50276201c3db83828277207c2708ad71a09046e2fd83a5086a138456b811a81470044304807303760ebc2fd83a50a710046304801100be06ec010807300d20a041238a47014642041d384810a26071c2e440a383120c4413b80690502) (ReplayFast.packedGroup 6 0x2ee05d8041028e303c06080c70a9a0c7406c867f032a141422e83e5127e105401f87e90fde1f4c3b987b30f320edc0b483c304461aea06cc31d0072036470182771b9d03662a6803906363c04066c02903b5031e01c90d2818300e406080c708c6380a063c31d0a9a00e45e1845d082a44a43f780290f661e6426d9036818300e481c860721a902ee01c80410c16051c05d40bd8d16204a05dcc0f0072424c710904b202a00a4303909101763c7c1f6867e81770b3c030408780c6061a020cc0f017a19cc01c83a706f62f0c8ad84e10a0a11740a3808700823f046f88fed1dde3ec421281ab004e0b3c05d8410808300e4043815b008240cc78089d9089502f66078039017a051c0de40bd80720104053c1472069023610b80a8810f40540088fcc8073012c01c407b9d1a0ad47da403f884e43e4264403986e200fc0948039218d01be336825f165244c4229864a8073181c01f89fb06e202341b8808700de00fc03d80a720ca01ec01f81e10072343c168821d0b4a3b0a053c607010f01bc0438367027e0f841f184710245021e037803f02e640b2037c06f010e0dc401f90050c0e04a4832408785b200fc1b8806f1c22008406683711e1e02f489380a709c2258402e82c908ba0d14109406f810e01bc0608371007e380407b8607098a38da060c2d900df00fc1b88087004201bc06c8e011c720c7406080f5235e13143038a12818300fc1b882771b9901be1b88021007e021c6f7806f02220302037c03f06e2021c6f7806f018338e418e80e680df0dc401f8dcd224e01bc71b82d30336085c2d28db4810f021c1b8808d807e3f9a043c0c101ee131401f8371218e021c27f89c7018203dc01f811506e20e9c036800f011a0a942aa801d0342062c1888144810f021c08a803f06e23bfc1d38607018e3cda08ac2d90183021c1b8803f0042030418e8115027203d426290c7028b40b40149165220904e677f80290e461ed415582b51ca104561b8802101820c7435880e788fa1ee413d819b098a0b241808217055a1eb43c681eb049a091430c82e909fe06041f040c1810e00fc08a80e706e204440604115807e1ee40cd82c9042e0dc42d280e702223942073c371219102a63c887b503d61424156408786e200fc04380e7072204547f482d90151045601f82d907220dc408a902f12c63b0a08ac3710c5d039e04380f7074e05aa043c371007e008407381151f5e021c2068fea810f00fc1b880e7010e008208ac371004e04547f5831d0e4612ec3da8fe9055a13f433a82c9066d04561b88087a24e029c03784e1010e3fa2073c37100420454206801106e200fc09480e72195045601f83710042009c09c831d0e461ed415682ab0592045415a84fd0cea0cdc743413986e200fc09c8049224e039c20d90ca827300fc262811506e2258427080a7224e432208ac0270e461e441b882c905a640bc10982170eda3b0a086c2b50785042e15a80f1863a108a073c0270e461ed424e9113056a0c7476240d99c0200446f740c19dda004477f40a98c0e3eba047c6071fd1023627f837a80c306ac18e854d0f0900e627f89c7007100fe094803f083e01842038129015200fc030808f01b2023406040d9807e0184054808f007e00a439287f300c2102430380c109fe46bc4e3845d007244a4208909d212e15342158f831042361a060c60701ce3c8a047c08f005219b44638b28811f00a43928607011e109406c80c0811f181c01487251e7e13fc221808f018102a603080a9074e03be33a9140815302a4030803f01de181c073905081df17f41e982af04ee0c44077825f0492000c0ff40ef80520f4c157860704ee1c7439f80ef06220214078800300da04347c1831d213903c65aa82490496093412d8035046a15046c3814919f503be84b80e780360432054c1290151031e33a810a8153031c01f806101ce17f41e982af04ee0c7401487250152181c00181ff05de0452073c03f00c209dc1888b550052181c054806d10ee3542054c0290c0e09dc1888b550492097c8798425011f109c6d04061811e00fc0088061224e181c0378df680c3023c0599127007e00440378211011e01d401f80290222004433b80a9007e023c893811100ea102405980290092004433b81c709c203bc01080e700c103be883833108f23f0a073c02902b902a60ae8ef0811f02a429f808e8153023c054808da35e11a407a84ff0bf20e9c336829309ae11942768649069e023421e40a9815200fc3038f42815302a4063c03f0c0e41da054c03f0c0e3fec01f860707a60ad47674039a35e195407a84ff00720d44063813902a60c8c0ac408f81521024073808f0cea01ec0e98f0b03ba3c4a073c0a9007e0804204808f09fa19d403d837b03a605dc26283e301ee117401080e70e4a3d041778f24811f023c20f803e811f00fc303803f0152023c06cc4ff1e85023e0148ad70e4a3d0c3f987dd011e4262054c129007e02a416782d520ed02a6054803f17860dec22e80ef0c0e0e9c1f7802d20ee29cc392840f0fe620b41288ff6815300fc01680d9059e0b5483d9073015200fc016862720a103660a881450b5644c408484091c8603c4010896109c2036486d40f180da053a06cc5ab2262042401f840907c6271c22e80d900420de407840d980da03620a8c3f306ae2b5c0868b3b0ce2)) (q (ReplayFast.packedGroup 6 0x17a430380230022026c879824d0842109423290d8810310240538c9c80ff01543038011000610240538cfb213a017601185e880ab0204020805500060214048805d009601fa02ed1cf00ba0b32048c00300c602442a382cd009627446d6409180c6039a042c409014e338401f8c6d00c62744648405d884e151c6b8405581020104001808500aa01748e784271ad90156031805513a210948e7804b1b59021620480a719b90206020901880ff382c01f8d2480bb012c7034055874e018c4e88e8b01f6456a020c00308120b6413d819b0f72008410b82c9143a02a455687f10dc900562a382cc800700e47f78039009638f40208003007200a400a821d14ea1c943c887b50fe6181c02a86931e760b3c02140558082000c0088409007243540988ecb00420ad4155806d12be07a2020c003009600e471e802908761e4400a821d008207ac126803921e6108421284652199010e3cb820b04d602a2020c039211d005620480a70121000e01c801502e6012c70189930082007c00a848b07e6102401c8725000244a43f987550a6e1044210911105fa000c00c8e89098e35a415a8395020e44340d4818f030a008200ac0410072012c00a90151c06007c8798421084e10946b484a92065010620480a7007233640b98040802b102400a4041807210240538cd9002b0b6400a403b8f6a241201bc01f072a050c89440158072003c00a802100aa00dc66c8d690082021201bc039001e00dc6668d5b007605e46f8403b884e00e453e87f305de23d47f681051fe500de1d3803b008600dc05e805c806f00e449f82ef084a43cc3a1879300fe093c4848037010101fe697831904f21f2403481350389017601c81791c75010e01c8179190900ee0488a75003e29f43c887b50e3600043ee85190e721cf4063842701aa2b1452c910b00fe0f940f3819707c20f7c021803b09c2117402e40c78072366a05ed15b020a09f2048c0391a25015601c800f00c6021c7d88cd91d120ad402a80858096380a02aca75003e219a020c427239d005601c90151f9a00e40078cf71d4e0ad40d680911c41003e01c80c700ae41840078049010605c4824400f818e015c1d380411f2e00e4830806d001e3a5c00a9049099a0214802837b09c212ac88d805500521c7a042c05700820b647cb405783c2021405780c70082015c05e80831f76250c008802d20a6151c4b7837a817b031c02b8049015e00e482585db06f60ffc303906d017a067202bc0c7015e010401080cd00ae0dec5e184e108ba036c08892131ce90446008921314ce3a8206dcfbb0022299c8294057874e015c6bd40cd8072412c01c83a700ae35e42138bc308ba10443f487d301fa0ee2057c1e1010a033406380af0106051c80040bb8a8e02ea057c0c7074e01040108057019a0b648008d61015e3a02066c0c70072051c80340c7810a03160f080a71fce029c06280c7019a03663b78ec0819b029c84340c780723f8c75e8607217e0dec28289631e6103160628041014e3e5c03682d920263ebc4e88e86818b029c01c81472051029e0f080a6815f133437c40a7810a033405780db018a029c1d3803900a2015c08880c71abe03641ff854713fd04460278111084e43cc014803f009636fa088c1371a850366699834d1abd033604283a7007202bc02880db00ae029c066803901b2012c6f840d9809600e46978db7084e0ad416290f2819b00a401c90f3084e356c1b18d3c818b021405380af0082036401c8051019a0044095832b0c0e012c0628df6819b00a4066803900221c9414785ca819b021401c80111fdd02be04280af014e0334088811506f62f0c270850508ba299c75789631e49044601c8fcd1d4e0dec15a850507a63c7a066c0af014e03340888115826e3f52088c0cd0c0e42747568bc30a8e02741f640cd80720f42057c0a7002202147e840a7807203340288147014e0e9c08a812300ae04440369161001e004c0578427007e19ec74841238072014402083a71ec245841f78f69007e352a08ac039019a01440a380a7074e036c02b811100da003c009811506f62f0c270845d015e109c53389911d210456905837b07fe2f0c32b861f0c4608e45604111874e00e402880571ad201b421380851f623a2415a90fd101d039e74889d11f7102be0578d5481b7010406cc085004103360a39018818f109c01f8bd1099a39fa01fc547084e00fc8d08bca81230c6404887c8814f012c05340af93a234d2053c0a70082051c7b280c7009202bc1d38057236a0332057c3a7015e3eac009816a819b00e42818bd0815f0e9c02b91b51ac637f4127806d1d060ad439790eb0e821fc404080af1059031e1d3804900ae1344063842712aa2f42063c5f9202d029e01c80a680830784020405580963842020c04120c601040638055019a0dec28280971e69033602080c7019a03640428fe681b300441bd84e10c0e432c2a580db041246ca02ac0cd00aa031c02080e7074e458484580d9059e18ac06d40e7808204bc066405580aa010446840558082145402483a707de031c02080551b2903661218f1c819b01040a3902c818f00e40209061028e40a406380851fc5031e01c80112182181c85f840d04863cc2020c1e1008102ee09d9052808327dc0428039008202ec1828147181e00e480380cd1c25030683486691af1) (q (ReplayFast.packedGroup 6 0x1c743f6840907f202f209ac019020e117c20483a5005601841e6871d0fda04d46668d5b01b604141358fed0f5617c43798449037d04d60838019081204c651180770041041e00c8061020e02c47f58ccb0852047e3da80c585b20312083c01900c202c4302849b1fd1025622f802b0e4a02545df410588be20b2030c48f00c10406036811e81cb0ad443840dd88be069206ac2dd0aa602da060c5cf0b261aca030c2d900c102a63028e42814f117c1f48a8c80c302a4053801900c231f40588e110182470c7068025176610942138e150cd2349a060c061003231f401280b11c220304709860509be3862060c5490bb2044c6e384ef1c31029e058801900c2030406a87090fe61f7406e845f004e0394080905308fa029a080c45f0e121f743f987df08fa0f0403a904d020e021c6b940e599c633c433b847d23ca2efc67584270cd231ba06ec02b0e121f74673904908fa123426380dd09c619d478784c1035613843e1835481ab030403080190e121fcc06a802709be2a3c33b87a881ab137c06e40c180c2006407287090fba33b406a904b20c20fa452d8ac5018103961d2806100321c243f980e520c2009c83785fb22c20402072c01900c2035638487f320c6117c23040cb849a0c4433e40a981620082030c0610032322401280d480c300643998060804f117c3a7401985b2021c00c80a91f7a04147f08f4b063a1ee401382c91fae0ab4065854d0f62117442880e482470a8c10a40e582ea1af2054c019020a00e40548fc71bd23f041b8800f1f7e005466240a9810e045400c80e506e21ee416c80a9059200846f78ccb063a007c8b340e5807200640828df91fe6357c66983711fd60dc400f819b05b2085c0108047234210d2054c00308121ee416c82c901ca008200cc01920b6006405481311b6502a624780a8820f20b48f482f48153006405440c580420c7443d40a9815229d43da8791089a1462054c13119290236856808321050196013806504f628dc3dc819b02ae48f203fc135215100fe39190eb0f6a2312013c071146e167c17282690536066a00cc019004e023400c8027020a386c1b88e11007201fc706803f1c2502360438d2680ff0064013810506e2384401c8e1307e2386a013c371004e021c0078039003233a400f90611af205cc43b8110804f0dc4013807f010e0064082808d003e00e4392880705b2008418289451d3901fe0138371001e00640b9807e811b003c673803f18dd01fe824801519c5009e00c810506e2003c678801f00fe414c013800f19e2007c43b906680ff419c01c808120dd010656b8b3b09c2117403f4027810e35f200cc02706e2031400c808d0081006610081070032089413d81730f72066c63f8dc90592085c4f680a8820f05cc70f408d938636ea020c039000638ca013c10506e20104091802680c309ec3dc819b05920232013c0c50402018468680030032151c112803f0ba6009c0438c6880c300e406281071386327a020c371018a05cc0828061003e010416c87b900420b241a44061840233d467e801905b21ee41128021059201846534047803e011a091c01f01ab09ec3dc819b0592085c091404781aa011a09bce1301063832094cce90106338a082c12920b604a40b98e1706e2003c01c81372096039c674818703360414031821720d210bc6bc413786e2003c16c8021026e007c67641378e4a201c3f9813709c20f8c22e846120c504de40f906281c70124004923b0882038c20e413581064202097ce2b01063872094c1291fba04bc6d5817300720dc407380c5007239e464782d9003e008414786d2825f37d40b9803906e2039c06282d9030e0084031812f0a920a3c36984ad003e1ffc63581f510bd04be7e58707199504a60978371025e05cc09781291b7638d400189c31c4904a609780c5074e08040b082b504e2078c755801902524582098c2b502c104be22881608253473c212804482471c8c054411586e2003a088d0850006412a072c0e50a3d0106845804120a500ee0248005055644543da84c70fe200ea083d0c1000641ba073c0e71f810406302906c814703d405140fb89922a1c88e40e780063f8a06dc01f062503360808168818f01b407b8569036102f67f58ff9105a357a05ac459110615941e440a78fbe1fcc3ee83c0814719d4171850107450246015802518f1013e18e804e810b001400481550579015640491ff088e48543168265092e14ca027c54b0c7100de01b8019009e000c02a802301031c9404040558022102405383f11a3d00ee8ca8412806f181c00cc0850812029c02a8cdf009e14ac24580031676077c1208e8f08ba006401082b51ade00dc1d78e08806f29d401d8036810b0244027800301462b5c59d84e108ba0214533800315ae138459d845d03be006406691bb1e1214ac24583f308120e9c12080bd144e00847058537038602d406340cd94ce3a42063c18d05f9028e048804f00061024063808515ae2cec12084e108ba028c0104085818e0ad402780850005031e048804f000601541f98ad71676138422e84811b5a02f600f807e8147122c1f991bb00fe007c78280a31c0d01fe3928b690fe601fa048c409014e015466e40858aee020640387f307e62b5c59d84e108ba12ac03fc411098e108417e405582e6013e02a80030c0e01fc02780810046) (ReplayFast.packedGroup 6 0x34c0644125a046093c6b24123a076093c6b64117a00e40847018e8900561d8a074c0350375039e03d867c81bf10fc17b403d807a1eec232406d806a0dc4011806d001e334a036c0df06e2003c03640df80460dc40078d11022e33c443c80368083037c011837121920fcc01c804121a5037e0f08d1c81af277c02c40d180960162065c1890196033a045c2810312058c23d808b01a205fa061c6052049026612791de810f05dc2f4407980b200e41d78fcc80df029c672403580f20dc42218079006a021c04c80c31d7e0e3c03740c3818617f403780391a7e094c37c8ea8818700e40a48ec6810f01e401a800f010e026406b8d3b1d4a1a1425980c281af181c314803500f2037c06b80e70046326a06fc629006a01e401c813a81af01e41d380351926035c011846b1d5d030e0258db48133136403c408780f200e401a800f1a7a3af464c842b004613648798ea680f300d422b405f846e07f420280c30612183a01ac03500be0464024839c806b017c1b88034809f00a4074403580be021c30486070132017c1d48d8d215e42d458c90b7009e00d40ec9081024638ba027d05b094a017c7c680790532013a03cc3a902c6083403c808b08f6162c3cf85730b6e11fa066c31d0a960bb438f84230ee6033204cc609028e42a2043c5fd075217dc3368098806b04f412d8127006a021c11a86ad04420f2202fc14700be182430390bd2146136400780a10fae421a02fc44301be181c02f84cd024a0e9c37c8da3163209d46d2412581be017c2668147075a0dd43048d8d084e049409f89bb095e00a41038013046e21f40a641498c0201ba02fc0df0c12051c6cd90a900be052206fc4430c12181c0a3815301be0544840909900460e9c2fe91610bd2426a06fc6090c0e0e9430180df22c2136485a40df81be13643048d8d215e42dc23580a7004634120a9d0a909b2423a06fc25f0c02037c25b4151a102015c67c414fa08e015c671414d9c5e07cc3414149a152015c689414783ca181c3048039075642d40a2c86513d1050e011842281af2c6475640a18046028406b88791a1d04fe8548d0500461ad209dcd3d18ce34e469f80231046471a09cc029004631d209ac03100463252098c03123d9048e26684b2823f00c4680411b90021fbc06a4117804600b4659411381060ec2077c43f022d03061d580ee80db00a40118c8a806b01b401a824b0182091a088c031004633fa003c25f02fa001c0c1410786e24122082c3712109039e87984250a490356290884f2489030e06180d481c723d441283c281bf19b41a540db80d2455206bc0290046320a06ac237080a0b9a062c6092159030e30182370185009e1008607004e3f7a060c255064a02da05fc603023102f63038609217102e601c8110816b00e40db406b80d6038a01bc1e5006d02be20480ae816700e42ed40b180c23ec2047c0ab011d015e204805680a300e4028406182f2002a02ccdf500c201640478fd906e2039a047c00b011e3ed204bc333065648840cf408f80b23f7404b81bb1fce023c04b81bb00520184005828f0da61c940108807095a12ac29b84e101620e9c8b0821f02c902c63038ffa811f025c05883a7037617ec8b0808e816300a4040409780b2025c7ee40a78a8e0df204bc097005217a47fe40979fce0dc402c8fdc812b0c8413040918a6e152408d879c810f175c23b80b480eb11dc33685f901be0aec29882b707ae21fc1d040618072002c02c80611fbe00e433a83ab10ca17da030c0390c0e3eb202cc00b0c123ed2013c60903e1006677780391dd5002e030800b01623efc02c80271bd2006413d8a2d198a029c3028fc30a7e3f1202cc06100163eec01380190c0a137c7e2402780c2002c7e0801900c2002c6f480b105b23efc01086051f8a13bc0a68ee680170184005827b010e348c516802700c2002c0588def084e00641cf8c78804f002c0308deb00b201840058deb004e37c4005806118f2006405880b30852047c6fc402780b2018400c809100c2002c0588def00320b6401085d90a92370c08984ef1bed002e01383ab00ea19d42fb80b104f6002c29f80c50516018c2cf824b01aa0b741074075816209ec00587b9010e146c062402780320184058800b004e3fcc7f1845f01ad009e01384ef05b202c403a800b00c2006401081d7012e037477b402785b202c400580190056018401085590e4a044c3f98fe9004e3ffa03ac061017a3f3400c8061017a002c7ea80dd01623f2a005c01900c2002c04a80bf00ea449c33b823f01b600842b580c10171036e03a91270cee08fc01587250fe602e404f80c10a6e24ac776882f0622064c13d8244817300ac05c84870c0a3fda05fc095003201840058075224e19dc11f80bd00563f2c22f86051fa6027c77480c10a6e15ac20a80210fd606ac3a28721017e0c4413581930489030637d86770182130a04ac01905c2002e04a801900c202f40588fe31f9a00ac39287f30a163fb4302800b1fe1025606d801900c202c404a8fe681b7006403080bd016204c47e540bd80b2021c05e822f016202f4062c01900c21ccc38487b50fe603146af8feb020a3fe205ec0b3010e01840838135017a33346ad801908be00ac030871d01b61fb413581051fda048c16040bd8032117c0158061017a0fe46af8cd301b60b041358122817b)))) (q (q (ReplayFast.packedGroup 6 0x40b48018e85000e408c02a87b5003607fc15789530555006e01a824d04ba359421590e723d2148200cc08100ee006c032804d00323c740288f268033013400d806500f2006478d80b9001e01842a48ca70b5e3c1200cc079009a01dc0418051003221cc15a807b00c23c1203dc0111e5e0c74162842280f3013403b807900a2044a03cc01b034e01340328f1b06ee003c0308ca71e0a008c00885e91e490136030801b0e62020c03080490c12013203bc01b1e16020c03b807900c2024203cc03508fa3be200dc01b0e2201ec024800900fa061c026cf010836089a00dc009030e009403d8079001201340678189050209341a1817b01920a7413480eb1de60f3400481870036024c20b90ea812700240c38092809b00240c3807b00b2024402680938c123922048c6091df10136004804d0e5d020601a85bc80fb182403d4079800a0024003807900f700140ef8f2c80f30184304801280cb01e4032807b08de3c1203dc0611dc9019603c81e500ca3c1203cc60906e23cb203bcf1100723c3203ac08b00b101c675d90b301323642034c049001a17da033c48b2029018e1b8902c80bb00dc20481e500720f340a382cd012206e202ac7f1100a024c06a9010808b109422d403fa00e020c800402f80f23f62015c0610025009601a8012803704c40178ae6802f3a1415a9002802b017c66c860300360e9405f8d690e461ed400a81ff055e0f0c81c8b19206e136462c4015849a00548168127084200fa00ac25f2066093421591df1d11004e00a90350072409402e85f3002a40d40158013205a011454784a3203100560158013205a009400080170e4a0154812805719ba019c7b28063002a410a033c0130a3e40b2031c0250002004c816832b02562d54126825f1ada263c215903a80ab00ac009902d004a000422f80dd0c0a01dc894904320823d9429b8430805700940008013205a00ac00f902500ae337200bd00b002640b47da806700d201c46b6806300aa410c00b8387004a0004009902d012e05bc7b284e11432117c812805714fa3372034c0711ada018c02a9043002e0e1c7da8013205a201c0348091245605ba038c05520863ed4009902d004a00040388cdd015e4094015845f2252024403440719f6a01548218013205a0094000801f0e3a1cfc17a903b00d219cc04882c1045a4062034d00b002640b4033d041006e030a02ac013205a0094000854700ce409402b805480cf004c816802501ba0002012c0252032012c812806710923a32033d03500e2027a012c0671eca02046b680a31e0a01a47468191002640b402590252016062406782810622093403e802519ba029407a90350a9201d403d803a81470624025902500ce3d94009902d00d2028c66e80a5009201740a0903480bb106c02e40a3819e0d0c18880671eca004c81680810096409480584290bb21ed481a9113208219d424d841b05820cb4301838880cf004c81680811ada012c8128067206a028c78284eb03120a0419590431796299c215845d0be240ea051d00b074a012c81283390202006c66e8e8d1f6a00942bf843680cf02042338cdd0096409480584290f6a062406782810622019c782911309be4102040c081013f3ed48058189019e0c4412680e68103097406740758a92447407d87710ee6046c80c4055859a3372009c0a3013e40d4009862900aa3ed403a80a919ba030480c8127088202042108d6d007f263c01f40c199ba027c81a801307d2034c41c8d6c813f01547da807180e2030482040718072030a009c013207501568058e8d03ca0dc48128055206a037c6b6805d06e2409403880c70cea3d9411f82e10362410c29b809e81bf07947468371204a015481a82b501da410c06586050002410401580c701e23d92069c371204a40d4221805580ea004c81d900b094a01c47da808b00aa034c1638d6c81a7039474640a980ea402c0548fb51d1a01ec069405580aa4062054c4a500be406404182b880eb12940234013894a0dc48128013008f00ac01fc08b0001004e01f901920160dc48128071008e33740098fb500ab1f34746404780aa35b401f901900e20dc481284a507d2022c00080471766085c210807508b100fe8058371204a01c407780df1f6a01ec66e8025007d028e1b89024813f027c01c9025223a18e43b88025005e1ec466e8f05021a03d415c8fb4813f0c748054081849a048c09e8fb480bb1814820404d8e66000200bc333051606ca005c1770101000600080170016381c1b0804d00b200040058e070022391401c81e11c7a0174644404d9c6a01340058288809b00d470383bf0001005e00d8035009a381a000c0011c5e0dc471a8e25002e381c01c81491c8a38f43038e430332027c698844f1b7628947204017802e027c69840178016005c026409f9c4a000471780391c7a0be437c83711c69000671280011c7a02a43048e070016027c1148dd0813f027c64483bd1b75027e0a5800a8003053404f8dd11c4a00d4703802f075617f40a58c890c0a390c33a83e900021f4c1ad92111c6a296c720409f829a00d470380a9013e0a54051414d80160cfa0a4c035002201620a3d011009637f209fc4cd217900f62fc803c80cf019c09f829d14dd04fe39a8b2d14dd04ee14291968027004c0fd40d3886e15ec875407d800205b439e81a900fa) (ReplayFast.packedGroup 6 0x4fc02989e28013001c0098607006a00940048003005e00341b890bf001e005c3498d0909aa3cc2004c00900160dc4843400b802600d41f980d706e214ac0098607001e0054391800b0e5e325a005c271073100260098057001200dc01383af0015009e0098009004e015c0088cfd1d5e01b4293402780ae002401b8547004e3c841e982b51d55009e33f887908ba08ac894400b8d26002a012c609002500061b8800f00220004014871d0fda31cc6d2809b008a043c12683151b3d007e00480128037022c003c013000e182400d400780261824303803500720eac00381451fbd001e01c8013006a1824003800108a2032a003c0130c12001c00dc03920b5001e0098035000e00a4304803908a209ca009c025003e004c01581f704f61ee400d81ff0346091200dc01304f62fec01581f704b6006a012c1330025007e2fe802a803702dc015813b0025001600280da8033001453d401581420442006c0390209001e0558058800b11f40098005000e00540418eaa800f182401a800d000e0b3c00280190036005427b87b5002212944ee824d003e10ec067812e803f00141b88805002a020c0078cfd19ea483421d84e110b631fa00dc00d056a13540034019802a020c00380591f92045442d8cc709c229e2002c00503be003400382cf005a00d4304845114e5003600a8083094a0124006804d0c12181c00c9047020e012c0a7813701760b3200cc04d0c1200140ef905a802b013400a801b00720064137401b8092005402680350072006c20d802680370134304804d002a03dc01c80490036106c183401b809a004400a80390036006405e401b80360134003802d0215006e0268011000e0b3c016801501ee00e420c91668033005433a8068802b11f400a8019200e00d47e0401988fa006c00c8015a0d6006c00f801500a242a200fc01b0159006600f801900a23f6401a9020803311f400c80672041007e003810901f211f474480351101006e304847d2069006600c801b006a18240174019806a00e40e080188037001c00a801f056a009402682cf0c120aa43da87590c0e13542d28217003600e4024800d13d2341a012c03903ca0124012803100c2106c239403183ca018480840258022001c07b80390c123dec2069082803f00540f2802500c2012400f8609004b00e40f2804900c2106c1379002803f106c2d84015802a412c0f28061200e001430481df20ad005600a81e50055006e00284051612047402d401987a6001a00ac963000f006407a8007002a007c01a803b003e0054003801901ea006c74c860900e5006e00f8035000e006407a801b1f82014412c401b8036001c4a8401b856a014401f801f00220094003801901ea00c400d90ac807f007c00c80f3007d009600f8015000e006407980f5004a3dfc01fc0b50c12044a012c01f006a0054003801901ea009401dc03120fe0dc405c4025803e001c05980250166007c003801901ea0c7c059801f006a0054003801901ea00c47ec8011056a0b14085808c8063182400fc00708fa006407a90348037043418e87b50cfa14341944015803203d400d8007003e02c423e801501e63d84496848b204204f4093806b049a10846b4804723bd007e23e801901ea00540428007003640cc245806b011635a412781168037122c003801f0076006a00fc01901ea0054003848b006a01d400f8031013a21ca01dc01901ea001c2458015006a01d400f80e90c1221cc08590ac803f006407a848b000e0c7a00dc609076100562458007003203d400d8015006a096200ac01b000e11f400c80f301ea401c7b080b1002a11f400c80f5000e122c810805f0ed1006e0268007003203d4245831f000e006407981e50042122c00d801f004b1824439401f8916001c00c80f5003e00442458007003203d4062401f856a0c74071843708420bdc08f401b800e006407a848b0405005e83082b51d79001e00b800503be001a004c03501a1001e003801700320dc407a8083006a034400880f3001e00842c18009209216bc0944009806a034400780110106002428e85d30f6a008c649810d19f900260088ea519ea422c15a831d0285001e23e8083002e006400d8fab01e63d6c0048005000e405c02481191ac6018c1e680af0506335c00f8146803711f400c80f5007e005c0418371022a40b402e8cd6802f005c304804c802f07cc00c80f500fe11f4012801901ea005c042847d0092001400480750036400c742808b00d6038439781251aca1084201401b803203d400b8075003600a4055801901ea03a40428049000a0384035842100e21c7439f803b1d2a41646ba824f21cd00ee01480cd1d6d006e00c80f5002e006c0458e0e8037006407a80170076152c00d403b81d2022c718401b803203d400b801b011636ca00dc31d00920ad4086830f0f6a131c3ba9121223a022c695401788fa006c02a80171fae40b482a8e291d62004415a90a707861eb43c681af03dd005e02a801b0032152400b8fdd009200140088103004600ec037905e807701dc0028049020615240798065056a00ea03bc0050092040c0088ebb014e04d2032c011013a106200bc47d1f5a400c00b8dff0afe00ea02ac01b011e015423e902d20aa3ac40088029019a429a02ac04d009200140148102809b11f4009401b88fa01240028009006a)) (q (ReplayFast.packedGroup 4 0x1174899401d800e0034009803520da3fc400a8371006e42fa002c0130c0e0004009820100064142000c005002608040018007002600d4012800b00960dc408a8059009e339c0008ce8800b004c01a80250016034400982010006007c012802300660004012800b06e2418a000c01300220804001800b075a00d4010801d000a0004213822d0d6a151c75040218812004c008800b006a009c26686d30042004c00880950056099401e402b854e2a2483a4027800e3a842a380fd04d9007e00380130402000c8354019804a007c005401786e20056012800a801b181c009400ba0b6002600182010025000e0128003002600d42288009067a004a004c0250006004c01a8fdc8007004c01a80d1000e004c004800b006a015c001800d075a012c0bb827303ea03fc10e82cf0e46010a001c0130012003401a800b0006015c38b817704e6004c004800b002200d4001827502590036006800b006e19fc22e801100ae00d4001887902720fe4768400d801600dc0ca83e5006a0034001400b802a002c1b880d8801b0ad426684dd01121ed4006401580160dc40078607006a332c02c8e791fd2216c43c894b09c23bb43b082cf0241003610284f680170dc400383ad0c0e00d47f190bf001e3af400b8d09043a13542d38f310592065400c83750586) (q (ReplayFast.packedGroup 2 0x8040018001209e005400982010006001c83580090096004c1b88005001e0064008820100821a4c043400986e200248314005802600d4002800d003a00247e2801120f6005c00d9065004a0fc400540178012003400980351f8a004483d801d000a3864014801f002e419200fc54701ba46cc894800b09c2) (ReplayFast.packedGroup 0 0x26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35696 : (runProg 6 (evenMask 217) (s35696,get4 s35696 0) p35696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h58 h67 h74 h85 h89 h116 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s35696 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3701,(R Z7578 u89 89),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z936,Z5511,Z936,Z936⟩,⟨(R u116 Z1856 116),(R Z6526 u89 89),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2555 113),Z7099,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4536,(R (R Z7738 u58 58) u122 122),(R (R Z270 u2 2) u5 5)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5862,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u119 Z2022 119),Z6739,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u51 Z3007 51),(R (R Z7216 u74 74) u89 89),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z478,Z4993,Z478,Z478⟩,⟨(R u96 Z1444 96),Z6094,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2231,Z6849,Z2231,Z2231⟩,⟨(R u119 Z3254 119),Z7325,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z663,Z5164,Z663,Z663⟩,⟨(R u32 Z1640 32),Z6276,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2361 48),Z6993,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3456,(R (R Z7450 u58 58) u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,Z7598,(R u1 Z90 1)⟩,⟨(R Z1014 u52 52),Z5658,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1924,Z6571,Z1924,Z1924⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7130,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z295,Z4769,Z7771,Z295⟩,⟨(R u96 Z1245 96),Z5950,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z6764,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3049 u115 115),(R (R Z7247 u74 74) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z536 u9 9),Z5053,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u85 Z1500 85),Z6139,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2261 48),(R Z6884 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3324,(R (R Z7359 u58 58) u122 122),Z3324,Z3324⟩⟩,⟨⟨Z706,Z5230,Z706,Z706⟩,⟨(R u96 Z1657 96),Z6324,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2404 48),Z7029,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3515,Z7481,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z161,Z3859,(R (R Z7630 u58 58) u122 122),Z161⟩,⟨(R u85 Z1076 85),Z5712,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1957,Z6626,Z1957,Z1957⟩,⟨Z2777,(R (R Z7164 u58 58) u122 122),Z2777,Z2777⟩⟩,⟨⟨Z329,Z4867,Z7802,Z329⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z6004,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z2133,Z6791,Z2133,Z2133⟩,⟨Z3137,(R (R (R Z7269 u58 58) u74 74) u122 122),Z3137,Z3137⟩⟩,⟨⟨Z565,Z5072,Z565,Z565⟩,⟨(R u96 Z1546 96),(R Z6182 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2308,(R (R (R Z6914 u58 58) u74 74) u122 122),Z2308,Z2308⟩,⟨Z3378,Z7391,Z3378,Z3378⟩⟩,⟨⟨Z749,Z5263,Z749,Z749⟩,⟨Z1756,Z6382,Z1756,Z1756⟩,⟨(R u112 Z2436 112),Z7053,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3589,(R Z7515 u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3877,(R Z7705 u89 89),(R u65 Z225 65)⟩,⟨(R u85 Z1129 85),Z5807,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1992,(R (R Z6704 u58 58) u122 122),Z1992,Z1992⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z7191 u74 74) u89 89),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z374,Z4928,Z374,Z374⟩,⟨Z1404,Z6046,Z1404,Z1404⟩,⟨Z2189,Z6817,Z2189,Z2189⟩,⟨(R Z3181 u58 58),(R (R Z7304 u58 58) u122 122),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z628,Z5127,Z628,Z628⟩,⟨(R u32 Z1582 32),(R Z6232 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2334,(R Z6960 u89 89),Z2334,Z2334⟩,⟨Z3430,Z7416,Z3430,Z3430⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5342,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6438 u58 58) u122 122),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2478 112),(R (R Z7079 u58 58) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3654,Z7538,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R Z7583 u89 89),(R u65 Z28 65)⟩,⟨(R u51 Z956 51),Z5561,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1871,Z6538,Z1871,Z1871⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7105,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z281,Z4732,Z7746,Z281⟩,⟨(R u32 Z1209 32),Z5868,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),(R (R Z6745 u58 58) u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3026,(R Z7220 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z512,Z5013,Z512,Z512⟩,⟨(R u96 Z1452 96),(R Z6104 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2237,Z6856,Z2237,Z2237⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7331,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z668,Z5183,Z668,Z668⟩,⟨(R u96 Z1645 96),Z6290,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),Z7001,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3463,Z7454,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,Z7605,(R u1 Z100 1)⟩,⟨(R u116 Z1019 116),Z5675,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1932,(R (R Z6589 u58 58) u122 122),Z1932,Z1932⟩,⟨Z2734,Z7137,Z2734,Z2734⟩⟩,⟨⟨Z299,Z4779,(R (R Z7779 u58 58) u122 122),Z299⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5958,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6770,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3078 u52 52) u58 58),(R Z7252 u74 74),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z542,Z5058,Z542,Z542⟩,⟨Z1508,Z6152,Z1508,Z1508⟩,⟨(R u112 Z2275 112),Z6891,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3328,Z7363,Z3328,Z3328⟩⟩,⟨⟨Z724,Z5241,Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6342,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2408 48),(R Z7038 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3534,Z7488,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3863,(R Z7689 u89 89),(R Z165 u2 2)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5726,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z1962,(R (R Z6642 u58 58) u122 122),Z1962,Z1962⟩,⟨(R Z2781 u117 117),(R Z7175 u74 74),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨(R Z347 u67 67),Z4903,(R (R Z7816 u58 58) u122 122),(R Z347 u67 67)⟩,⟨Z1360,(R (R Z6018 u58 58) u122 122),Z1360,Z1360⟩,⟨Z2138,Z6797,Z2138,Z2138⟩,⟨Z3144,(R (R (R Z7275 u58 58) u74 74) u122 122),Z3144,Z3144⟩⟩,⟨⟨Z588,Z5091,Z588,Z588⟩,⟨(R u96 Z1556 96),(R Z6194 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2313,(R (R Z6929 u58 58) u122 122),Z2313,Z2313⟩,⟨Z3392,Z7401,Z3392,Z3392⟩⟩,⟨⟨Z771,Z5267,Z771,Z771⟩,⟨Z1762,Z6394,Z1762,Z1762⟩,⟨(R u48 Z2458 48),Z7058,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3616,Z7522,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3881,(R Z7713 u89 89),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1147,Z5812,Z1147,Z1147⟩,⟨(R u119 Z2006 119),Z6715,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7195 u74 74),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z379,Z4942,Z379,Z379⟩,⟨(R Z1409 u89 89),(R Z6058 u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2203,(R Z6832 u89 89),Z2203,Z2203⟩,⟨(R Z3207 u122 122),Z7310,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5138,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z6240,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2339,Z6964,Z2339,Z2339⟩,⟨Z3436,Z7422,Z3436,Z3436⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5368,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1822,Z6446,Z1822,Z1822⟩,⟨(R u112 Z2482 112),(R Z7084 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3661,Z7544,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3716,Z7588,(R u65 Z62 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5597,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6552,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2668 116),(R Z7120 u89 89),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z287,Z4742,Z7752,Z287⟩,⟨(R u32 Z1219 32),Z5875,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),(R Z6751 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3032,(R Z7226 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z520,Z5019,Z520,Z520⟩,⟨Z1466,Z6118,Z1466,Z1466⟩,⟨(R u48 Z2247 48),Z6862,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7346 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z676,Z5189,Z676,Z676⟩,⟨(R u96 Z1649 96),Z6298,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),Z7008,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3495,Z7460,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,Z7611,(R u1 Z104 1)⟩,⟨(R u116 Z1025 116),Z5688,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1946,Z6594,Z1946,Z1946⟩,⟨Z2754,Z7144,Z2754,Z2754⟩⟩,⟨⟨Z308,Z4839,Z7789,Z308⟩,⟨Z1309,Z5970,Z1309,Z1309⟩,⟨Z2110,(R (R Z6776 u58 58) u122 122),Z2110,Z2110⟩,⟨Z3105,(R Z7257 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z551,Z5064,Z551,Z551⟩,⟨(R u32 Z1521 32),Z6166,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),(R (R Z6898 u58 58) u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3337,Z7370,Z3337,Z3337⟩⟩,⟨⟨Z738,Z5253,Z738,Z738⟩,⟨(R (R Z1733 u33 33) u50 50),Z6350,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z7043 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3557,Z7494,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z186,Z3869,(R Z7695 u89 89),Z186⟩,⟨(R Z1119 u21 21),Z5744,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1971,Z6648,Z1971,Z1971⟩,⟨(R Z2785 u117 117),(R Z7180 u74 74),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R Z352 u67 67),Z4910,(R (R Z7830 u58 58) u122 122),(R Z352 u67 67)⟩,⟨Z1375,Z6028,Z1375,Z1375⟩,⟨(R Z2162 u58 58),(R (R Z6803 u58 58) u122 122),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3153 u117 117),(R (R (R Z7291 u58 58) u74 74) u122 122),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z600,Z5104,Z600,Z600⟩,⟨(R u96 Z1561 96),(R Z6206 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,Z6944,Z2326,Z2326⟩,⟨Z3397,Z7406,Z3397,Z3397⟩⟩,⟨⟨Z775,Z5287,Z775,Z775⟩,⟨(R u51 Z1773 51),(R Z6408 u89 89),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2468 48),(R (R Z7065 u58 58) u122 122),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3620,(R (R Z7528 u58 58) u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3886,(R (R (R Z7724 u58 58) u89 89) u122 122),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1177 85),Z5816,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2014,Z6726,Z2014,Z2014⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7201 u74 74),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z405,Z4970,Z405,Z405⟩,⟨(R u32 Z1419 32),Z6070,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2214,(R Z6838 u89 89),Z2214,Z2214⟩,⟨(R Z3232 u55 55),Z7315,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z648,Z5142,Z648,Z648⟩,⟨(R u96 Z1606 96),(R Z6252 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2343,Z6970,Z2343,Z2343⟩,⟨Z3445,(R Z7437 u89 89),Z3445,Z3445⟩⟩,⟨⟨Z920,Z5459,Z920,Z920⟩,⟨Z1846,(R Z6500 u89 89),Z1846,Z1846⟩,⟨(R u112 Z2487 112),Z7088,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3668,Z7550,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3756,(R (R Z7594 u58 58) u122 122),(R u65 Z68 65)⟩,⟨Z990,Z5624,Z990,Z990⟩,⟨(R Z1918 u117 117),Z6566,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u116 Z2672 116),(R Z7126 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z291,Z4757,(R (R Z7766 u58 58) u122 122),Z291⟩,⟨(R u96 Z1235 96),Z5926,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),(R Z6757 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3041,(R (R Z7241 u74 74) u89 89),Z3041,Z3041⟩⟩,⟨⟨Z530,Z5042,Z530,Z530⟩,⟨Z1479,Z6132,Z1479,Z1479⟩,⟨(R u48 Z2254 48),Z6877,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3317,(R Z7352 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z693,Z5211,Z693,Z693⟩,⟨(R u96 Z1653 96),Z6314,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),Z7017,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3506,Z7466,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z148,Z3831,Z7617,Z148⟩,⟨(R u116 Z1035 116),Z5700,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1953,Z6612,Z1953,Z1953⟩,⟨Z2773,Z7151,Z2773,Z2773⟩⟩,⟨⟨(R Z321 u5 5),Z4854,Z7796,(R Z321 u5 5)⟩,⟨(R Z1329 u58 58),Z5990,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2121,Z6784,Z2121,Z2121⟩,⟨Z3121,(R Z7263 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R Z560 u67 67),Z5068,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1532 32),(R Z6174 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2302,(R Z6907 u74 74),Z2302,Z2302⟩,⟨Z3352,Z7378,Z3352,Z3352⟩⟩,⟨⟨Z742,Z5259,Z742,Z742⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6366,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R Z7048 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3564,Z7500,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3873,(R Z7700 u89 89),(R Z190 u67 67)⟩,⟨(R u85 Z1125 85),Z5752,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1975,Z6684,Z1975,Z1975⟩,⟨(R u119 Z2833 119),(R Z7186 u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z359,Z4916,Z7848,Z359⟩,⟨Z1385,Z6038,Z1385,Z1385⟩,⟨(R (R Z2185 u74 74) u122 122),Z6811,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R Z3157 u117 117),Z7297,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z617 u74 74),Z5117,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1576 32),(R (R (R Z6224 u58 58) u74 74) u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2330,Z6951,Z2330,Z2330⟩,⟨Z3418,(R Z7412 u89 89),Z3418,Z3418⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5305,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1787 u33 33),Z6420,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2474 112),(R Z7071 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3637,Z7532,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z263,Z4212,(R (R (R Z7731 u58 58) u89 89) u122 122),Z263⟩,⟨(R u85 Z1186 85),Z5852,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2018,Z6734,Z2018,Z2018⟩,⟨Z2999,(R Z7207 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4985,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1430 32),Z6082,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2225,(R (R Z6845 u58 58) u122 122),Z2225,Z2225⟩,⟨(R Z3236 u55 55),(R Z7321 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z654,Z5146,Z654,Z654⟩,⟨(R u32 Z1629 32),Z6264,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),(R Z6985 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3451,(R Z7443 u89 89),Z3451,Z3451⟩⟩,⟨⟨(R Z931 u81 81),Z5499,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1851,(R Z6514 u89 89),Z1851,Z1851⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7094,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3677,Z7560,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R Z7579 u89 89),(R u65 Z20 65)⟩,⟨Z944,Z5537,Z944,Z944⟩,⟨(R u116 Z1858 116),(R Z6528 u89 89),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2558 113),Z7100,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4620,Z7740,(R (R Z272 u2 2) u5 5)⟩,⟨Z1191,Z5864,Z1191,Z1191⟩,⟨(R u119 Z2023 119),Z6740,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3009,(R Z7217 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5001,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z6098,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2232,Z6851,Z2232,Z2232⟩,⟨(R u119 Z3255 119),Z7327,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z665,Z5167,Z665,Z665⟩,⟨(R u32 Z1642 32),(R (R Z6282 u58 58) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),Z6994,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3458,Z7451,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,Z7600,(R u1 Z91 1)⟩,⟨(R Z1015 u52 52),Z5661,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1927,Z6572,Z1927,Z1927⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7132,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z296,Z4773,(R (R Z7773 u58 58) u122 122),Z296⟩,⟨(R u96 Z1247 96),Z5951,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z6765,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3050 u115 115),(R Z7248 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z538 u9 9),Z5054,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u85 Z1501 85),Z6140,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2269 112),Z6887,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3325,Z7360,Z3325,Z3325⟩⟩,⟨⟨(R Z720 u74 74),Z5235,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1658 96),Z6330,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),(R (R Z7034 u58 58) u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3527,Z7482,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3860,(R (R Z7631 u58 58) u122 122),(R Z162 u2 2)⟩,⟨(R u85 Z1082 85),Z5720,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1958,Z6628,Z1958,Z1958⟩,⟨Z2778,(R (R Z7170 u58 58) u122 122),Z2778,Z2778⟩⟩,⟨⟨Z330,Z4875,(R (R Z7809 u58 58) u122 122),Z330⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z6010,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨Z2134,Z6792,Z2134,Z2134⟩,⟨Z3138,(R Z7270 u74 74),Z3138,Z3138⟩⟩,⟨⟨Z567,Z5077,Z567,Z567⟩,⟨(R u96 Z1547 96),(R Z6184 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2310,(R Z6916 u74 74),Z2310,Z2310⟩,⟨Z3380,(R (R Z7395 u58 58) u122 122),Z3380,Z3380⟩⟩,⟨⟨Z761,Z5264,Z761,Z761⟩,⟨Z1759,Z6384,Z1759,Z1759⟩,⟨(R u112 Z2437 112),Z7054,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3613,(R Z7517 u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3878,(R (R (R Z7709 u58 58) u89 89) u122 122),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1130 85),Z5809,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1999,(R (R Z6708 u58 58) u122 122),Z1999,Z1999⟩,⟨Z2840,(R Z7192 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z375,Z4930,Z375,Z375⟩,⟨Z1406,Z6048,Z1406,Z1406⟩,⟨Z2193,(R Z6829 u89 89),Z2193,Z2193⟩,⟨Z3182,Z7305,Z3182,Z3182⟩⟩,⟨⟨Z634,Z5128,Z634,Z634⟩,⟨(R u96 Z1599 96),Z6234,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2335,Z6961,Z2335,Z2335⟩,⟨Z3432,Z7418,Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5345,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6440 u58 58) u122 122),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2479 112),Z7080,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3656,Z7539,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R (R (R Z7585 u58 58) u89 89) u122 122),(R u65 Z30 65)⟩,⟨(R Z957 u17 17),Z5589,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1873,Z6540,Z1873,Z1873⟩,⟨(R u116 Z2665 116),Z7106,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z282,Z4733,Z7747,Z282⟩,⟨(R u32 Z1215 32),Z5870,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z6747,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3028,(R Z7222 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z517,Z5014,Z517,Z517⟩,⟨(R u96 Z1456 96),Z6106,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2238,Z6858,Z2238,Z2238⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7343 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z669,Z5184,Z669,Z669⟩,⟨(R u96 Z1646 96),Z6292,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),Z7004,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3465,Z7456,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,Z7607,(R u1 Z101 1)⟩,⟨(R u116 Z1022 116),Z5677,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1934,(R (R Z6590 u58 58) u122 122),Z1934,Z1934⟩,⟨Z2748,Z7138,Z2748,Z2748⟩⟩,⟨⟨Z300,Z4786,Z7780,Z300⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z5962 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6771,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3086 116),(R (R (R Z7254 u58 58) u74 74) u122 122),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z545,Z5059,Z545,Z545⟩,⟨(R u85 Z1512 85),(R (R Z6158 u58 58) u122 122),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2279 112),Z6892,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3331,Z7365,Z3331,Z3331⟩⟩,⟨⟨Z735,Z5242,Z735,Z735⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6344,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2409 48),(R Z7039 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3536,Z7491,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z180,Z3864,(R Z7690 u89 89),Z180⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5727,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z1963,(R (R Z6643 u58 58) u122 122),Z1963,Z1963⟩,⟨(R Z2782 u117 117),(R (R Z7177 u74 74) u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R Z348 u67 67),Z4904,Z7817,(R Z348 u67 67)⟩,⟨Z1371,(R (R Z6019 u58 58) u122 122),Z1371,Z1371⟩,⟨Z2141,Z6798,Z2141,Z2141⟩,⟨Z3147,(R Z7276 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z590,Z5097,Z590,Z590⟩,⟨(R u96 Z1558 96),(R Z6198 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,Z6933,Z2314,Z2314⟩,⟨Z3393,Z7402,Z3393,Z3393⟩⟩,⟨⟨Z772,Z5272,Z772,Z772⟩,⟨Z1763,Z6396,Z1763,Z1763⟩,⟨(R u48 Z2462 48),Z7059,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3617,Z7523,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3883,(R (R (R Z7715 u58 58) u89 89) u122 122),(R u65 Z233 65)⟩,⟨Z1148,Z5813,Z1148,Z1148⟩,⟨Z2007,Z6717,Z2007,Z2007⟩,⟨(R Z2866 u52 52),(R Z7197 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z380,Z4956,Z380,Z380⟩,⟨(R Z1410 u89 89),Z6062,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2204,(R Z6834 u89 89),Z2204,Z2204⟩,⟨Z3208,Z7311,Z3208,Z3208⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5139,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z6242,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2340,Z6966,Z2340,Z2340⟩,⟨Z3437,(R Z7434 u89 89),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5414,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1843 u52 52),Z6448,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2483 112),Z7085,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3663,Z7545,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3719,Z7589,(R u65 Z64 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5601,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6558 u58 58) u122 122),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2669 116),(R Z7121 u89 89),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z288,Z4746,Z7753,Z288⟩,⟨(R u32 Z1221 32),Z5879,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),(R Z6754 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,(R (R Z7238 u74 74) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z521,Z5020,Z521,Z521⟩,⟨Z1472,Z6120,Z1472,Z1472⟩,⟨(R u48 Z2248 48),(R (R Z6866 u58 58) u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7348 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z678,Z5192,Z678,Z678⟩,⟨(R u96 Z1650 96),Z6300,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),Z7009,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3496,Z7461,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3828,Z7613,Z141⟩,⟨(R u116 Z1028 116),Z5692,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1948,Z6598,Z1948,Z1948⟩,⟨(R (R Z2757 u50 50) u53 53),Z7145,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z309,Z4848,Z7790,Z309⟩,⟨Z1312,Z5974,Z1312,Z1312⟩,⟨Z2112,Z6778,Z2112,Z2112⟩,⟨Z3108,(R Z7258 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z554,Z5065,Z554,Z554⟩,⟨(R u32 Z1522 32),Z6168,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),(R Z6903 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3339,Z7372,Z3339,Z3339⟩⟩,⟨⟨Z739,Z5255,Z739,Z739⟩,⟨(R (R Z1734 u2 2) u33 33),Z6352,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2429 112),(R Z7044 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3559,Z7496,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z187,Z3870,(R Z7696 u89 89),Z187⟩,⟨Z1121,Z5745,Z1121,Z1121⟩,⟨Z1972,Z6652,Z1972,Z1972⟩,⟨(R u119 Z2821 119),(R Z7181 u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z353,Z4911,(R (R Z7831 u58 58) u122 122),Z353⟩,⟨Z1376,Z6030,Z1376,Z1376⟩,⟨Z2164,Z6805,Z2164,Z2164⟩,⟨Z3154,Z7293,Z3154,Z3154⟩⟩,⟨⟨(R Z613 u74 74),Z5105,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1573 32),(R Z6214 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2327,Z6945,Z2327,Z2327⟩,⟨Z3399,(R (R Z7408 u58 58) u122 122),Z3399,Z3399⟩⟩,⟨⟨Z777,Z5298,Z777,Z777⟩,⟨Z1774,Z6410,Z1774,Z1774⟩,⟨(R u48 Z2471 48),Z7066,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3632,Z7529,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z247,Z4124,(R Z7725 u89 89),Z247⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5834,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u119 Z2015 119),(R (R Z6728 u58 58) u122 122),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u113 Z2930 113),(R Z7202 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4974,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1420 32),Z6072,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,Z6839,Z2217,Z2217⟩,⟨(R Z3233 u55 55),(R (R Z7317 u58 58) u122 122),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z650,Z5143,Z650,Z650⟩,⟨(R u96 Z1608 96),Z6254,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2344,(R Z6982 u89 89),Z2344,Z2344⟩,⟨Z3446,(R Z7439 u89 89),Z3446,Z3446⟩⟩,⟨⟨Z921,Z5476,Z921,Z921⟩,⟨(R u116 Z1847 116),(R Z6502 u89 89),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2508 113),Z7090,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3670,Z7551,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3758,Z7595,(R u65 Z71 65)⟩,⟨Z991,Z5638,Z991,Z991⟩,⟨(R Z1920 u117 117),Z6568,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2673 116),(R Z7127 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z292,Z4758,(R (R Z7767 u58 58) u122 122),Z292⟩,⟨(R u96 Z1238 96),Z5934,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),(R (R (R Z6761 u58 58) u74 74) u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3044,(R (R Z7243 u74 74) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z531,Z5047,Z531,Z531⟩,⟨Z1482,Z6134,Z1482,Z1482⟩,⟨(R u48 Z2255 48),(R (R Z6881 u58 58) u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3319,Z7353,Z3319,Z3319⟩⟩,⟨⟨Z694,Z5213,Z694,Z694⟩,⟨(R u96 Z1654 96),Z6318,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),(R (R Z7019 u58 58) u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3510,(R (R Z7471 u58 58) u122 122),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z158,Z3832,(R (R Z7624 u58 58) u122 122),Z158⟩,⟨Z1036,Z5704,Z1036,Z1036⟩,⟨Z1954,(R (R Z6618 u58 58) u122 122),Z1954,Z1954⟩,⟨Z2774,Z7153,Z2774,Z2774⟩⟩,⟨⟨(R Z322 u5 5),Z4861,Z7798,(R Z322 u5 5)⟩,⟨(R Z1333 u58 58),Z5994,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2125,Z6786,Z2125,Z2125⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7264 u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z5069,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1533 32),(R Z6176 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2304,(R Z6909 u74 74),Z2304,Z2304⟩,⟨Z3357,(R (R Z7380 u58 58) u122 122),Z3357,Z3357⟩⟩,⟨⟨Z746,Z5260,Z746,Z746⟩,⟨Z1749,Z6370,Z1749,Z1749⟩,⟨(R u112 Z2433 112),(R (R (R Z7050 u58 58) u74 74) u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3566,(R Z7512 u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3874,(R (R (R Z7702 u58 58) u89 89) u122 122),(R Z191 u67 67)⟩,⟨(R u85 Z1126 85),Z5760,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1976,Z6686,Z1976,Z1976⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7187 u74 74),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z365,Z4924,(R (R Z7852 u58 58) u122 122),Z365⟩,⟨Z1394,Z6040,Z1394,Z1394⟩,⟨(R (R Z2186 u74 74) u122 122),Z6813,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3158,Z7298,Z3158,Z3158⟩⟩,⟨⟨Z618,Z5120,Z618,Z618⟩,⟨(R u32 Z1578 32),(R Z6226 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2331,Z6952,Z2331,Z2331⟩,⟨Z3420,Z7413,Z3420,Z3420⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5306,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,Z6422,Z1796,Z1796⟩,⟨(R u112 Z2475 112),Z7073,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3639,Z7534,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z267,Z4236,(R Z7732 u89 89),Z267⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5857,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 Z2019 119),Z6735,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u51 Z3004 51),(R Z7208 u74 74),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z471,Z4986,Z471,Z471⟩,⟨(R u32 Z1431 32),Z6084,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,Z6846,Z2226,Z2226⟩,⟨(R u119 Z3248 119),Z7322,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z656,Z5147,Z656,Z656⟩,⟨(R u32 Z1632 32),Z6266,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z6989 u58 58) u89 89) u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3452,Z7444,Z3452,Z3452⟩⟩,⟨⟨(R Z932 u81 81),Z5501,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u116 Z1852 116),(R Z6516 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7096 u89 89),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3684,(R (R Z7564 u58 58) u122 122),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3704,(R Z7580 u89 89),(R u65 Z21 65)⟩,⟨(R u51 Z945 51),Z5540,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u116 Z1860 116),(R Z6530 u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7102,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z276,Z4656,Z7741,Z276⟩,⟨(R u119 Z1192 119),Z5865,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2025,Z6741,Z2025,Z2025⟩,⟨(R u51 Z3017 51),(R Z7218 u74 74),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5002,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z6100,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2235,(R (R Z6853 u58 58) u122 122),Z2235,Z2235⟩,⟨Z3260,(R (R Z7329 u58 58) u122 122),Z3260,Z3260⟩⟩,⟨⟨Z666,Z5173,Z666,Z666⟩,⟨(R u96 Z1643 96),(R (R Z6284 u58 58) u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),(R (R Z6998 u58 58) u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3460,Z7452,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R Z7602 u58 58) u122 122),(R u1 Z92 1)⟩,⟨Z1016,Z5671,Z1016,Z1016⟩,⟨Z1930,Z6574,Z1930,Z1930⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R Z7134 u58 58) u122 122),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z297,Z4774,Z7774,Z297⟩,⟨Z1255,Z5954,Z1255,Z1255⟩,⟨Z2083,Z6766,Z2083,Z2083⟩,⟨(R Z3051 u115 115),(R Z7249 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z539,Z5056,Z539,Z539⟩,⟨(R u85 Z1506 85),Z6142,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2273 112),Z6888,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3326,Z7361,Z3326,Z3326⟩⟩,⟨⟨Z721,Z5237,Z721,Z721⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6338 u58 58) u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2406 48),(R (R Z7035 u58 58) u122 122),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3528,(R (R Z7486 u58 58) u122 122),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3861,Z7632,(R Z163 u2 2)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5723,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1959,Z6634,Z1959,Z1959⟩,⟨Z2779,(R (R Z7171 u58 58) u122 122),Z2779,Z2779⟩⟩,⟨⟨Z336,Z4878,Z7810,Z336⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z6012,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨Z2135,(R Z6795 u89 89),Z2135,Z2135⟩,⟨Z3141,(R Z7271 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z573,Z5078,Z573,Z573⟩,⟨(R u96 Z1548 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2311,Z6919,Z2311,Z2311⟩,⟨Z3384,Z7398,Z3384,Z3384⟩⟩,⟨⟨Z767,Z5265,Z767,Z767⟩,⟨Z1760,(R (R Z6390 u58 58) u122 122),Z1760,Z1760⟩,⟨(R u48 Z2456 48),Z7055,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3614,(R Z7520 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3879,(R Z7710 u89 89),(R u65 Z227 65)⟩,⟨(R u85 Z1131 85),Z5810,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2002 u55 55),Z6712,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z7193 u74 74),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z377,Z4932,Z377,Z377⟩,⟨(R Z1407 u89 89),Z6050,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2199,(R Z6830 u89 89),Z2199,Z2199⟩,⟨(R Z3184 u58 58),Z7307,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5133,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z6236,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2336,Z6962,Z2336,Z2336⟩,⟨Z3433,(R (R Z7420 u58 58) u122 122),Z3433,Z3433⟩⟩,⟨⟨Z883,Z5353,Z883,Z883⟩,⟨Z1818,Z6442,Z1818,Z1818⟩,⟨(R u112 Z2480 112),Z7081,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3658,Z7541,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,(R Z7586 u89 89),(R u65 Z32 65)⟩,⟨Z967,Z5592,Z967,Z967⟩,⟨(R (R Z1892 u33 33) u53 53),Z6542,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2666 116),(R Z7118 u89 89),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z283,Z4734,Z7749,Z283⟩,⟨(R u32 Z1216 32),Z5871,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),(R Z6748 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3029,(R (R (R Z7224 u58 58) u74 74) u122 122),Z3029,Z3029⟩⟩,⟨⟨Z518,Z5015,Z518,Z518⟩,⟨(R u96 Z1457 96),Z6110,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2240,(R (R Z6860 u58 58) u122 122),Z2240,Z2240⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7344 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z670,Z5185,Z670,Z670⟩,⟨(R u96 Z1647 96),Z6294,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),(R (R Z7006 u58 58) u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3488,(R (R Z7458 u58 58) u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R (R Z7609 u58 58) u122 122),(R u1 Z102 1)⟩,⟨Z1023,Z5679,Z1023,Z1023⟩,⟨Z1936,(R (R Z6591 u58 58) u122 122),Z1936,Z1936⟩,⟨Z2749,Z7140,Z2749,Z2749⟩⟩,⟨⟨Z305,Z4821,Z7781,Z305⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z5964 u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6772,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3087 116),(R Z7255 u74 74),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z548,Z5062,Z548,Z548⟩,⟨(R Z1515 u89 89),(R (R Z6160 u58 58) u122 122),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2280 112),Z6893,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3333,(R (R Z7367 u58 58) u122 122),Z3333,Z3333⟩⟩,⟨⟨Z736,Z5247,Z736,Z736⟩,⟨Z1712,Z6346,Z1712,Z1712⟩,⟨(R u48 Z2410 48),(R Z7040 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3553,Z7492,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z184,Z3866,(R Z7692 u89 89),Z184⟩,⟨Z1095,Z5738,Z1095,Z1095⟩,⟨Z1968,(R (R Z6644 u58 58) u122 122),Z1968,Z1968⟩,⟨(R Z2783 u117 117),(R Z7178 u74 74),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R Z349 u67 67),Z4905,(R (R Z7824 u58 58) u122 122),(R Z349 u67 67)⟩,⟨Z1373,(R (R Z6020 u58 58) u122 122),Z1373,Z1373⟩,⟨Z2145,Z6799,Z2145,Z2145⟩,⟨Z3150,(R (R (R Z7284 u58 58) u74 74) u122 122),Z3150,Z3150⟩⟩,⟨⟨Z591,Z5100,Z591,Z591⟩,⟨(R u96 Z1559 96),(R Z6200 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6937,Z2315,Z2315⟩,⟨Z3394,Z7403,Z3394,Z3394⟩⟩,⟨⟨Z773,Z5280,Z773,Z773⟩,⟨Z1765,Z6400,Z1765,Z1765⟩,⟨(R u48 Z2465 48),Z7060,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3618,Z7524,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3884,(R Z7716 u89 89),(R u85 (R u65 Z237 65) 85)⟩,⟨(R Z1173 u55 55),Z5814,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2009 119),Z6718,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R (R (R Z7199 u58 58) u74 74) u122 122),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z403,Z4957,Z403,Z403⟩,⟨Z1411,Z6064,Z1411,Z1411⟩,⟨Z2205,(R (R (R Z6836 u58 58) u89 89) u122 122),Z2205,Z2205⟩,⟨(R Z3210 u122 122),Z7312,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z645,Z5140,Z645,Z645⟩,⟨(R u96 Z1604 96),Z6244,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2341,(R (R Z6968 u58 58) u122 122),Z2341,Z2341⟩,⟨Z3439,(R Z7435 u89 89),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5417,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1844 u52 52),(R Z6494 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2484 112),Z7086,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3665,Z7547,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3724,Z7590,(R u65 Z65 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5603,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6560 u58 58) u122 122),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2670 116),(R Z7123 u89 89),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z289,Z4751,(R (R Z7760 u58 58) u122 122),Z289⟩,⟨(R u96 Z1229 96),Z5883,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),(R Z6755 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3037,(R (R Z7239 u74 74) u89 89),Z3037,Z3037⟩⟩,⟨⟨Z522,Z5028,Z522,Z522⟩,⟨Z1476,(R Z6126 u89 89),Z1476,Z1476⟩,⟨(R u48 Z2249 48),(R (R Z6875 u58 58) u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7350 u58 58) u89 89) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z679,Z5197,Z679,Z679⟩,⟨(R u96 Z1651 96),(R Z6306 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),(R (R Z7013 u58 58) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3500,Z7463,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z146,Z3829,(R (R Z7615 u58 58) u122 122),Z146⟩,⟨(R u116 Z1030 116),Z5693,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1950,Z6602,Z1950,Z1950⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7149 u58 58) u122 122),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z310,Z4849,(R (R Z7794 u58 58) u122 122),Z310⟩,⟨Z1315,Z5978,Z1315,Z1315⟩,⟨Z2113,Z6780,Z2113,Z2113⟩,⟨Z3109,(R Z7260 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z557,Z5066,Z557,Z557⟩,⟨(R u32 Z1523 32),(R Z6170 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),(R Z6904 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3341,(R (R Z7374 u58 58) u122 122),Z3341,Z3341⟩⟩,⟨⟨Z740,Z5257,Z740,Z740⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6358 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R Z7045 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3560,(R (R Z7498 u58 58) u122 122),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3871,(R Z7697 u89 89),(R Z188 u67 67)⟩,⟨(R u85 Z1122 85),Z5746,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1973,(R (R Z6678 u58 58) u122 122),Z1973,Z1973⟩,⟨(R u119 Z2822 119),(R Z7183 u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z354,Z4912,Z7832,Z354⟩,⟨Z1380,(R Z6034 u74 74),Z1380,Z1380⟩,⟨Z2167,(R Z6807 u89 89),Z2167,Z2167⟩,⟨(R Z3155 u117 117),Z7294,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z614 u74 74),Z5110,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1574 32),(R Z6216 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2328,Z6946,Z2328,Z2328⟩,⟨Z3412,Z7409,Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5303,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u51 Z1775 51),Z6414,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2472 112),Z7068,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3633,Z7530,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z261,Z4148,(R Z7726 u89 89),Z261⟩,⟨(R u119 Z1181 119),Z5837,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2016,(R Z6731 u74 74),Z2016,Z2016⟩,⟨(R u113 Z2933 113),(R (R Z7204 u74 74) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4979,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1425 32),Z6074,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2223,Z6840,Z2223,Z2223⟩,⟨Z3234,Z7318,Z3234,Z3234⟩⟩,⟨⟨Z651,Z5144,Z651,Z651⟩,⟨(R u32 Z1627 32),Z6258,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2345,(R Z6983 u89 89),Z2345,Z2345⟩,⟨Z3447,(R (R (R Z7441 u58 58) u89 89) u122 122),Z3447,Z3447⟩⟩,⟨⟨Z922,Z5478,Z922,Z922⟩,⟨Z1848,(R Z6504 u89 89),Z1848,Z1848⟩,⟨(R u113 Z2509 113),(R (R Z7092 u58 58) u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3672,(R (R Z7558 u58 58) u122 122),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3759,Z7596,(R Z87 u74 74)⟩,⟨Z992,Z5649,Z992,Z992⟩,⟨(R Z1922 u117 117),Z6569,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 Z2674 116),Z7128,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z293,Z4761,Z7768,Z293⟩,⟨(R u96 Z1241 96),(R (R Z5943 u58 58) u122 122),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),(R Z6762 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3046 u115 115),(R (R (R (R Z7245 u58 58) u74 74) u89 89) u122 122),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z533 u9 9),Z5050,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1485,Z6137,Z1485,Z1485⟩,⟨(R u48 Z2259 48),(R (R Z6882 u58 58) u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3321,Z7354,Z3321,Z3321⟩⟩,⟨⟨Z695,Z5217,Z695,Z695⟩,⟨(R u96 Z1655 96),Z6320,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),Z7020,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3512,Z7472,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z7625,Z159⟩,⟨(R u85 Z1070 85),Z5706,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1955,Z6622,Z1955,Z1955⟩,⟨Z2775,(R (R Z7155 u58 58) u122 122),Z2775,Z2775⟩⟩,⟨⟨(R Z323 u5 5),Z4862,(R (R Z7800 u58 58) u122 122),(R Z323 u5 5)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5998,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2130,Z6788,Z2130,Z2130⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7265 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z5070,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1534 32),(R Z6178 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2305,(R Z6910 u74 74),Z2305,Z2305⟩,⟨Z3372,(R (R Z7389 u58 58) u122 122),Z3372,Z3372⟩⟩,⟨⟨Z747,Z5261,Z747,Z747⟩,⟨Z1750,Z6374,Z1750,Z1750⟩,⟨(R u112 Z2434 112),(R Z7051 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3572,(R Z7513 u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3875,(R Z7703 u89 89),(R Z192 u67 67)⟩,⟨(R u85 Z1127 85),Z5785,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1977,Z6688,Z1977,Z1977⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7188 u74 74),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z366,Z4926,Z366,Z366⟩,⟨Z1395,Z6042,Z1395,Z1395⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z6815 u58 58) u122 122),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3166,Z7299,Z3166,Z3166⟩⟩,⟨⟨Z621,Z5122,Z621,Z621⟩,⟨(R u32 Z1580 32),(R Z6228 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,(R (R Z6956 u58 58) u122 122),Z2332,Z2332⟩,⟨Z3424,Z7414,Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5309,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1812 u115 115),Z6430,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2476 112),Z7074,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3641,(R (R Z7536 u58 58) u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4288,Z7733,(R (R Z268 u2 2) u5 5)⟩,⟨(R u85 Z1188 85),Z5859,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u119 Z2020 119),(R Z6737 u89 89),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3005,(R (R (R Z7212 u58 58) u74 74) u122 122),Z3005,Z3005⟩⟩,⟨⟨Z472,Z4988,Z472,Z472⟩,⟨(R u32 Z1432 32),(R (R Z6090 u58 58) u122 122),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,Z6847,Z2229,Z2229⟩,⟨(R u119 Z3251 119),Z7323,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z657,Z5152,Z657,Z657⟩,⟨(R u32 Z1633 32),Z6268,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2352 48),(R Z6991 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3454,Z7445,Z3454,Z3454⟩⟩,⟨⟨(R Z933 u81 81),Z5505,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1853,(R (R (R Z6522 u58 58) u89 89) u122 122),Z1853,Z1853⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7097,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3688,(R (R Z7565 u58 58) u122 122),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R Z7581 u89 89),(R u65 Z23 65)⟩,⟨(R u51 Z946 51),Z5541,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1866,Z6534,Z1866,Z1866⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7104 u58 58) u122 122),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z277,Z4720,(R (R Z7745 u58 58) u122 122),Z277⟩,⟨(R u119 Z1193 119),Z5866,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2039 48),Z6743,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3018,(R Z7219 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5007,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),(R Z6102 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,Z6854,Z2236,Z2236⟩,⟨Z3264,Z7330,Z3264,Z3264⟩⟩,⟨⟨Z667,Z5178,Z667,Z667⟩,⟨(R u96 Z1644 96),Z6288,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),Z6999,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3462,Z7453,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,Z7603,(R u1 Z99 1)⟩,⟨Z1018,Z5674,Z1018,Z1018⟩,⟨Z1931,Z6576,Z1931,Z1931⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7135,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z298,Z4775,Z7775,Z298⟩,⟨(R (R Z1275 u9 9) u17 17),Z5956,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2084,Z6769,Z2084,Z2084⟩,⟨(R Z3075 u58 58),(R Z7250 u74 74),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z541,Z5057,Z541,Z541⟩,⟨(R u85 Z1507 85),Z6150,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2274 112),(R Z6890 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3327,Z7362,Z3327,Z3327⟩⟩,⟨⟨(R Z723 u74 74),Z5240,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6340 u58 58) u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2407 48),(R Z7037 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3531,(R (R Z7487 u58 58) u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3862,(R Z7688 u89 89),(R Z164 u2 2)⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5724,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z1960,Z6636,Z1960,Z1960⟩,⟨Z2780,(R Z7174 u74 74),Z2780,Z2780⟩⟩,⟨⟨Z346,Z4900,(R (R Z7815 u58 58) u122 122),Z346⟩,⟨(R (R Z1359 u74 74) u122 122),(R (R Z6017 u58 58) u122 122),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2136,Z6796,Z2136,Z2136⟩,⟨Z3143,(R Z7273 u74 74),Z3143,Z3143⟩⟩,⟨⟨Z586,Z5083,Z586,Z586⟩,⟨(R u96 Z1549 96),(R (R Z6192 u74 74) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2312,Z6923,Z2312,Z2312⟩,⟨Z3385,(R Z7400 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z768,Z5266,Z768,Z768⟩,⟨Z1761,(R (R Z6392 u58 58) u122 122),Z1761,Z1761⟩,⟨(R u48 Z2457 48),(R Z7057 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3615,(R Z7521 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3880,(R Z7711 u89 89),(R u65 Z231 65)⟩,⟨Z1140,Z5811,Z1140,Z1140⟩,⟨Z2004,(R Z6714 u74 74),Z2004,Z2004⟩,⟨(R Z2864 u55 55),(R Z7194 u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z378,Z4939,Z378,Z378⟩,⟨(R Z1408 u89 89),Z6052,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2202,(R Z6831 u89 89),Z2202,Z2202⟩,⟨Z3192,(R Z7309 u89 89),Z3192,Z3192⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5137,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z6238,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,Z6963,Z2338,Z2338⟩,⟨Z3434,Z7421,Z3434,Z3434⟩⟩,⟨⟨Z894,Z5362,Z894,Z894⟩,⟨Z1819,Z6444,Z1819,Z1819⟩,⟨(R u112 Z2481 112),Z7082,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3660,(R (R Z7543 u58 58) u122 122),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3715,(R Z7587 u89 89),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R (R Z984 u81 81) u115 115),Z5594,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6544,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 Z2667 116),(R Z7119 u89 89),(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨Z285,Z4741,(R (R Z7751 u58 58) u122 122),Z285⟩,⟨(R u32 Z1218 32),Z5872,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),(R Z6750 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3031,(R Z7225 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z519,Z5016,Z519,Z519⟩,⟨(R u96 Z1458 96),Z6114,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),Z6861,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7345 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z671,Z5186,Z671,Z671⟩,⟨(R u96 Z1648 96),Z6296,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),Z7007,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3493,Z7459,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,Z7610,(R u1 Z103 1)⟩,⟨(R u116 Z1024 116),Z5680,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1943,(R (R Z6592 u58 58) u122 122),Z1943,Z1943⟩,⟨Z2750,(R (R Z7142 u58 58) u122 122),Z2750,Z2750⟩⟩,⟨⟨Z307,Z4828,(R (R Z7788 u58 58) u122 122),Z307⟩,⟨Z1307,Z5966,Z1307,Z1307⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6774,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3101 u122 122),(R Z7256 u74 74),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z550,Z5063,Z550,Z550⟩,⟨(R u32 Z1520 32),Z6162,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),Z6894,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3335,Z7369,Z3335,Z3335⟩⟩,⟨⟨Z737,Z5249,Z737,Z737⟩,⟨Z1723,Z6348,Z1723,Z1723⟩,⟨(R u48 Z2411 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3555,Z7493,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z185,Z3868,(R (R (R Z7694 u58 58) u89 89) u122 122),Z185⟩,⟨Z1114,Z5743,Z1114,Z1114⟩,⟨Z1970,Z6646,Z1970,Z1970⟩,⟨(R Z2784 u117 117),(R Z7179 u74 74),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R Z351 u67 67),Z4908,Z7825,(R Z351 u67 67)⟩,⟨Z1374,Z6026,Z1374,Z1374⟩,⟨(R Z2159 u58 58),Z6801,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3152 u117 117),(R (R (R Z7290 u58 58) u74 74) u122 122),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z599,Z5103,Z599,Z599⟩,⟨(R u96 Z1560 96),(R Z6202 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,(R (R Z6943 u58 58) u122 122),Z2319,Z2319⟩,⟨Z3395,Z7404,Z3395,Z3395⟩⟩,⟨⟨Z774,Z5284,Z774,Z774⟩,⟨(R u51 Z1771 51),(R Z6406 u89 89),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2466 48),Z7061,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3619,Z7526,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3885,(R Z7717 u89 89),(R u65 Z238 65)⟩,⟨(R u85 Z1175 85),Z5815,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2010,(R Z6720 u89 89),Z2010,Z2010⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7200 u74 74),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z404,Z4969,Z404,Z404⟩,⟨(R Z1412 u89 89),Z6066,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2212,(R Z6837 u89 89),Z2212,Z2212⟩,⟨Z3211,Z7313,Z3211,Z3211⟩⟩,⟨⟨Z647,Z5141,Z647,Z647⟩,⟨(R u96 Z1605 96),(R Z6250 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2342,Z6969,Z2342,Z2342⟩,⟨Z3443,(R Z7436 u89 89),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5453,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1845,(R Z6498 u89 89),Z1845,Z1845⟩,⟨(R u112 Z2485 112),Z7087,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3666,(R (R Z7549 u58 58) u122 122),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3735,Z7592,(R u65 Z67 65)⟩,⟨Z989,Z5618,Z989,Z989⟩,⟨Z1899,Z6564,Z1899,Z1899⟩,⟨(R u116 Z2671 116),(R (R (R Z7125 u58 58) u89 89) u122 122),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z290,Z4755,Z7761,Z290⟩,⟨(R u96 Z1232 96),(R Z5887 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),(R Z6756 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3038,(R (R Z7240 u74 74) u89 89),Z3038,Z3038⟩⟩,⟨⟨Z529,Z5031,Z529,Z529⟩,⟨Z1478,Z6130,Z1478,Z1478⟩,⟨(R u48 Z2253 48),Z6876,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7351 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z680,Z5203,Z680,Z680⟩,⟨(R u96 Z1652 96),Z6310,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),Z7014,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3505,(R (R Z7465 u58 58) u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z147,Z3830,Z7616,Z147⟩,⟨(R u116 Z1031 116),Z5698,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1951,Z6604,Z1951,Z1951⟩,⟨Z2771,Z7150,Z2771,Z2771⟩⟩,⟨⟨Z320,Z4853,(R (R Z7795 u58 58) u122 122),Z320⟩,⟨Z1324,(R Z5986 u89 89),Z1324,Z1324⟩,⟨Z2119,Z6783,Z2119,Z2119⟩,⟨Z3115,(R (R (R Z7262 u58 58) u74 74) u122 122),Z3115,Z3115⟩⟩,⟨⟨(R Z559 u67 67),Z5067,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1531 32),(R Z6172 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,(R (R Z6906 u74 74) u89 89),Z2295,Z2295⟩,⟨Z3351,Z7375,Z3351,Z3351⟩⟩,⟨⟨Z741,Z5258,Z741,Z741⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6362,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R Z7046 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3561,Z7499,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3872,(R Z7698 u89 89),(R Z189 u67 67)⟩,⟨(R u85 Z1124 85),Z5749,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1974,(R (R Z6680 u58 58) u122 122),Z1974,Z1974⟩,⟨(R u119 Z2823 119),(R (R (R Z7185 u58 58) u74 74) u122 122),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z356,Z4915,(R (R Z7847 u58 58) u122 122),Z356⟩,⟨Z1383,(R Z6036 u74 74),Z1383,Z1383⟩,⟨(R Z2184 u74 74),Z6808,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3156 u117 117),(R Z7296 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z616,Z5116,Z616,Z616⟩,⟨(R u32 Z1575 32),(R (R (R Z6222 u58 58) u74 74) u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,Z6950,Z2329,Z2329⟩,⟨Z3417,Z7410,Z3417,Z3417⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5304,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u51 Z1785 51),Z6418,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2473 112),Z7069,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3635,Z7531,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z262,Z4172,(R (R (R Z7730 u58 58) u89 89) u122 122),Z262⟩,⟨(R u85 Z1185 85),Z5849,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u119 Z2017 119),Z6732,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2936 113),(R Z7206 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4981,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1426 32),Z6076,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2224,Z6841,Z2224,Z2224⟩,⟨(R Z3235 u55 55),Z7319,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z652,Z5145,Z652,Z652⟩,⟨(R u32 Z1628 32),Z6262,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2349 48),(R Z6984 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3449,(R Z7442 u89 89),Z3449,Z3449⟩⟩,⟨⟨Z927,Z5480,Z927,Z927⟩,⟨(R u116 Z1850 116),(R Z6506 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z7093,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,⟨Z3675,Z7559,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3760,Z7597,(R u1 Z89 1)⟩,⟨Z1001,Z5652,Z1001,Z1001⟩,⟨(R Z1923 u117 117),Z6570,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7129,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z294,Z4763,Z7769,Z294⟩,⟨(R u96 Z1244 96),Z5946,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),(R Z6763 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3047 u115 115),(R (R Z7246 u74 74) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z534 u9 9),Z5051,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R Z1490 u21 21),Z6138,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2260 48),Z6883,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3323,Z7355,Z3323,Z3323⟩⟩,⟨⟨Z697,Z5224,Z697,Z697⟩,⟨(R u96 Z1656 96),Z6322,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),(R (R Z7028 u58 58) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3514,(R (R Z7480 u58 58) u122 122),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z160,Z3858,Z7626,Z160⟩,⟨(R u85 Z1071 85),Z5707,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1956,Z6624,Z1956,Z1956⟩,⟨Z2776,Z7156,Z2776,Z2776⟩⟩,⟨⟨(R Z326 u5 5),Z4863,Z7801,(R Z326 u5 5)⟩,⟨(R (R Z1355 u89 89) u122 122),Z6002,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2131,(R (R Z6790 u58 58) u122 122),Z2131,Z2131⟩,⟨Z3132,(R Z7267 u74 74),Z3132,Z3132⟩⟩,⟨⟨(R Z564 u67 67),Z5071,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1535 32),(R Z6180 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2307,(R Z6912 u74 74),Z2307,Z2307⟩,⟨Z3375,Z7390,Z3375,Z3375⟩⟩,⟨⟨Z748,Z5262,Z748,Z748⟩,⟨Z1751,Z6376,Z1751,Z1751⟩,⟨(R u112 Z2435 112),(R Z7052 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3579,(R Z7514 u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3876,(R Z7704 u89 89),(R u65 Z221 65)⟩,⟨(R u85 Z1128 85),Z5788,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1990,(R (R Z6702 u58 58) u122 122),Z1990,Z1990⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7189 u74 74),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z372,Z4927,Z372,Z372⟩,⟨Z1403,Z6044,Z1403,Z1403⟩,⟨(R (R Z2188 u74 74) u122 122),Z6816,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3167,Z7302,Z3167,Z3167⟩⟩,⟨⟨Z622,Z5126,Z622,Z622⟩,⟨(R u32 Z1581 32),(R Z6230 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2333,Z6958,Z2333,Z2333⟩,⟨Z3427,Z7415,Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5312,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6432,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2477 112),Z7075,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3651,Z7537,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4512,Z7734,(R (R Z269 u2 2) u5 5)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5860,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z2021,Z6738,Z2021,Z2021⟩,⟨Z3006,(R Z7214 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z475,Z4992,Z475,Z475⟩,⟨(R u96 Z1440 96),(R (R Z6092 u58 58) u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2230,Z6848,Z2230,Z2230⟩,⟨(R u119 Z3252 119),Z7324,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z660,Z5160,Z660,Z660⟩,⟨(R u32 Z1636 32),Z6274,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),Z6992,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3455,Z7446,Z3455,Z3455⟩⟩,⟨⟨(R Z934 u81 81),Z5508,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u116 Z1854 116),(R (R (R Z6524 u58 58) u89 89) u122 122),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2554 113),Z7098,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3697,Z7566,Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35696 ok35696)
