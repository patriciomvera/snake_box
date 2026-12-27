import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s36978 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3277139) (lf 1138821) (lf 1138821)) (node (lf 103365704188044) (lf 8043618180232095678508) (lf 103365704188044) (lf 103365704188044)) (node (lf 7449731147) (lf 882795697723179044) (lf 7449731147) (lf 7449731147)) (node (lf 131407143362735) (lf 9003083054849314373668) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 13892837515) (lf 3342715) (lf 13892837515) (lf 13892837515)) (node (lf 1515703) (lf 9372062977818008420398) (lf 1515703) (lf 1515703)) (node (lf 16443482325) (lf 1157560360539963508) (lf 16443482325) (lf 16443482325)) (node (lf 69826975260759) (lf 8781695129655400267858) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 50031738740763) (lf 6641539521041959993372) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 9298140907827865796680) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 9224443968341068857352) (lf 6241869901) (lf 6241869901)) (lf 68727732084797)) (node (node (lf 30239724216359) (lf 9150566932148176764958) (lf 30239724216359) (lf 30239724216359)) (node (lf 21878194248) (lf 747672313591545864) (lf 21878194248) (lf 21878194248)) (node (lf 15638241445) (lf 7748380193164053757978) (lf 15638241445) (lf 15638241445)) (lf 3473693))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719401) (lf 9150512896649229615148) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 909818394999078950) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074417) (lf 9076707902657212792870) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940553) (lf 981891931754414110) (lf 14026940553) (lf 14026940553)) (node (lf 8120639541) (lf 9150485880549023481910) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 6125012661583527231496) (lf 8120901717) (lf 8120901717)) (lf 1117028512710705334)) (node (node (lf 10478164998020239958028) (lf 6862972507520915324956) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819226783) (lf 9298140910026889052236) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 7748371178268217606156) (lf 14832738461) (lf 14832738461)) (lf 115457138711701987074490430)) (node (node (lf 22542605918217) (lf 9150368779262130241576) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 747686058225090572) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 9002920919765170602010) (lf 66527500509225) (lf 66527500509225)) (lf 3424553))) (node (node (node (lf 1155211) (lf 3309933) (lf 1155211) (lf 1155211)) (node (lf 16174686353) (lf 9298276000423524368428) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 945863684692525124) (lf 6107603027) (lf 6107603027)) (node (lf 68727329415253) (lf 7748542345840383574084) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 98966516727940) (lf 9371648630159615164432) (lf 98966516727940) (lf 98966516727940)) (node (lf 67624059232283) (lf 9298077849736501100602) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978123) (lf 9076536749378697986056) (lf 67626206978123) (lf 67626206978123)) (lf 9445854497302006923448)) (node (node (lf 1826975) (lf 9150566931048665137180) (lf 1826975) (lf 1826975)) (node (lf 1515697) (lf 9298239993616737894484) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 8781532961585907662860) (lf 17114587351) (lf 17114587351)) (lf 3187075)) (node (node (lf 128104447402121) (lf 8043681228427855724584) (lf 128104447402121) (lf 128104447402121)) (node (lf 129207314784459) (lf 747682203089248282) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150666052578913616040) (lf 9224470999834437779482) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391803))) (node (node (node (lf 112711552835723) (lf 3162487) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443187381) (lf 8855355985369596788782) (lf 16443187381) (lf 16443187381)) (node (lf 64327403610181) (lf 1157562556744679498) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461493) (lf 9224444001326417690692) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330573028833030774792) (lf 9298239956233342550032) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107771) (lf 9372062984415078187066) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 9224254817156718952456) (lf 122610245066955) (lf 122610245066955)) (lf 13946306040905085960250)) (node (node (lf 160532187676709) (lf 7600842271570151194654) (lf 160532187676709) (lf 160532187676709)) (node (lf 117111747322053) (lf 9372081032898448162936) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777873) (lf 9003083041655174840332) (lf 1777873) (lf 1777873)) (lf 3293453)) (node (node (lf 19998818348) (lf 9150566937645734903848) (lf 19998818348) (lf 19998818348)) (node (lf 5167947789) (lf 1157552657918656538) (lf 5167947789) (lf 5167947789)) (node (lf 62129856700463) (lf 9224254832549881741348) (lf 62129856700463) (lf 62129856700463)) (lf 3293509)))) (node (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 8043681230626878980140) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 945846090358997028) (lf 16040730831) (lf 16040730831)) (node (lf 8855513644349823500462) (lf 9224471005331995918372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 113260302041226) (lf 3441021) (lf 113260302041226) (lf 113260302041226)) (node (lf 1564855) (lf 7527172400960118521908) (lf 1564855) (lf 1564855)) (node (lf 7986683991) (lf 1157562559697469558) (lf 7986683991) (lf 7986683991)) (node (lf 13798732086666477846614) (lf 9003083080138081812562) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 120407060603019) (lf 7822131141761518780444) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228309023) (lf 9298276015816687157320) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 6051225687487578062860) (lf 8389369941) (lf 8389369941)) (lf 8389566525)) (node (node (lf 161631833489447) (lf 9298239963929923944478) (lf 161631833489447) (lf 161631833489447)) (node (lf 5973286981) (lf 945830694041690120) (lf 5973286981) (lf 5973286981)) (node (lf 1099005867796758692) (lf 9076545766473557393434) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3408159))) (node (node (node (lf 1188989886728962057) (lf 3195235) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288670225) (lf 8043744281021662281772) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 1044926383820439590) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464106941382832) (lf 9002956955159259398182) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7674638256168252833928) (lf 918841537910636588) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639157) (lf 9371900852629469298742) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 8559982879317617229832) (lf 8120901657) (lf 8120901657)) (lf 66528440393817)) (node (node (lf 103914386186381) (lf 7600896313666168111132) (lf 103914386186381) (lf 103914386186381)) (node (lf 1056831) (lf 9298276018015710412876) (lf 1056831) (lf 1056831)) (node (lf 8523604059) (lf 9224110704167666089996) (lf 8523604059) (lf 8523604059)) (lf 9445881521099733975230)) (node (node (lf 57728185999397) (lf 9150404808059149271080) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044949476249731208) (lf 1157536164304470028) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621361843598065704) (lf 8781596019677272358938) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195179))) (node (node (node (lf 1663115) (lf 3244399) (lf 1663115) (lf 1663115)) (node (lf 12483739828) (lf 7600878309163263246382) (lf 12483739828) (lf 12483739828)) (node (lf 7718232147) (lf 1157555959272161348) (lf 7718232147) (lf 7718232147)) (node (lf 68727597867061) (lf 9224281871739832057924) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 116560313417860) (lf 8043492064049366286352) (lf 116560313417860) (lf 116560313417860)) (node (lf 11585104751533025091610) (lf 9371873833230728282170) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626341195851) (lf 7748380183268449107976) (lf 67626341195851) (lf 67626341195851)) (lf 69827377979483)) (node (node (lf 270361) (lf 9298239962830412316700) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 9298140915524447191126) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 7748542315054057996300) (lf 17114587295) (lf 17114587295)) (lf 3350935)) (node (node (lf 128105521160357) (lf 9371846801737359360040) (lf 128105521160357) (lf 128105521160357)) (node (lf 129207314768011) (lf 882790198017556506) (lf 129207314768011) (lf 129207314768011)) (node (lf 137454927306954) (lf 7748380198661611896868) (lf 137454927306954) (lf 137454927306954)) (lf 3350935))) (node (node (node (lf 112711552868493) (lf 3375481) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482917) (lf 9150512897748741242926) (lf 1482917) (lf 1482917)) (node (lf 119311307530437) (lf 1157555960211685458) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982748852) (lf 8560235117180634153034) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1777817) (lf 8043483061248158040088) (lf 1777817) (lf 1777817)) (node (lf 4094009373) (lf 9150503904843137646664) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855819) (lf 9002920909869565952008) (lf 138003407855819) (lf 138003407855819)) (lf 139105067163835)) (node (node (lf 99517145063557) (lf 7527109338470707314718) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377247941) (lf 141303216980001) (lf 125908377247941) (lf 125908377247941)) (node (lf 1712289) (lf 9224479999337111142412) (lf 1712289) (lf 1712289)) (lf 3440913)) (node (node (lf 401453) (lf 9372026945722454507560) (lf 401453) (lf 401453)) (node (lf 112713566560397) (lf 1098966830100152346) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648379043718479918) (lf 9002920925262728740900) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3227975)))) (node (node (node (node (lf 1155205) (lf 3391835) (lf 1155205) (lf 1155205)) (node (lf 11879702695) (lf 7600977387255553949740) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 1071946879925600292) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 8560172046994641551398) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 2023607) (lf 8855364995867386429492) (lf 2023607) (lf 2023607)) (node (lf 14564384979) (lf 7231754255613330292744) (lf 14564384979) (lf 14564384979)) (node (lf 140204444672215) (lf 9224480037820018114642) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981871590655615114) (lf 9297870667660967264284) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8523341855) (lf 9150512914241415659596) (lf 8523341855) (lf 8523341855)) (node (lf 14832853205) (lf 7748326142271943819276) (lf 14832853205) (lf 14832853205)) (lf 1153060609204125884)) (node (node (lf 127005875364007) (lf 6420241649148895789096) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159881) (lf 1098953083653988360) (lf 7047159881) (lf 7047159881)) (node (lf 16577847527) (lf 8560172040397571784730) (lf 16577847527) (lf 16577847527)) (lf 3309861))) (node (node (node (lf 110512261111941) (lf 3342691) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702697) (lf 9371909854331165917228) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 1157555957258895398) (lf 16174948553) (lf 16174948553)) (node (lf 7852679251) (lf 9003056034351061729318) (lf 7852679251) (lf 7852679251))) (node (node (lf 12147990681) (lf 981896882039767116) (lf 12147990681) (lf 12147990681)) (node (lf 12416622761) (lf 9372062982216054931510) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 9224065665972369047560) (lf 14564384921) (lf 14564384921)) (lf 66528306077753)) (node (node (lf 52231030431771) (lf 9297996768450533867548) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 9371927887421373104206) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 8560036924712169029644) (lf 8523604047) (lf 8523604047)) (lf 1056895)) (node (node (lf 97318121824421) (lf 8855274917277769089064) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 1157552656979132428) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 8781695098869074690074) (lf 136905372803273) (lf 136905372803273)) (lf 3326251))) (node (node (node (lf 42333143965709) (lf 3375473) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 8855274920576303972398) (lf 1482805) (lf 1482805)) (node (lf 981902380739748034) (lf 1157562556342026308) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 13724936103172250681396) (lf 9076743947946906239044) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14429905055) (lf 6862963493724590800912) (lf 14429905055) (lf 14429905055)) (node (lf 12819325083) (lf 8855419042361449857082) (lf 12819325083) (lf 12819325083)) (node (lf 67626072694811) (lf 9076545756577952743432) (lf 67626072694811) (lf 67626072694811)) (lf 68727731871803)) (node (node (lf 1319065) (lf 6862963501421172195358) (lf 1319065) (lf 1319065)) (node (lf 1663171) (lf 9150666044325327929434) (lf 1663171) (lf 1663171)) (node (lf 1827037) (lf 8560235083095773691916) (lf 1827037) (lf 1827037)) (lf 3514795)) (node (node (lf 6789194545579406164104) (lf 9371864816135868874792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634058123378647646346) (lf 909811795781828634) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389238829) (lf 9076545771971115532324) (lf 8389238829) (lf 8389238829)) (lf 3473729))) (node (node (node (lf 7526974222789667537028) (lf 3473785) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025317) (lf 9150539919346505515054) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206611) (lf 1157562557281550418) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040562678857908) (lf 9224317903835385970762) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2080612379) (lf 6862963498122637312024) (lf 2080612379) (lf 2080612379)) (node (lf 12685107373) (lf 9371873840927309676616) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675210) (lf 9002956938666584981512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 138004481663163)) (node (node (lf 125905692565637) (lf 9150422816960100646942) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167502018) (lf 725156514947497992) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 7748371185964799000602) (lf 1925349) (lf 1925349)) (lf 3358995)) (node (node (lf 368653) (lf 7600842279266732589100) (lf 368653) (lf 368653)) (node (lf 8117504253868195217548) (lf 1107970179386490906) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735759) (lf 8781596025174830497828) (lf 140203907735759) (lf 140203907735759)) (lf 3457353)))) (node (node (node (node (lf 1613957) (lf 3375457) (lf 1613957) (lf 1613957)) (node (lf 16040452263) (lf 9150503889449974857772) (lf 16040452263) (lf 16040452263)) (node (lf 5436465169) (lf 1125990077601628196) (lf 5436465169) (lf 5436465169)) (node (lf 62129856913489) (lf 9224254833649393369126) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731940489) (lf 878288799225069596) (lf 9731940489) (lf 9731940489)) (node (lf 3825655833) (lf 9298239976024551850036) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568621101266) (lf 8781280757807751200776) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 140204310192311)) (node (node (lf 1286173) (lf 8043555121041219354652) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 9371900864724097204300) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 9076491715581447454732) (lf 14832804045) (lf 14832804045)) (lf 69826975227967)) (node (node (lf 126456052433063) (lf 9150359772062875484200) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107132035269) (lf 725164211797442572) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 9224254827052323602458) (lf 1908841) (lf 1908841)) (lf 3227943))) (node (node (node (lf 900803498022609028) (lf 3342697) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879686289) (lf 9371927868729675431980) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 1157560355305472038) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 9076870032243798425638) (lf 2007157) (lf 2007157))) (node (node (lf 12147990661) (lf 5829873768000938803216) (lf 12147990661) (lf 12147990661)) (node (lf 16711622825) (lf 9150485882748046737466) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 7748371176069194350600) (lf 16711885001) (lf 16711885001)) (lf 136905775554793)) (node (node (lf 1288081174635479071) (lf 8043708243428550230044) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1548473) (lf 9372062995410194464846) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 9224119711366920847372) (lf 14967070927) (lf 14967070927)) (lf 2105599)) (node (node (lf 97318121824393) (lf 7527172394363048755240) (lf 97318121824393) (lf 97318121824393)) (node (lf 181425459003467) (lf 1157560353560641548) (lf 181425459003467) (lf 181425459003467)) (node (lf 9150666052579048063144) (lf 9003083049351756234778) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424565))) (node (node (node (lf 1207006484530069517) (lf 3539313) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1387172460931514421) (lf 7600959373956556062766) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1744981) (lf 1157552661139882058) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 9076843027138708570180) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14362787992) (lf 9371720687753653223440) (lf 14362787992) (lf 14362787992)) (node (lf 1126004373065261210) (lf 9150666026733141884986) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 121510733439179) (lf 8560172030501967134728) (lf 121510733439179) (lf 121510733439179)) (lf 67627683373115)) (node (node (lf 1315079681447624741) (lf 9150359766565317345310) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1459212463857270853) (lf 9372063002007264231514) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810649) (lf 9224317869750525509644) (lf 1810649) (lf 1810649)) (lf 3211529)) (node (node (lf 8560118009301034123400) (lf 8043744278822639026216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5167996997) (lf 945840592800858138) (lf 5167996997) (lf 5167996997)) (node (lf 200119438377004) (lf 8560172045895129923620) (lf 200119438377004) (lf 200119438377004)) (lf 3178821))) (node (node (node (lf 7527046286980976582788) (lf 3219847) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424767508519) (lf 9371927869829187059758) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416787) (lf 1157562558757945448) (lf 16443416787) (lf 16443416787)) (node (lf 66528440377399) (lf 9224416983027188301898) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 6107144219) (lf 8043618169236979400728) (lf 6107144219) (lf 6107144219)) (node (lf 12685058205) (lf 9298113886230101524552) (lf 12685058205) (lf 12685058205)) (node (lf 9224362949183415074970) (lf 9003056017858387312648) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1135045110511911098)) (node (node (lf 1026915284316102788) (lf 8043708244528061857822) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412670172895966150788) (lf 1157509775756574728) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 9076536759274302636058) (lf 1925315) (lf 1925315)) (lf 3522841)) (node (node (lf 846773498580074636) (lf 7527091331768779194412) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989720716) (lf 1125984577896005658) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203773485231) (lf 8781695104366632828964) (lf 140203773485231) (lf 140203773485231)) (lf 3244363))))) (node (node (node (node (node (lf 1597573) (lf 3293523) (lf 1597573) (lf 1597573)) (node (lf 846773498580074636) (lf 9297996777246626889772) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12322920488879407095882) (lf 1157532867380150308) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 140203773255855) (lf 9076870031144286797860) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 13892968587) (lf 3375485) (lf 13892968587) (lf 13892968587)) (node (lf 16577405111) (lf 9372080992216517935150) (lf 16577405111) (lf 16577405111)) (node (lf 16443416773) (lf 1126034055449444385) (lf 16443416773) (lf 16443416773)) (node (lf 69826975260727) (lf 9003056058540317540434) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6107389979) (lf 6862900449926877265948) (lf 6107389979) (lf 6107389979)) (node (lf 4228341791) (lf 9371927884122838220872) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 9076897037348888281096) (lf 8389369947) (lf 8389369947)) (lf 8389615709)) (node (node (lf 1324087980348211239) (lf 9298140884738121613342) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 21878194254) (lf 1157516372826439688) (lf 21878194254) (lf 21878194254)) (node (lf 16443547845) (lf 8560036932408750424090) (lf 16443547845) (lf 16443547845)) (lf 3490077))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719377) (lf 9298086849239174463532) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 1157536166049300518) (lf 14027448525) (lf 14027448525)) (node (lf 132507191877809) (lf 9224281855247157641254) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 1080971123556745246) (lf 14027202705) (lf 14027202705)) (node (lf 3825541145) (lf 9298059833138968330294) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 7231817306008113594376) (lf 5973385241) (lf 5973385241)) (lf 1144050110474928310)) (node (node (lf 10537361549) (lf 8855220867485170778140) (lf 10537361549) (lf 10537361549)) (node (lf 17114325167) (lf 9150666036628746534988) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 8560027917512914272268) (lf 16980353181) (lf 16980353181)) (lf 140204578889967)) (node (node (lf 57727112241189) (lf 9297942731852075089960) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 1157516373094875148) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361844068098120) (lf 9076707896060143026202) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3457321))) (node (node (node (lf 10403029131) (lf 3342701) (lf 10403029131) (lf 10403029131)) (node (lf 8855234388183685070992) (lf 9372062976718496792620) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7718215763) (lf 945863682545041476) (lf 7718215763) (lf 7718215763)) (node (lf 68727329415221) (lf 8560199085085080240196) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 116558702772356) (lf 6346391609265000529936) (lf 116558702772356) (lf 116558702772356)) (node (lf 8254906427) (lf 8043708259921224646714) (lf 8254906427) (lf 8254906427)) (node (lf 51133398212635) (lf 9224110701968642834440) (lf 51133398212635) (lf 51133398212635)) (lf 9445854496202495295672)) (node (node (lf 1318945) (lf 9298140883638609985564) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 9372026969911710318676) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 9002893890470824935436) (lf 14967038111) (lf 14967038111)) (lf 3219847)) (node (node (lf 97318121808009) (lf 8855337967672552390696) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410282221707) (lf 1157516374034399258) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846282987) (lf 9224480007033692536858) (lf 16846282987) (lf 16846282987)) (lf 3440955))) (node (node (node (lf 86321394720901) (lf 3211639) (lf 86321394720901) (lf 86321394720901)) (node (lf 12685058213) (lf 9298077843139431333934) (lf 12685058213) (lf 12685058213)) (node (lf 64327672045637) (lf 1157552661676752978) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664330421) (lf 9076897070334237114436) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10330573028833030774792) (lf 9372026932528314974224) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094074925) (lf 7600977402648716738632) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 7748542312855034740744) (lf 138003676356819) (lf 138003676356819)) (lf 140204713140459)) (node (node (lf 1315079681447624741) (lf 8043564129339985739806) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125907840344261) (lf 88521021857818) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105561) (lf 9224443970540092112908) (lf 2105561) (lf 2105561)) (lf 3326221)) (node (node (lf 19998916652) (lf 9298140890235679752232) (lf 19998916652) (lf 19998916652)) (node (lf 114912724082885) (lf 1071941381091762202) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438094895) (lf 7748542328248197529636) (lf 69826438094895) (lf 69826438094895)) (lf 3342661)))) (node (node (node (node (lf 1122437) (lf 3539285) (lf 1122437) (lf 1122437)) (node (lf 7449468967) (lf 8855337969871575646252) (lf 7449468967) (lf 7449468967)) (node (lf 131406606491851) (lf 1157540563961659428) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762365821102) (lf 9224480012531250675748) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 113261375783050) (lf 3506557) (lf 113261375783050) (lf 113261375783050)) (node (lf 16577454263) (lf 8855355988668131672116) (lf 16577454263) (lf 16577454263)) (node (lf 7986667603) (lf 5682227753418909384712) (lf 7986667603) (lf 7986667603)) (node (lf 13798732086666477846582) (lf 9224444009022999085138) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 120409073885339) (lf 8043492070646436053020) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341879) (lf 9372062992111659581512) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 6125012663782550487052) (lf 6241820701) (lf 6241820701)) (lf 114852675792889672658288700)) (node (node (lf 161631833538599) (lf 9372026940224896368670) (lf 161631833538599) (lf 161631833538599)) (node (lf 7047028805) (lf 945830697196208136) (lf 7047028805) (lf 7047028805)) (node (lf 16040927463) (lf 9224119719063502241818) (lf 16040927463) (lf 16040927463)) (lf 3178789))) (node (node (node (lf 84122371432581) (lf 3228003) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583703081) (lf 8855401020266358947884) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 1157552658723962918) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011328954544) (lf 9076743931454231822374) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 679963) (lf 1144021519950659638) (lf 679963) (lf 679963)) (node (lf 12416639145) (lf 9150666024534118629430) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 8781343808202534502408) (lf 14564384981) (lf 14564384981)) (lf 66528440295513)) (node (node (lf 121506572230797) (lf 8043618171436002656284) (lf 121506572230797) (lf 121506572230797)) (node (lf 466993) (lf 9372062994310682837068) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 7231871351402665394188) (lf 6376087583) (lf 6376087583)) (lf 9445881521099197104318)) (node (node (lf 57727112224777) (lf 9371765736944066543656) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296242312) (lf 945844441829752844) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136904835915977) (lf 9002956948562189631514) (lf 136904835915977) (lf 136904835915977)) (lf 3244331))) (node (node (node (lf 13624369291) (lf 3285391) (lf 13624369291) (lf 13624369291)) (node (lf 1491124) (lf 7600896323561772761134) (lf 1491124) (lf 1491124)) (node (lf 7718264915) (lf 1098986072023400516) (lf 7718264915) (lf 7718264915)) (node (lf 66528305913909) (lf 8560235113882099269700) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282224793) (lf 8855148803294062952464) (lf 12282224793) (lf 12282224793)) (node (lf 12685107355) (lf 8043735281518988918842) (lf 12685107355) (lf 12685107355)) (node (lf 67626341195803) (lf 8560036922513145774088) (lf 67626341195803) (lf 67626341195803)) (lf 69827377979451)) (node (node (lf 270353) (lf 9372026939125384740892) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 9150666042126304673878) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 8560199054298754662412) (lf 778329) (lf 778329)) (lf 3416479)) (node (node (lf 128104447385737) (lf 8855355982071061905448) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634058124478226456770) (lf 1157532866709061658) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8389533773) (lf 8560036937906308562980) (lf 8389533773) (lf 8389533773)) (lf 3375425))) (node (node (node (lf 112711552835717) (lf 3408249) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443154597) (lf 9298086850338686091310) (lf 16443154597) (lf 16443154597)) (node (lf 134704738771155) (lf 1157559258746617938) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135043461982617780) (lf 8781596046065551425610) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 12416393353) (lf 6862900447727854010392) (lf 12416393353) (lf 12416393353)) (node (lf 8389107757) (lf 9298077857433082495048) (lf 8389107757) (lf 8389107757)) (node (lf 120410684874907) (lf 9076707886164538376200) (lf 120410684874907) (lf 120410684874907)) (lf 139105067032763)) (node (node (lf 125906229469349) (lf 7600896314765679738910) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289221) (lf 141303753916449) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445732885817342951584) (lf 6125057707475405668378) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457297)) (node (node (lf 3020201997) (lf 9298275998224501112872) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849485) (lf 1157559254988521498) (lf 121509793849485) (lf 121509793849485)) (node (lf 1648386740299874350) (lf 9076707901557701165092) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3260743)))) (node (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221927) (lf 7896125292435443646508) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065200842) (lf 1157555957124677668) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7584211049) (lf 8781532975879558823974) (lf 7584211049) (lf 7584211049))) (node (node (lf 10035389090458612408332) (lf 3473791) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16577454263) (lf 8043744285419708792884) (lf 16577454263) (lf 16577454263)) (node (lf 135804653068499) (lf 7453115184498247565320) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672183) (lf 9076897090125446414440) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 981886983952629915) (lf 9371657643955939688476) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 9298086866831360507980) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 8559982881516640485388) (lf 14832853197) (lf 14832853197)) (lf 2089087)) (node (node (lf 100067236446375) (lf 7822194198753371848744) (lf 100067236446375) (lf 100067236446375)) (node (lf 7047028745) (lf 1157559253780561928) (lf 7047028745) (lf 7047028745)) (node (lf 16040911015) (lf 8781532969282489057306) (lf 16040911015) (lf 16040911015)) (lf 3326245))) (node (node (node (lf 110512261177481) (lf 3178857) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702673) (lf 8855419034664868462636) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 1098969579348983846) (lf 14027399313) (lf 14027399313)) (node (lf 8255365235) (lf 9076843010646034153510) (lf 8255365235) (lf 8255365235))) (node (node (lf 12147957893) (lf 1135039060579942512) (lf 12147957893) (lf 12147957893)) (node (lf 12416622745) (lf 9372080996614564446262) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 6125057697579801018376) (lf 14564368585) (lf 14564368585)) (lf 113643749955258445950812216)) (node (node (lf 1288081172622204954) (lf 9371783744745506291740) (lf 1288081172622204954) (lf 1288081172622204954)) (node (lf 1564849) (lf 9150666037728258162766) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 8781397853597086302220) (lf 6375989279) (lf 6375989279)) (lf 1056893)) (node (node (lf 101716168335525) (lf 9150422822457658785832) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 1157555955514064908) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803241) (lf 9003056027753991962650) (lf 136905372803241) (lf 136905372803241)) (lf 3359023))) (node (node (node (lf 42334217707533) (lf 3457393) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 9150422825756193669166) (lf 64325255864357) (lf 64325255864357)) (node (lf 117661972979906) (lf 945866977925742625) (lf 117661972979906) (lf 117661972979906)) (node (lf 13724918087124272185396) (lf 9224317900536851087428) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 12215107736) (lf 7527046280379342618640) (lf 12215107736) (lf 12215107736)) (node (lf 16845889723) (lf 9150566947541339553850) (lf 16845889723) (lf 16845889723)) (node (lf 67626072629275) (lf 9224119709167897591816) (lf 67626072629275) (lf 67626072629275)) (lf 69827243696219)) (node (node (lf 1319057) (lf 7379472335485979164702) (lf 1319057) (lf 1319057)) (node (lf 1728707) (lf 9298239996915272777818) (lf 1728707) (lf 1728707)) (node (lf 1827025) (lf 8781596011980690964492) (lf 1827025) (lf 1827025)) (lf 3547567)) (node (node (lf 8560118009301034123428) (lf 8855364989270316662824) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634058124478159274122) (lf 1157536165243994138) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 200119438671948) (lf 9224119724561060380708) (lf 200119438671948) (lf 200119438671948)) (lf 3506497))) (node (node (node (lf 7527046280383705464964) (lf 3506553) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685058213) (lf 9298113871936450363438) (lf 12685058213) (lf 12685058213)) (node (lf 14832804051) (lf 1157555961688080488) (lf 14832804051) (lf 14832804051)) (node (lf 2023543) (lf 8781695125257353756746) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 7527046284777389129752) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 7896161336625625464904) (lf 12685107357) (lf 12685107357)) (node (lf 8191345281055680184474) (lf 9076743914961557405704) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1144052860663447770)) (node (node (lf 125906229436549) (lf 9297996769550045495326) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 1157502079175065608) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 8560027925209495666714) (lf 1876163) (lf 1876163)) (lf 3408153)) (node (node (lf 3020201997) (lf 8855220876281263800364) (lf 3020201997) (lf 3020201997)) (node (lf 936861435992506508) (lf 1157560354500165658) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735727) (lf 9002956954059747770404) (lf 140203907735727) (lf 140203907735727)) (lf 3539273)))) (node (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 9298077842039919706156) (lf 16040583343) (lf 16040583343)) (node (lf 5436448841) (lf 1157562554194542628) (lf 5436448841) (lf 5436448841)) (node (lf 7584161841) (lf 7748542329347709157414) (lf 7584161841) (lf 7584161841))) (node (node (lf 11879456909) (lf 878304192522305566) (lf 11879456909) (lf 11879456909)) (node (lf 8120639543) (lf 9372026952319524274228) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 9002641686692668473352) (lf 5973401685) (lf 5973401685)) (lf 1144050661371723990)) (node (node (lf 33537051025421) (lf 9297933718055750565916) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292335) (lf 8855401037858544992332) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 6125057699778824273932) (lf 16980353237) (lf 16980353237)) (lf 115457138711704186634747998)) (node (node (lf 1384489) (lf 9297933724652820332584) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 1157509776025010188) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 7748542322750639390746) (lf 66528037642313) (lf 66528037642313)) (lf 3260711))) (node (node (node (lf 900812294115631236) (lf 3178861) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16174686381) (lf 9150666019036560490540) (lf 16174686381) (lf 16174686381)) (node (lf 63227757764691) (lf 1157562554328760358) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867123) (lf 9076897053841562697766) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295474309) (lf 6346382602065745772560) (lf 14295474309) (lf 14295474309)) (node (lf 16711622809) (lf 9298059835337991585850) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 8560027915313891016712) (lf 16711884953) (lf 16711884953)) (lf 9445854497302812360920)) (node (node (lf 1302683) (lf 8043744272225569259548) (lf 1302683) (lf 1302683)) (node (lf 1548465) (lf 9372081009808703979598) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 7453367388276404027404) (lf 17114587355) (lf 17114587355)) (lf 2105597)) (node (node (lf 128104984289447) (lf 7600959370658021179432) (lf 128104984289447) (lf 128104984289447)) (node (lf 181425459019851) (lf 1157562552583929868) (lf 181425459019851) (lf 181425459019851)) (node (lf 8855486620552901755048) (lf 9076870025646728658970) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522869))) (node (node (node (lf 1207006484530167821) (lf 3178869) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11363716799950966136868) (lf 8855337970971087274030) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48933972369477) (lf 1157555959674814538) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641205941) (lf 9224416979728653418564) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14362787998) (lf 9371765723749927010320) (lf 14362787998) (lf 14362787998)) (node (lf 4094124085) (lf 9298239979323086733370) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139091) (lf 8781532959386884407304) (lf 138003542139091) (lf 138003542139091)) (lf 13946306041455445950554)) (node (node (lf 1315079681447624741) (lf 9297933719155262193694) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178125984563269) (lf 9298276037806919712880) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810641) (lf 9003056020057410568204) (lf 1810641) (lf 1810641)) (lf 3293449)) (node (node (lf 8560118009301034107016) (lf 8855401018067335692328) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 42336231399437) (lf 1157540563290570778) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8781532974780047196196) (lf 1957999) (lf 1957999)) (lf 3195205))) (node (node (node (lf 10671497355) (lf 3244411) (lf 10671497355) (lf 10671497355)) (node (lf 65425170161703) (lf 9150666020136072118318) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368581) (lf 1157559260625666158) (lf 14564368581) (lf 14564368581)) (node (lf 69827109511255) (lf 9076897073632771997770) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50031738724379) (lf 8855419023669752184856) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 8855401035659521736776) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956382669815962) (lf 9076842994153359736840) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1144052309766652090)) (node (node (lf 1026919682362613892) (lf 8855364983772758523934) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5839118409) (lf 1157515273314795528) (lf 5839118409) (lf 5839118409)) (node (lf 128658297356482) (lf 9224110711864247484442) (lf 128658297356482) (lf 128658297356482)) (lf 3375389)) (node (node (lf 103365905588388) (lf 9371765739143089799212) (lf 103365905588388) (lf 103365905588388)) (node (lf 1695823) (lf 1157562553523453978) (lf 1695823) (lf 1695823)) (node (lf 131407411798191) (lf 9003056033251550101540) (lf 131407411798191) (lf 131407411798191)) (lf 3293515))))) (node (node (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 7527172396562072010796) (lf 1433647) (lf 1433647)) (node (lf 131405666967755) (lf 1157536165915082788) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372026984762366017742) (lf 9224443983734231646244) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13892968607) (lf 3391869) (lf 13892968607) (lf 13892968607)) (node (lf 12416639143) (lf 9371765743541136310324) (lf 12416639143) (lf 12416639143)) (node (lf 9003002018649834406084) (lf 1126034055919255668) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 65428660084791) (lf 9076843034835289964626) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 102815008792731) (lf 7526983236581629083676) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 9298239987019668127816) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 9224470989938833129480) (lf 6241869853) (lf 6241869853)) (lf 8389615677)) (node (node (lf 1324087980348211239) (lf 9371927861033094037534) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1646665) (lf 1157532865501102088) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 8781397861293667696666) (lf 16443547813) (lf 16443547813)) (lf 3522845))) (node (node (node (lf 1188989885655154697) (lf 3539297) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 7583703087) (lf 9371873825534146887724) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 945847192018108454) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731804368) (lf 8560235097389424853030) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 97316510998665) (lf 1135014319085289502) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 9371846809433940754486) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 7453178234893030866952) (lf 8120901705) (lf 8120901705)) (lf 2039929)) (node (node (lf 12684861595) (lf 9371729701549977747484) (lf 12684861595) (lf 12684861595)) (node (lf 17114325151) (lf 9298239989218691383372) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 8781388846397831544844) (lf 6376087639) (lf 6376087639)) (lf 140204578824383)) (node (node (lf 57727112241161) (lf 7379517376979811090472) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874766045380) (lf 882794047046451212) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1621361844068098088) (lf 9224281848650087874586) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3522857))) (node (node (node (lf 13624254603) (lf 3162479) (lf 13624254603) (lf 13624254603)) (node (lf 12550856885) (lf 9372080991117006307372) (lf 12550856885) (lf 12550856885)) (node (lf 63228026216531) (lf 1157540566109143108) (lf 63228026216531) (lf 63228026216531)) (node (lf 64329148440629) (lf 8781560013969997512772) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 116560313417880) (lf 6862900443329807499280) (lf 116560313417880) (lf 116560313417880)) (node (lf 67624193450011) (lf 8855364999165921312826) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626206978075) (lf 7231871349203642138632) (lf 67626206978075) (lf 67626206978075)) (lf 2056315)) (node (node (lf 270367) (lf 9371927859933582409756) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 9298276022413756923988) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 9076680866765797359628) (lf 17114587343) (lf 17114587343)) (lf 3252619)) (node (node (lf 128104984289445) (lf 9150485872852442087464) (lf 128104984289445) (lf 128104984289445)) (node (lf 129207314800843) (lf 882790193923629082) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 7231871364596804927524) (lf 16040943819) (lf 16040943819)) (lf 3473723))) (node (node (node (lf 112709673787525) (lf 3252619) (lf 112709673787525) (lf 112709673787525)) (node (lf 1548469) (lf 7896134300734210031662) (lf 1548469) (lf 1548469)) (node (lf 12544308438262711230546) (lf 1071972167417741345) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 134705544077493) (lf 9224471022924181962820) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1253513) (lf 5829873772398985314328) (lf 1253513) (lf 1253513)) (node (lf 4094074909) (lf 8043699260418551283784) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356811) (lf 8560199052099731406856) (lf 138003676356811) (lf 138003676356811)) (lf 140204713140443)) (node (node (lf 99517413531813) (lf 9297978755151535980574) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713432342661) (lf 141300398063649) (lf 112713432342661) (lf 112713432342661)) (node (lf 1777825) (lf 9076897039547911536652) (lf 1777825) (lf 1777825)) (lf 3375377)) (node (node (lf 19998916654) (lf 9371927866530652176424) (lf 19998916654) (lf 19998916654)) (node (lf 114912724082829) (lf 1071945232335880218) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740367253582) (lf 8560199067492894195748) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3162439)))) (node (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 9150485875051465343020) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 1157552658589745188) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762097385646) (lf 7453367402570055188518) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113261375897744) (lf 3359103) (lf 113261375897744) (lf 113261375897744)) (node (lf 1499303) (lf 9150503893848021368884) (lf 1499303) (lf 1499303)) (node (lf 12618104422856315822162) (lf 6051162634893771505672) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 13798705064518622036022) (lf 9076897078030818508882) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 120409073901723) (lf 8855148809891132719132) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 8043708269816829296716) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 7231817308207136849932) (lf 8389369933) (lf 8389369933)) (lf 1153060609606975676)) (node (node (lf 100617059377319) (lf 9298275992726942973982) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899512329) (lf 1157552656710696968) (lf 4899512329) (lf 4899512329)) (node (lf 16577798375) (lf 7453367395972985421850) (lf 16577798375) (lf 16577798375)) (lf 3195173))) (node (node (node (lf 92918464454789) (lf 3260771) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703057) (lf 9150548925446248644652) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 1071947978161569825) (lf 16174948557) (lf 16174948557)) (node (lf 7986913395) (lf 9224317884044176670758) (lf 7986913395) (lf 7986913395))) (node (node (lf 18388500506) (lf 981891933633462330) (lf 18388500506) (lf 18388500506)) (node (lf 12416639129) (lf 9298239977124063477814) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 9002704737087451774984) (lf 14564384969) (lf 14564384969)) (lf 66528440295481)) (node (node (lf 12684861581) (lf 8855274910680699322396) (lf 12684861581) (lf 12684861581)) (node (lf 96718788214909369626001440) (lf 9372081008709192351820) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 7453232280287582666764) (lf 6376054863) (lf 6376054863)) (lf 9445881518900173848766)) (node (node (lf 89464347826477860678582280) (lf 7379535391378320605224) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044953874766045320) (lf 1157540562351046668) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 132506789388457) (lf 9076743924857162055706) (lf 132506789388457) (lf 132506789388457)) (lf 3260715))) (node (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 1523892) (lf 7896044228741662457902) (lf 1523892) (lf 1523892)) (node (lf 12470512453668972429395) (lf 1157559257807093828) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727329169461) (lf 8781596042767016542276) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429708441) (lf 9297870661063897497616) (lf 14429708441) (lf 14429708441)) (node (lf 16845873339) (lf 8855392020763685584954) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694859) (lf 8781397851398063046664) (lf 67626072694859) (lf 67626072694859)) (lf 68727732068443)) (node (node (lf 1319071) (lf 6346436652957855711262) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 9372026971011221946454) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729121) (lf 9002920912068589207564) (lf 729121) (lf 729121)) (lf 3449251)) (node (node (lf 128104984289417) (lf 9150503887250951602216) (lf 128104984289417) (lf 128104984289417)) (node (lf 8043708269824413548682) (lf 909811792090505242) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389533741) (lf 8781397866791225835556) (lf 8389533741) (lf 8389533741)) (lf 3408193))) (node (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 2007221) (lf 9371873826633658515502) (lf 2007221) (lf 2007221)) (node (lf 14564368595) (lf 1108000964973576225) (lf 14564368595) (lf 14564368595)) (node (lf 1117027413064843444) (lf 9002956974950468698186) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 119309428007049) (lf 8043492068447412797464) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107741) (lf 8855365006862502707272) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855771) (lf 8560235080896750436360) (lf 138003407855771) (lf 138003407855771)) (lf 140204578791611)) (node (node (lf 125905424130181) (lf 8043618172535514284062) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907840311429) (lf 141304022384673) (lf 125907840311429) (lf 125907840311429)) (node (lf 2900082) (lf 7231862351899992031258) (lf 2900082) (lf 2900082)) (lf 3490065)) (node (node (lf 368677) (lf 9372062974519473537064) (lf 368677) (lf 368677)) (node (lf 114912724033677) (lf 1107970178647597082) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735787) (lf 9224281854147646013476) (lf 140203907735787) (lf 140203907735787)) (lf 3293511)))) (node (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 8043699245025388494892) (lf 16040468655) (lf 16040468655)) (node (lf 5436465229) (lf 1157559255659610148) (lf 5436465229) (lf 5436465229)) (node (lf 7584211025) (lf 9002893904764476096550) (lf 7584211025) (lf 7584211025))) (node (node (lf 10035389090458612408328) (lf 3506559) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 16577388711) (lf 8855419039062914973748) (lf 16577388711) (lf 16577388711)) (node (lf 14967038163) (lf 7748263089678137262088) (lf 14967038163) (lf 14967038163)) (node (lf 136905775440055) (lf 9224471042715391262824) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 981886983818403978) (lf 6346436651858344083484) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819325103) (lf 8855392030659290234956) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 8781343810401557757964) (lf 16980353243) (lf 16980353243)) (lf 69827243729007)) (node (node (lf 126455515512999) (lf 8043555127638289121320) (lf 126455515512999) (lf 126455515512999)) (node (lf 57729259970569) (lf 1157560353292206088) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 9002893898167406329882) (lf 16577781927) (lf 16577781927)) (lf 3162407))) (node (node (node (lf 110512261243017) (lf 3211625) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686383) (lf 9150566939844758159404) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 1157559255793827878) (lf 16174948497) (lf 16174948497)) (node (lf 7986896979) (lf 9224416963235979001894) (lf 7986896979) (lf 7986896979))) (node (node (lf 14295441541) (lf 1144046259834699888) (lf 14295441541) (lf 14295441541)) (node (lf 16711622837) (lf 7527172404258653405242) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 7231862342004387381256) (lf 16711885013) (lf 16711885013)) (lf 113643749955258445145505848)) (node (node (lf 10551960982613844549658) (lf 8043681221830785957916) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1564833) (lf 9298239990318203011150) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 9002758782482003574796) (lf 8523603999) (lf 8523603999)) (lf 1056889)) (node (node (lf 92919941079177) (lf 9297996775047603634216) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486237360290627659) (lf 1098955282677243916) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136904835670185) (lf 9076843004048964386842) (lf 136904835670185) (lf 136904835670185)) (lf 3457327))) (node (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524299813) (lf 9297996778346138517550) (lf 64325524299813) (lf 64325524299813)) (node (lf 119860996235458) (lf 945866981079924810) (lf 119860996235458) (lf 119860996235458)) (node (lf 13724936101522781667380) (lf 8781695121958818873412) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14362591384) (lf 8043555114444149587984) (lf 14362591384) (lf 14362591384)) (node (lf 138001528610971) (lf 9298140900131284402234) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357961242) (lf 7453367386077380771848) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 69827243696187)) (node (node (lf 1351717) (lf 7527046288075924013086) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9372026973210245202010) (lf 1613893) (lf 1613893)) (node (lf 2105567) (lf 9002956940865608237068) (lf 2105567) (lf 2105567)) (lf 3383707)) (node (node (lf 8560081976655523119240) (lf 9150512894450206359592) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 945840589646340122) (lf 1679437) (lf 1679437)) (node (lf 200119438671916) (lf 7453367401470543560740) (lf 200119438671916) (lf 200119438671916)) (lf 3522881))) (node (node (node (lf 7527046286980976582794) (lf 3539321) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16443154597) (lf 9150566940944269787182) (lf 16443154597) (lf 16443154597)) (node (lf 134704470319301) (lf 1157559260223012968) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511283) (lf 9003056054142271029322) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 50029859676187) (lf 8043555118842196099096) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 8855392028460266979400) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675162) (lf 9224317867551502254088) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1144052860663447738)) (node (node (lf 810742502202318980) (lf 9371783745845017919518) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8412634141899923931268) (lf 693629111620550664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 8781388854094412939290) (lf 1925351) (lf 1925351)) (lf 3424537)) (node (node (lf 97318390243469) (lf 9297942734051098345516) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 1125984577425514522) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507191861423) (lf 9076743930354720194596) (lf 132507191861423) (lf 132507191861423)) (lf 3162443)))) (node (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410598) (lf 9371864818334892130348) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7583965257) (lf 882796797234806822) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991730552880) (lf 8560199068592405823526) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14026940557) (lf 918841536971112478) (lf 14026940557) (lf 14026940557)) (node (lf 3825639465) (lf 8043618185729653817398) (lf 3825639465) (lf 3825639465)) (node (lf 8120901719) (lf 9224002615577585745928) (lf 8120901719) (lf 8120901719)) (lf 1144050661371723958)) (node (node (lf 10478164998020239958042) (lf 9371720694350722990108) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819292319) (lf 9150548943038434689100) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 7231862344203410636812) (lf 14832803997) (lf 14832803997)) (lf 115457138711704186634616894)) (node (node (lf 26940786663461) (lf 7379481348182792060968) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 738678858970333196) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 8560199061995336056858) (lf 66528037642281) (lf 66528037642281)) (lf 3309863))) (node (node (node (lf 900812294652502148) (lf 3195245) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879653521) (lf 9298239971626505338924) (lf 11879653521) (lf 11879653521)) (node (lf 5839167571) (lf 1157536168062566468) (lf 5839167571) (lf 5839167571)) (node (lf 66528306159701) (lf 9224471006431507546150) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14295670941) (lf 6862891436130552741904) (lf 14295670941) (lf 14295670941)) (node (lf 1531963) (lf 8043699252721969889338) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 8781388844198808289288) (lf 1794139) (lf 1794139)) (lf 9445854497302812360888)) (node (node (lf 14966579355) (lf 8855401011470265925660) (lf 14966579355) (lf 14966579355)) (node (lf 1548449) (lf 9298140914424935563348) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 7748515293456293724172) (lf 14967070879) (lf 14967070879)) (lf 2105593)) (node (node (lf 101716168335497) (lf 7822320299542938452008) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416455883) (lf 738678859909857306) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150634525732254580904) (lf 9224443978236673507354) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359031))) (node (node (node (lf 95118293049483) (lf 3277173) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416622757) (lf 9150485876150976970798) (lf 12416622757) (lf 12416622757)) (node (lf 51132995625029) (lf 1157559258209747018) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641074869) (lf 9003083072441500418116) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1253401) (lf 8043618164838932889616) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 9372026955618059157562) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 9002893888271801679880) (lf 138003542139083) (lf 138003542139083)) (lf 13946306041455445950522)) (node (node (lf 160531650773029) (lf 9371720695450234617886) (lf 160531650773029) (lf 160531650773029)) (node (lf 178126521434181) (lf 9372063014101892137072) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105565) (lf 9076842996352382992396) (lf 2105565) (lf 2105565)) (lf 3178765)) (node (node (lf 3959808045) (lf 9150548923247225389096) (lf 3959808045) (lf 3959808045)) (node (lf 6241755211) (lf 1044919782924886042) (lf 6241755211) (lf 6241755211)) (node (lf 69826572574799) (lf 9002893903664964468772) (lf 69826572574799) (lf 69826572574799)) (lf 3227973))) (node (node (node (lf 13892968593) (lf 3277179) (lf 13892968593) (lf 13892968593)) (node (lf 1396180759832100919) (lf 9298239972726016966702) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 16443449557) (lf 1157560360137310318) (lf 16443449557) (lf 16443449557)) (node (lf 69827109511223) (lf 9224471026222716846154) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3959676955) (lf 9372026936926361485336) (lf 3959676955) (lf 3959676955)) (node (lf 12684992669) (lf 9150548940839411433544) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 9224416946743304585224) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 1026919682631049348) (lf 9298086841542593069086) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 179226167328840) (lf 747672307484598280) (lf 179226167328840) (lf 179226167328840)) (node (lf 16443580645) (lf 7231871359099246788634) (lf 16443580645) (lf 16443580645)) (lf 3391773)) (node (node (lf 96768634421388) (lf 7379535393577343860780) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436465227) (lf 747687708901818404) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452495) (lf 9076843009546522525732) (lf 140203773452495) (lf 140203773452495)) (lf 3342667))))) (node (node (node (node (node (lf 13020250244) (lf 3424597) (lf 13020250244) (lf 13020250244)) (node (lf 3288719399) (lf 7896107278036934131756) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 945846087204503585) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762366017710) (lf 9076897052742051069988) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 95668115996810) (lf 3416479) (lf 95668115996810) (lf 95668115996810)) (node (lf 12819292327) (lf 8043618184630142189620) (lf 12819292327) (lf 12819292327)) (node (lf 1761367) (lf 1157562559563251828) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 9224416987425234813010) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 102814874558603) (lf 7600770212876601507868) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309039) (lf 9372026963314640552008) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 9224479997138087886856) (lf 6241820749) (lf 6241820749)) (lf 8389566557)) (node (node (lf 161631296618535) (lf 9150666011339979096094) (lf 161631296618535) (lf 161631296618535)) (node (lf 5436416069) (lf 1157536164036034568) (lf 5436416069) (lf 5436416069)) (node (lf 15369543845) (lf 9002758790178584969242) (lf 15369543845) (lf 15369543845)) (lf 3359007))) (node (node (node (lf 1188989886728896521) (lf 3162467) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3288702993) (lf 9298113870836938735660) (lf 3288702993) (lf 3288702993)) (node (lf 16174948559) (lf 1157540564095877158) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731607728) (lf 8781596026274342125606) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 114910844559497) (lf 900827139132686376) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639513) (lf 9371864823832450269238) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 7748326140072920563720) (lf 5973286937) (lf 5973286937)) (lf 66528440393833)) (node (node (lf 14832345243) (lf 9371765730346996776988) (lf 14832345243) (lf 14832345243)) (node (lf 516153) (lf 9372026965513663807564) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 9002749775282748817420) (lf 6376087631) (lf 6376087631)) (lf 9445881521099734106334)) (node (node (lf 57727649128485) (lf 8855256902879259574312) (lf 57727649128485) (lf 57727649128485)) (node (lf 972891882211803272) (lf 1157532865769537548) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1621357445551554600) (lf 8560235090792355086362) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3162411))) (node (node (node (lf 1269899) (lf 3211631) (lf 1269899) (lf 1269899)) (node (lf 12483739828) (lf 8043591159733843034158) (lf 12483739828) (lf 12483739828)) (node (lf 6107619411) (lf 1157552660737228868) (lf 6107619411) (lf 6107619411)) (node (lf 68727597867093) (lf 9076707919149887209540) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116560313385092) (lf 7600770206279531741200) (lf 116560313385092) (lf 116560313385092)) (node (lf 8254873627) (lf 9298086856935755857978) (lf 8254873627) (lf 8254873627)) (node (lf 52232909905995) (lf 7453232278088559411208) (lf 52232909905995) (lf 52232909905995)) (lf 69827377979507)) (node (node (lf 270365) (lf 9150666010240467468316) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 9150566962934502342742) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 9224254819355742208012) (lf 14966972575) (lf 14966972575)) (lf 3318163)) (node (node (lf 101716168319113) (lf 9298059825442386935848) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410416439435) (lf 882794047985975322) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 7453232293481722200100) (lf 16846250187) (lf 16846250187)) (lf 3506491))) (node (node (node (lf 95118293082253) (lf 3277175) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443220149) (lf 8043708253324154880046) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262711230532) (lf 1071972168693039186) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1135043461982748884) (lf 9224480030123436720196) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1515673) (lf 6862891440528599253016) (lf 1515673) (lf 1515673)) (node (lf 8389107765) (lf 8855355999663247949896) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356763) (lf 8781559980984648679432) (lf 138003676356763) (lf 138003676356763)) (lf 139105067163867)) (node (node (lf 125905692598437) (lf 7379535385880762466334) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 141300800765985) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105553) (lf 9224470992137856385036) (lf 2105553) (lf 2105553)) (lf 3408145)) (node (node (lf 1417261) (lf 9298239969427482083368) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 1157555956453589018) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648386740367253550) (lf 8781559996377811468324) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3211591)))) (node (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567662002214) (lf 9298059827641410191404) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040714443) (lf 1071946878649925665) (lf 16040714443) (lf 16040714443)) (node (lf 9372022478413690945710) (lf 7748515307749944885286) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113261375897738) (lf 3383707) (lf 113261375897738) (lf 113261375897738)) (node (lf 16577388711) (lf 9371864822732938641460) (lf 16577388711) (lf 16577388711)) (node (lf 135804250415315) (lf 6124949611188743929864) (lf 135804250415315) (lf 135804250415315)) (node (lf 13798732086116386258998) (lf 9224471030620763357266) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 837756402579759242) (lf 9150296715071022415900) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8523341871) (lf 8855365009061525962828) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 7453178237092054122508) (lf 8389369885) (lf 8389369885)) (lf 1153060609606779068)) (node (node (lf 127005338443943) (lf 9372080983420424912926) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094345) (lf 1157555955245629448) (lf 7047094345) (lf 7047094345)) (node (lf 15638257831) (lf 7748515301152875118618) (lf 15638257831) (lf 15638257831)) (lf 3227941))) (node (node (node (lf 110510650499205) (lf 3309923) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702701) (lf 9298122878036193493036) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 1071947979437228070) (lf 14027432081) (lf 14027432081)) (node (lf 8255348851) (lf 8781695105466144456742) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537345157) (lf 918844288233209928) (lf 10537345157) (lf 10537345157)) (node (lf 16711622839) (lf 9372026953419035902006) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 9076491713382424199176) (lf 16711885015) (lf 16711885015)) (lf 66528306077785)) (node (node (lf 8117414157133615939724) (lf 9150422815860589019164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564861) (lf 8855392031758801862734) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 7748380185467472363532) (lf 6376054815) (lf 6376054815)) (lf 2105473)) (node (node (lf 89464347826477860678565896) (lf 8043618178033072422952) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443753096) (lf 1044912086343491596) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 9224317877447106904090) (lf 128108474212521) (lf 128108474212521)) (lf 3309867))) (node (node (node (lf 24740957921293) (lf 3342703) (lf 24740957921293) (lf 24740957921293)) (node (lf 1523894) (lf 8043618181331607306286) (lf 1523894) (lf 1523894)) (node (lf 120410953392339) (lf 1157560357318737988) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936103172250681428) (lf 9002956971651933814852) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429905049) (lf 9371657637358869921808) (lf 14429905049) (lf 14429905049)) (node (lf 138001394393243) (lf 8855401027962940342330) (lf 138001394393243) (lf 138001394393243)) (node (lf 50033349713947) (lf 9002758780282980319240) (lf 50033349713947) (lf 50033349713947)) (lf 68727732068411)) (node (node (lf 1319069) (lf 6862945487022662680606) (lf 1319069) (lf 1319069)) (node (lf 1614019) (lf 9298276023513268551766) (lf 1614019) (lf 1614019)) (node (lf 106390194915959185433296928) (lf 9076707888363561631756) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3482023)) (node (node (lf 128105521160329) (lf 9298077839840896450600) (lf 128105521160329) (lf 128105521160329)) (node (lf 8634004080183119200394) (lf 909815645750247450) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7583932461) (lf 9002758795676143108132) (lf 7583932461) (lf 7583932461)) (lf 3440961))) (node (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416622757) (lf 8855392014166615818286) (lf 12416622757) (lf 12416622757)) (node (lf 121510330785989) (lf 1157560358258262098) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135041811574325428) (lf 9076743951245441122378) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1269787) (lf 9297870665461944008728) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 9150512912042392404040) (lf 12685107381) (lf 12685107381)) (node (lf 138003407790235) (lf 8781596009781667708936) (lf 138003407790235) (lf 138003407790235)) (lf 140204578660539)) (node (node (lf 125906229502117) (lf 8855274911780210950174) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 137449759055994) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 7453223280784909303834) (lf 1892581) (lf 1892581)) (lf 3522833)) (node (node (lf 499757) (lf 7527055302971760164908) (lf 499757) (lf 499757)) (node (lf 990906280989769924) (lf 1107974029354909722) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203907735783) (lf 8560235096289913225252) (lf 140203907735783) (lf 140203907735783)) (lf 3342663)))) (node (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 131404458746023) (lf 8855355984270085161004) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465225) (lf 1157560355171254308) (lf 5436465225) (lf 5436465225)) (node (lf 7584210993) (lf 9076680881059448520742) (lf 7584210993) (lf 7584210993))) (node (node (lf 82209907429036952849055752) (lf 3539327) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655849) (lf 9150666023434607001652) (lf 3825655849) (lf 3825655849)) (node (lf 16577650899) (lf 8559919828922833928200) (lf 16577650899) (lf 16577650899)) (node (lf 136905775308983) (lf 9224480056511715786868) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 981886983952621706) (lf 7527046286976412385308) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819325087) (lf 9298113888429124780108) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 9002704739286475030540) (lf 14832853149) (lf 14832853149)) (lf 69827243728991)) (node (node (lf 126456052383911) (lf 8855211866882985787432) (lf 126456052383911) (lf 126456052383911)) (node (lf 99135754527527676485861384) (lf 1157562552315494408) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1108016365787996326) (lf 9076680874462378754074) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3211559))) (node (node (node (lf 756688309946753156) (lf 3309929) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879686313) (lf 9298140892434703007788) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 1107976778603741222) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 9003083055948826001446) (lf 8255332435) (lf 8255332435))) (node (node (lf 14295670937) (lf 1144052856904466556) (lf 14295670937) (lf 14295670937)) (node (lf 12416524441) (lf 8043681238323460374586) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 7453223270889304653832) (lf 14564368537) (lf 14564368537)) (lf 113643749955257345633878072)) (node (node (lf 10551960982613844549658) (lf 9371864809538799108124) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105535) (lf 9298276019115222040654) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 9076545758776975998988) (lf 14967070935) (lf 14967070935)) (lf 1056881)) (node (node (lf 128104447402149) (lf 9371783751342576058408) (lf 128104447402149) (lf 128104447402149)) (node (lf 181424653697099) (lf 1157559254048997388) (lf 181424653697099) (lf 181424653697099)) (node (lf 9150666052579048063176) (lf 9224416956638909235226) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391797))) (node (node (node (lf 1206988891270283277) (lf 3506545) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1387141674337476644) (lf 9371783754641110941742) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 119861130453186) (lf 1157540566511796298) (lf 119861130453186) (lf 119861130453186)) (node (lf 139104933028053) (lf 9003056050843736145988) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117659959279768) (lf 9297933711458680799248) (lf 117659959279768) (lf 117659959279768)) (node (lf 16845856923) (lf 9371927876426256826426) (lf 16845856923) (lf 16845856923)) (node (lf 104576584825608357357895706) (lf 7748515291257270468616) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 69827243499579)) (node (node (lf 29140078370853) (lf 8043555122140730982430) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 9298276025712291807322) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826977) (lf 9076743917160580661260) (lf 1826977) (lf 1826977)) (lf 3178761)) (node (node (lf 8560118005452542083208) (lf 9298113868637915480104) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436448843) (lf 945844442769276954) (lf 5436448843) (lf 5436448843)) (node (lf 200118633070636) (lf 7748515306650433257508) (lf 200118633070636) (lf 200118633070636)) (lf 3547567))) (node (node (node (lf 7527046286980775231620) (lf 3187075) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 9298140893534214635566) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 1157560359734657128) (lf 14295916741) (lf 14295916741)) (node (lf 66528440377431) (lf 9076843030437243453514) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 3959660571) (lf 9371765728147973521432) (lf 3959660571) (lf 3959660571)) (node (lf 12685058221) (lf 9150539933640156676168) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029609626) (lf 8781695088973470040072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1144052860663316666)) (node (node (lf 1026919682631073957) (lf 8855355976573503766558) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8412670170696942895236) (lf 725164211529007112) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 9002749782979330211866) (lf 1892547) (lf 1892547)) (lf 3490073)) (node (node (lf 103915460010125) (lf 9371729710346070769708) (lf 103915460010125) (lf 103915460010125)) (node (lf 990904631520952460) (lf 1125988427864424474) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203773485263) (lf 9224317882944665042980) (lf 140203773485263) (lf 140203773485263)) (lf 3195211)))) (node (node (node (node (lf 22541666230281) (lf 3473761) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719405) (lf 8855364991469339918380) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 1157532867514368038) (lf 5436416017) (lf 5436416017)) (node (lf 132507192074449) (lf 9002920926362240368678) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456905) (lf 927848736225869854) (lf 11879456905) (lf 11879456905)) (node (lf 3825639449) (lf 8855337975369133785142) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 6051225685288554807304) (lf 5973385289) (lf 5973385289)) (lf 1144050661371592886)) (node (node (lf 85837127663781805736280076) (lf 6715398554930970476572) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325175) (lf 8855419052257054507084) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 7453223273088327909388) (lf 16980353229) (lf 16980353229)) (lf 115457138711704186097745982)) (node (node (lf 31338833174565) (lf 8855220874082240544808) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502109321) (lf 1157515273583230988) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 8781559990880253329434) (lf 62129453998121) (lf 62129453998121)) (lf 3326247))) (node (node (node (lf 900812294652559497) (lf 3244397) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686377) (lf 9372026947921477763116) (lf 16174686377) (lf 16174686377)) (node (lf 63228026200147) (lf 945863679390810145) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528306159669) (lf 9224480013630762303526) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14295670917) (lf 8043483056850111528976) (lf 14295670917) (lf 14295670917)) (node (lf 4094124059) (lf 8855355991966666555450) (lf 4094124059) (lf 4094124059)) (node (lf 51133398278219) (lf 9002749773083725561864) (lf 51133398278219) (lf 51133398278219)) (lf 9445854497302812229816)) (node (node (lf 1564831) (lf 8855419025868775440412) (lf 1564831) (lf 1564831)) (node (lf 2105533) (lf 9150666041026793046100) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 8560172032700990390284) (lf 14967038159) (lf 14967038159)) (lf 2105585)) (node (node (lf 128105521160359) (lf 7896107275837910876200) (lf 128105521160359) (lf 128105521160359)) (node (lf 129206509478091) (lf 1157515274522755098) (lf 129206509478091) (lf 129206509478091)) (node (lf 9150666052579047833768) (lf 9076897047244492931098) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359035))) (node (node (node (lf 112710479093899) (lf 3342709) (lf 112710479093899) (lf 112710479093899)) (node (lf 1515701) (lf 9371846805035894243374) (lf 1515701) (lf 1515701)) (node (lf 64327135158341) (lf 1157560357721391178) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 9076870048736472842308) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1261056277933719577) (lf 9371864802941729341456) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4094124061) (lf 9298276008120105762874) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139035) (lf 9076680864566774104072) (lf 138003542139035) (lf 138003542139035)) (lf 13946297033705831219258)) (node (node (lf 160532187643941) (lf 6862972508620426952734) (lf 160532187643941) (lf 160532187643941)) (node (lf 178126521466949) (lf 9372081028500401651824) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810593) (lf 9224416948942327840780) (lf 1810593) (lf 1810593)) (lf 3244301)) (node (node (lf 163831125229612) (lf 8855419032465845207080) (lf 163831125229612) (lf 163831125229612)) (node (lf 5167996941) (lf 1044923634571608090) (lf 5167996941) (lf 5167996941)) (node (lf 69826572574767) (lf 9076680879959936892964) (lf 69826572574767) (lf 69826572574767)) (lf 3260741))) (node (node (node (lf 11745353867) (lf 3309947) (lf 11745353867) (lf 11745353867)) (node (lf 12416639143) (lf 9298276001523035996206) (lf 12416639143) (lf 12416639143)) (node (lf 14832804037) (lf 1157562559160598638) (lf 14832804037) (lf 14832804037)) (node (lf 66528440148023) (lf 9224480033421971603530) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6107160603) (lf 6346391615862070296604) (lf 6107160603) (lf 6107160603)) (node (lf 16980091037) (lf 8855419050058031251528) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 9076870015751124008968) (lf 6241869909) (lf 6241869909)) (lf 8389615733)) (node (node (lf 1368103) (lf 8855419026968287068190) (lf 1368103) (lf 1368103)) (node (lf 21878128712) (lf 747686057956655112) (lf 21878128712) (lf 21878128712)) (node (lf 15638241477) (lf 7453232287984164061210) (lf 15638241477) (lf 15638241477)) (lf 3440925)) (node (node (lf 103365905588364) (lf 7527109346167288709164) (lf 103365905588364) (lf 103365905588364)) (node (lf 6375989323) (lf 1157516374705487908) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452463) (lf 9224416962136467374116) (lf 140203773452463) (lf 140203773452463)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p36978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ce431880ab17d53ce615e856d10561d143d580ab1da2079279bc45f06bd3cd605f80069007205c4014f338ada20b4400c84b10013cc610581e09e5f15b4796c79710f220a2795c1a302bd3ca6640845f189d18f60c2873b0e7213a431e86f49e4f100463e4f25802e0322791c4750ccd3c8643b878a8ebb21dc3ae4ef393460ee2777ca750ff1264639e873b08f2199a31ec2bd06a612f40bf85670ac60d2419f8337043a18f42b7899118b63bcc77781e703f607fc0f18ef700261eac3d78c7b0e8a1d1c41587fb1d920ee41dd8c7d07b20fec2c68c4906ea3c1c1d64efd8082022a777c3531dde078c3d787470ff60ee41ef83d91766312400a847706f13bbe0f881ed17663bbc6094ef38ace15741fa83ef1d7b010474ec015000d264631e82bd097a3af42b789911dee05fc19b8349043a3bcc2c6820b1d461ebc3a387fb1d3a317462c8ef98c263be2779c17f066e0d2410e856f04163a8c77987af080229ca77bc73d0e7609ac3344a7f905e29ce77483ba932315bc0bf8337069208741058ea30f561d144158a731de6163477d899094e73a8c3d787470ff6082c19f834903f605fc19b821d077227d639f873b1dfa27d2523c82b1d9118f619b817f0692087415e8353097a159c2ae857b148e18f42c0857f07de29fc77b833f069207ec39f873b14e6301278fc3b91e3b3c341ad4ef79d4629c4775c7af1dd3205c3fd4a7f867e0d240fd873f0e76300c539c20b1dd118f60bf83370692087425e8eeb14e6082c75187ab0f5e1d143a3882b0ff63bec5388a7f0b0618f477b4efb980a068c62c4a7f9806068c6234a73897a16142c3820b1d461eac3d787450e8e20ac3fd863d18ba3134538c3d9077118f639e873b0e723b245388a7f0ada3bec31e869b089e29ca538c73d0e723c742b68efb0c821a6c2278a709e3b18ec2b64ef98e7e1cf439d8ef89e3718ec4d1c7fb0ada1d1c417499182fe0cdc1a4821d0e7e1cec1a2833f03f6074c105899f134617344c84ef7982a068c63a4a4786a615ec62d82bd097a1cf439c8ef7148d3c6604c83ac948f05fc39e8349068a0cfc63e8a4707720f6462485870b0615fc0fd8c1303a631ec63981ed0d4e068c4cc4a4798fa1fe43fd87450e8e20ac3d78ec91dc2161463d41858e761ce42e38a47030a1bda785c7430f2e3bfe780824e830b061425e817f066e0d2410e85750ae23bfc414882b0e861d143cb87ab0ff20ee478c820b1e063c2a78ccefd03c13c5e2008f1587760e0c789ced70fed3c461ec8f0f87720d7c786c7f51e0b21dc3ec4eff830a15742aa84f3097a05fc19b8349043a15e42ba85711dfe3c0c78283b90fee1d0c3cb8f0b82fe0cdc1a4821d0e7e1cf42b38555067e104c0c4819b0b7231cc0d181a518262e3c00681791e1307fc783c0410132022a782c73d0e720f541ec83df18922ecc00a8379089e11d434d8c7b1d9231f2781c277049d3bfe25e824f04163bfc3a187971e0309dc0c54eff8f521fdc0f083b91dfb1cfc39d85cf0ba229f20c2c55d0aaa13cc0bf8337069208742ba85710e7a1ce462d820b030a3bcc77bc4970d353bce7798c5e830b20a441587430e8a1e5c3d581e103ce07b40f88c051752004c127817904ee066c0c24ef38e7e1cf439d85670aba0d2419f8ec918ba199c334847507de09ac60281fb1dd307b44f789f593ea172c4f94a478b8e15d42b8873d0e761ce415e86f1148e1a747748c5b18be3a8c3d387ab0e821d143c5882b1d923174334825104d63b2c6024ee98ae20af419b85750e721cf4523869d02fe0d2410e873f1dd23bcc1058ea31dd61ea43d5819b0e861d142dc884710563bdc77dc73f0e7a1cec6408c770c263be62b68a7b0c7629f277bcec918ea184c77ac4010bd13bce15e857118f631f4764882b0e8a1eac0f18ee103ce3bc60f88bb31ddf004c776c26902f93bae1058ea30f521d0c3cb81869dd315c4773c73d0e763b9613686689dc700242bc8edc9dc33a8c0f18edf83da304a76ec041000d3b561ec835e9d9707b40b04ec98c5a15b25a4cea703c9291e2b8873b0e7a0cdc122866904ee0af40bf8349043a15e42b38555148e2d2476482911d96115c06884131da93b6e2b683831db320a476bc8790fcd3b561058c7d0c5a023c2b6804110562ecc3a281f11da71eac0f14ed184162f9a765c20b1d953b3e2b68eaf03c93b3643287aa9d972f9c62d84cf18d13b2613b82bd1d533aa40f24ec783161d143cc4ec584ee0af47564ec38c5a3b063a28ebb905615b25a4cead18f52a4e3a187970315291e2b8873b0e7a19a40bf8337069208742bc85670aaa104c549845701a22d245238a6718ba100463d4b498aaa159c209817f066e0d2410e855d067e082c62d808f008207fc5d983f5168f07c41ef8a1495270a442aa8567082605fc19b8349043a158c24c8eb51d762a4c63d8c810802082c2458a64952705fc19b8349043a1cf439d8a47041631f42458a93168e19245a44ebf8b9e17445a94ebd90561d143d58ea2948f1cf439d8a469d77316c62e8eb99d4618c47584eb78e9220c275acc6b18de31a43168eb39d463ac62b68eaf8f5629d6432882a948f29d453b8649148d3ab61058eab9d463aa60c58ea78f523a9643c87969d47082c0f24ea18416062a74fc20b18e53a7620083ba9d3731a41058c269d331074115859f0c39) (ReplayFast.packedGroup 6 0xe9a083c107000d3ef62bf837889ff1cc427f86d71f77153c38e888d10313ee63db825a9f6f053c179831306993ed62c0817a9f6708bc0ff462b8e7e10c43154ba7974a2e9c1a64fb18e7e18aa7d7c7cd06593abe2b68eaf03c13eb630985e89f5707dc1a64fa983a2076c2c781989f4f0d3c1bb4fa582ca076a7d1c78305921d443e34fa18b8a181a7cfc5c90af53e76021806e9f371d4c4124f998e9a21b27cbc54f0efa221c40d4f958dd613da410c7511042153a446c88f11193e4e6fb84cf1bd912e625c86c09803300c600834c9f2315fc1bb428785a60a1c12745b58b6a1b0a7c7cb9f173a0d327c6c23705ee3e2e0b281f89833306460d834c9f13048412d877f1f0f21bc3dc4f858b1e15ea7c1c58707dd3dd61a78f749f0309a40604eeb876e3bac0f1487f902e21fa796c56d1e5a061a7bfc5910af53df639185910d451efe44787be9ef7170c2bd47218e621c827bcc8870ef91f4639b861d065a214c42a87d09eef1ccc39b85d49eeb11dc22a4f7390ca21ea407c54f101e223c40c4f718b0a15ea3ffc88f0ffd3dbe3d3883b90ee20ea7b6ceeb07713dae3d38741107617627b4c7411076174a7b3c27502f92cee39f873b0e722cec2ef8b349ec71cec4fa8a629ea70d2419b85c5043926ce2b3855d000e003c00483f893630d2419f801b002a080a3a1c73f0e7a26cc4d6859b1361061639f873b0e7206142e186f5057a3d4c302860707f6081404287429dcb3b941bf4f61902e1fb23a1c1e50f521d0c3cb87e70706062c243827701b53d4e0c285c30e761ce437a82bd0ade16442c58f5317e62f847b0819b034a068c5bc8bbf001a3bdc0bc8beb03ce3b24769c82b0e8b1d147694f61830a16447a98bf30b861cec39c86f30e7e3d845e984e917b6122c7b387a90e861e5c3f381871ec60e0a7b3c1851ea6170c39d87391ec22f4c37a82bd0e7e103c3058f65840a07927b0c1851ea616445f985c30e761ce437a856f057a1bcc25e873f0e8e07940f182050c160fec1dd81ed0ff22efc3a28ef710563d5e7648bea9ea706142c585910ade170c39d87390dea0af437984bd0e7e15742aa8f5309e63d5c62f8c771ec21d1c0f281e3040a182c1fd83bb03e21fdc5dc874300821f9c75c837e8e8f1cfc39c87a90f5e1d0c3a387970ff6061c1dd8f63840a0fec3054f61833606940d18b95182e00347acc26902f53d5e0c285c30e761ce4379855d0aaa3d4c279858b0ade1bd415e84bd0e7e1cf47ab8f590c1608140f287a90f561d0c3a287970fce20ac0c581871ec23d8c2cf8b5d0d0615b27b1c1850b861cec39c86f5057a1cfc7ac860b040a07943d487430fce1e5c0c587ab0e8a20ac1c086850ad93d8633f85a107013d7e79087949eb703940614f599ea615540c283fb0b861cec39c86f3097a1bd415e856f0b1615742798f570aee3d643a287ab0ff2078c1dd8f5b03e22ea47aec0131db93d6e0f183bb03da30127acc7e910560dfc1c1838507160e4c24384531d923d643d787470ff60eec62e847518793d660f18f591dee11d40f68c029eb3159c2ae8ec917263134007800706ea01041fa4f578e7e1ce462c8f5703ca078c102860b07f60eec0f687f9181a1d1477b882b1d9231d27abc73d0e761eac3d787450e8e20ac3fd83b91d920f6463a8f23188d3d4e0558f529d371cfc39e8e9a8e931d243d84f53830a170c39d87390de613a42c8856f0dea0af439f8c6f1ea60814207860a9eab1ec41ad87490fc53d4e0f287ab0e8a20ac7738ec918d53d461dd8eeb03c93c4e789837e9e9f1d243cf4f4d8f3e0e0c7a5c7490fdd3d260cd81a503462e5460b8f47801a05e277cc73f0e7a16dc2dc838503360dfc0c38ee58fda205c3ce4ee1870a0e2c1c98c4f172a003c1ba4ed1802e001a75cc35307160e4c6278a7f17293ad639f873d0b3e16845554e9b8b3e16845a54a7f801e001a537ca7f0ad918f643287f8830b1cec39c81850de6061439d87390c7a3b9475c8ee10dea29bc5f380ab18d11e4e3a4879294df0af4537817f1d360cdc1a4821d0e7e0d1475a857d0b0a318c0e98c0b0c26068c4cf4eb582fe3a6c0f287a90e861e5c39e87391d6a3c0434e4a6f82fe0cdc1a4821d057a15742aa84f30e7e158c77c84851da2160410580ab17d62f2c5f0845f0c2629ba7a1c0ab177d3b460bf8337069208747a186310ada02ac4158ed1177e1d140f687ab03bd3d0e19f834903f6082c4fa8f431e8b07b460a4f438e7e1ce47a189f69df315f42c280ab067e0d240fd834502fe074c39f8bbf1df22f827a1c9f30bba27bc1de89f09dc33b942ae85550c7a13cc1a881850af53ae60c2855d0aaa18f42798eb906a23b942bd4eb9830a18f42ae855509e60d447728f430e761ce437a82bd0afe160c7708c751d7231ca770c2bd0b0e0cfc1a481fb02fe0cdc10e85831e8a31ec3188eb11dc13d162bf8345069205fc2c381d30e7e1cf4309820b14f6267c4fa85a114c20d8c52d4f4382fe1cfc1a48345067e31a42bd85870afe302c0e981fb18c63be60d181ed0c26265a772c63d030a05fc39d873906920cdc2b786f5057a08747728c6904163a8c3d5874510563b9c6358f431df2318a7a1c58d1d693ce61a8801507d20de2772c1850e761ce437a856f0e7a3b9479c4f3f9e7e077a7a0c1ed1e7f058479ecf210f4d3cee0558be69e73)) (q (ReplayFast.packedGroup 6 0x1cfc39c8b2b160d1e1e1a483451f491dae3ba886f10391d3e3a7876a8eab223c3c341358a9e20643aa878702693ef600c8fbc90c721e44314ffb84ee1a3a7fac26d1fd30a341254fb981ca036258cc38d124d291639f873b0e722c645228b5e9f1b004c7c4c045000d05660ac8fe906b93bbe2d089e8970b16140bd4b2d989e0f6462f4b2b8b3a2722593c5850cd129162e78a4496331cfc39c85cb0ba228fa559c73f0e7a159c2b18349068a07441d3858f0b6d2ac61d08374951f0d7c4e8cfe902bd1dbe39f873d0b1e07042dc402f805a00bc2e047538ea61dba033c06713562aca49bc37d11bf3b642b647678ada0af4769406784d21cf439c8b2b0e7e2c9c03389d10b3a2a9c009873b165a2a3c0bd86490b0a160463a4067954e004c39c873d16561cec59680670c92191c5478b1902ca02f4020807680cf2a9c009804d02aa1cf439c8b2b0e762cb43b388df0082019c49b80770a1e0bb40b28a8f054228760a38f8880cf2a9c39c873b165a1cfc593806714391d9e39c873b165a1cfc5938ab10e7e1ce45938421045a052c553804d02aa1cf4595873b165a2a3c17382a104b61edc3a5876701252ace39c873f164e1cec50e8b2c9563059450ec5cd14392abe2b3834b069200cc0544aa98b021cfc39e858f036e16e2553c33f06921ce439f8b270e762cb42e681ff14392a962b68eef076d2a161ad89fb9fd20572429c74f10a526ae1a4833f03f500d639f873d0b7200d42db45c18b8215bc2df4927970a0e2c5c648f78d6e0e5c43887f190aa1fc246dc013000d22ae1a7873f0e720d241a2859911b6166c2d088ab13d1236e2cc834f0e7e1cf439c8349068a2d742cf89ed1157001c402c01b0fe7003c0ed47a386920d140e981d900db003400340698e721cfc557873b156627ec39c873f155e1cec5598ffd0e721cf4558880511ee0a9c0a4806d154a129439f8aaf11561fcc03488db045a1e8c7fd47f391561ce439e8ab10e762acc4938649150a201447b82a70e7e2abc0368aa50b36129420e85670aba0d2419f83f904060d540aa8165072e26ac3f9822b035e1e963a987a4924f1ce439e8ab1100a23dc153873f155e01b4552859b094a107439d8ab30e5e159c2ae86b70b9621c4553874f0fe222ac1cb892706aa0fe2455c739100a23dc0368aa5003a00847fa88da900b22ac39c873f155e1cf4558806d154a166c252873b15661cbc1a4833f1f1a2aa405b8a8505ce0a8435b880510d6080c3a581551f712aa645587390e7a2ac439d8aa915653e3639c873f155e1cec4fd8ab29553192405b8a8493f717344fd49278e721cf455882a7100b013439c873f155e1cf4558806d154a166c252873b156620142e588db00d22a9a455c7390e7e2abc39e8ab100da2a942cd873b156622ac5548647124e00647c5c3771f22160c63a49278e761ce4559873f155e22ac2b3855d0b962a9c1f783f9008a17344fd806b000d01b639c873f155e1cec559806d1ff921b600c83788ce30044003406d80da00742b385630ce20e9a402c7390e7e2abc210822d02961cf4558872f0d6e21b43a68769012519c639c873b1566402c39e8ab10e5e0d541b08aa90c8e128428486710b321adc435874b100a119a338c06d003a159c2b183ac80db1ce439e8ab10e7e2abc39d8ab30ace158c1a4834500da16642ce89ab124e0ebc0ed85cd0b96161c4fd8aa702ca0d8454286710c922e4a493c739124e2a9c39c873f155e1cec2e58ab2924f1ce439f8aaf0e7a2ac4036859d135600cc46d803511ee00c480190011156159c2ae834b067e40341fc83f506c20d8c7c58f8d13f6013c493812f0096001a7c5c73b0e722acc39e8ab11552191c39f8aaf06920cfc5db85cd0ce23e2c4fd500d8e721cfc55784210e7a2ac42548149009a3ffe04b87a38ed21d343ba80e080db1ce439f8aaf0e762acc2b3855d0b9a172c4fd8aa720161e8c7ff83f9009a01a403688db124e052c116850f05da3fec3b3874b0efa0482805c7390e7e2abc39d8ab30b962a9c2e689fb0e7a2ac44558349067e0a9415382a1135623dc54281650166080c03080068f471ce439e8ab115521cec55986470f462e345c9857d0ccd1e8e39c873d15622aa4250873b1566191c39786b710e21d3c3d1886d0e9a1da439f8aaf0b962a9c2e689fb0ace15741a4833f20023fec1fc820306c60e840aa8c75035e19c40b289aa9ff7013403488db02963fea804c381200f0d74802cf050fc9400e15282a7135600d447b5001845608b44d5803311b53ffe39c873f155e1cec55983611ffb172c5534ffb8842025a7fcc4d318ad221644388849fef3ac40f14ff58ace0d2c1a4806901513fce7f7835e8e831d043c581609fe30d647f7c7e31fdb1e4c0b04feb9ebe06227f4c7911fcf205c3f04f8d8e721cf4558873f155e166c552859d135600d47c680c68ef31d4c3bc4fe581f61b445fd4fe386b63f862b687d90c1b21dc413460b8c1a15d43054fdf85ae093a7eec6330ad93f6e2008c7e9fb3161477b4fd7808e045a7eac2910d393f4e2c886049fa30b5c0874fcf827604427e6c73d0e72164434d4fcb8086001a78fc3db1e3d3f262b38563002a00241d7475790ee1d5a7e3c00106a6115405d81109f8b1cec39c86f309da06127a5c79f1e960e027e1c047000d3f0628b8109025d3efe2128007069e) (q (ReplayFast.packedGroup 6 0x248c37a86f3057a12f4522806707721fec40b87af03c6079480985e30bbe2c3a809c1f1176529165868a45040a10047a84a45961a0ec4522822713ea178c2e88b3aa02306d40bc4a458e7e078c3d788170ff60eec52285dd0bc627ca586c3df1765248e81a855d067e0d2c0208047025e159c1d883f50aaa0d2419b82d909ee40dc0338b0d2046404449185e3043a01fc2ca9012a0231cec2b383b10aba0fd4033901120292c36033873f163e2af458685dd204140de1d8855d0aaa13dc19f834b025e1cfc39c902b06560b1c2698ac315a224ac56b8a010bba01545d95035808e01042ba873f0e761ce42c985910c16081403f9013030a1bd43798ba3057a12f41ef8f6d9eda0792809c3b10aba0cfc113856707ea1cec2aa833705b213dc8099031206640d436486d7158140d639f873b163e1734590503393fe1b5c50a5031876215742aa84f70ace0fd45dd8bfb168e07c44ff810112a9404e1d8855d0aaa13dc39f873b2056404c19582c709a640be56885cd15a9404e1d8855d0aaa13dc39d81e10f562194415902d0766404c269901aa05b28043658a36a0570f7c5dd502986920cfc0ff50279eda078a491c923204b178c2f0806892471cfc20f85dd14a2248c36b83aea0472f9c2698c7ea0432f9c1638c7ea03f0d2419f804103fd40763e68c86a0372fec5f984cd1d922f6c3e68beaa0331dcc2ca90178e2a317a80acbbb0ace15741fa83df2015404e2698b9b0e76159c2ae83f117960f6c03390118d922c4a807c2691e4940365908b1f0b9a285276cc56d1db20dfa805c0670e7e1cec5878fe58bba28442e68b1294b32964578caf10bbe2bb2071c1470546038a32fc65f0af53ed62f483b71e473ba44264b738a761cb25afc54109310eae144824f062e034a1d4c3a90ac20eaa5aec42b0a2615aa30ec7370c392d5611c81fe9563003c2bf8ab0969b15442a983f4968712b429f84250ad52b8600b8fb495bb0d4c23c84548ed70a9c254854f0ed6037a553c09f038600ea3ecc7d90022010455347d986920cfc3ec81ff02711f662b387d900322a9c0208049044f159c2ae8349067e089a553c73b0e7222de45b800695373d2c0c44a8387ea0dca51fc2691fd128764fd835c93d30a3406d49b78022031a4c5cf2f0311252e418856c928b0fa4022807092670a940d6485790ae1db6411876c812708b4210809281c3052407048f7883a166c25288f6924b002c003491d8166001a47ec01d1011238e2be88d98b1a15ea460c1ed181922d6021867090d7006400347d98aba0fe23e6c5831e451ee60a482a70952037c80586b68f07208c3c147738ee62514499810112251dce3b9897501ea2b5a3dbcbe70c262f823c3c26d04991dfe1b083f88efb01a439e873915c216744db477381f603cc4c2474d8b0615ea3a5c61300d1107e39c841f1249152e61d8bc3093b0b1c0f1441f8e761ce45418a791fca295a1d7c0fb17f50dde1638a5680a7014c460805511b1014e0288053123901a61bb856720221574034801907f101a639c873f069640442ae833f00d2252c0978047116a001a1bbc1390aba404419f834b0e721cfc034894b025e011c45a83491da2080a195cbd307be2e6a090c7d906bd033619f83370b8e0b62034c0690e961df406687390e7e404419f83490242080c0f88a3e84b7161c1bb422783fe0fd409cca4500cd04860aa80690e961edc39d87390e7e2d7c176873d16ba04841348a9a82431924150825a819b1ce439f873b16be0bb42878147024101a639c873f028e1cf45ae877300d223f425482a701bd01a680887390e7e159c1a5834900d2238c07280a880d31ce439e873f16ba03345a68789028e089c193829b00d2032c4c5852f0271089e43587390e7e0ebc54d873d16ba03345a6849d044e1f3439d8b5f05da051c397832d201e1acc33f80690196262c181824515b9089e39f8739065608a411389e9147e1ce439e873f16ba1cbc80780e5083e1ada066c7390e7e0ebc54d886b0f9a1cec5af82ed028e404439e8b5d0e5e159c1a58349019a033c4c5806905360c24196900f01ca02dc0548b4311c6128411482270d6e27a451f841f8b321e1a1d7c7890ee61ce439f81470e7a2d7480988fd075e152c24e8b4d019a033c4c58069061204e21d7c7390e7a1cfc5ae82a10e762d7c324872f10d61adc3b9901311fa206c50e85990e721cf439f8b5d05421cec5af864904a20bb428781470232404445a872f0ace15742aa834b06920d1407280a911c6014455383af160e2cac20f81db0a9e055400b8f25000e096c80687b908ee1d343bf8889023a1c2c07784cb16a90ebe2b38563075e00641b080c8943b166439c873d0e7e2d74150873b16be1924176850f20220d241a28a1d01ca05545b981db035627a2809c2a1028e12a406f4fff8e7a1ce42ca8b189e471cf439d8f228eeb21bc3ba47cf8f9e0cb25aac6c509ea2d52404c1491ffd1d463a88808a023004439f8739116a3b72807c73b0e721cfc5af873d16ba191c3248b43016e2a6a3dec88f0f793e5e7cb811ea01b159c2ae804907e1402e439877790461dda801c38b189e122c6225001a0020e2c74fce9f18554006624820b183d3ff602480069f4b1cfc39c85930432181a777cc59080231ca58cc2950d39249e58c89270726311a595c73f0e722cac2cd8eee9657) (ReplayFast.packedGroup 6 0x155427b8c7f0e7a1ce42b3855506920cdc2098fdb083e184c63c858f0b1a08746448a6914da299c33d867d0202299452480d112c1107e39f873b0bd23ed459a88470ba221e43d481e080c715bc2c585930b22018c6308bd31846317c16381e50f521eac43c88650f2e20ac0c38ec91df63bdc62e40638aba155427b80630b22164c2c5833f066e0b6439f873b083e07943d787ab102e21943fd882b0a96134c4ca83b8883f01fc2bb82c717c22f0c2a58829105621e443287970f56061c0f081a503e22de45cd83af8012001a0fcc7a90f5621e443287971056061c76481a3156a321a031c59318761644644858b18f20cfc19b82d900c607943d487ab10f221943cb882b030e062c2b6819b0d061df2031c59318762fec2c8858b067e0cdc16c8577075e07e420f84cf020203ec638824f08ae09dc24380d103161e7440b87ed07060cfc19b82d900fe15dc1fd83b320620224003806300ca241220fc41f15830f541dc41f998f20d241a2833f066e1fdc3fc887910ca1e5c415818703f2068c55acfd91831107e63c85670ac62d1c5dd841f074a31441ec838b15c90ebe2b78349067e079c0fd81e11dee1ec475b81f8844f0cfc19b82d9044e0ebc2ae855509ee31845e98c5b058e082c8128c2320522f2a1d7c2270aba155427b833f066e0b642b38ac1075e2ad480a902508262f2a80ac73f0e76408c8178a009e3315dc2b7801506e92f2e39d873915862b243648ac6956b1cfc81081dd058e082c5e1858f20521edc2008a1e875f2b041138205067e0cdc16c807f18fe0ebc1058c3b0b1e16548148fdb202a022c0328ab495830cfc1a481ff03f6004c1d7499595a2172c56a43af80fe0cae2bb8006844f089c102873f0e72182c1fd85910b160cfc19b82d90e7a1cec2b3855d075e2ad41f7832b18c22f4c62c8c5f058e02ac62b87cd18ba1bfc3538ade865715742b3833f066e0b642c58591040a1cfc39c860b07f6089c1d78ab507de0f542aa84f70e760edc3fb87f910f221943f3882b15760cac2a584d315ae2b54363856c8a973f745f9432b8b16164c2c882050e7e1ce430583fb0aba159c19f833705b2089c1d78ab507de0f541db87f710f21f9c3fc886510562aec3fd88170f5e155427b8349068a077419582c70a96074c5df8be12036068c4ca4abb99123b241c18c8709161f346384ab58aba155427b873b0ace158c20f83a517962ad455e8ac118b230f41c589fd0ba22aea560cf1920712af639d806715821b2455e4f198e7e40dc26985cf15a12ad62b18567074a318463c8c5107b20e2c55a4bcb8aba155427b81dd1e320b1c5e98bcb07b240cc0334f198ac6159c1d28c6118f231441ec838b1409107e03f85770ade159c2b1801506ea3c6403943af840a1cfc39c860b07f6157419f85670692079c0fd841f07aa0fbc1d7832b840a1cfc39c860b07f616442b7832a883f089c19f834903f6004c0f382050e7e1ce430583fb0b22107c81a903918be18cc7fb50399dd6078c3d787ab102e21943fd882b0776134c80d903787b22f2a81ac5770ade318477583d903c631443d4837510f20e1480cc7e706fd107e113833f069207ec00982050e7e1ce430583fb0b2215bc77b81f9105220bc43c88170fce1fec20f82c717a62fac1dd86ff0dae1f6220fc5770ade31841db837f07b20e141ba8c50875f3bac5e98ed320310cae77b81f9105e205c3fd83b718c20b1c5e942278aba0cfc2aa84f7066e0b6439f873b0ace0d240ff83f5044e0cac0ee83af083e1b2456d85cf1581107e39f8ad10b9e2af21d7c1f117750cae2b3855d07ea155427b873b0656280450189ff1eae1b24630432b8ace15741fa833f069604bc2aa84f7075e0cac20f901f858e31821d7d033142a0ebc48b49f38e721f6453c86d114ad27c64f985dd13e13b0e39d8c7f204229525d4c6331d752afe0f88ba280ff1cec39c834b0aba155419f833700fe2afc0208047009202040978ba917a640a4611818505b213dc630901f1d861dca814c5670aaa164c20950198b22317c7648c5d01561f3462b4ec383e20b1c81686c914052afe2b385550762010402380810106104c2ba873b0e72164c8148923030a1bd43798ba3057a12f4531c3df03e2409a491c3b10aba0cfc113856707ea1cfc39d8555066e0b6427b892314c63b0c7ab8abf0b9a2b027abc3b10656134c8154ec38e7e1cec8174a639246159c1d8855d07ea1cec0ee841f14c61b2c8184923876215742aa84f70e76248c195902b09a640b2491c3b10aba155427b856707ea40cc818441f87620cac163902a83f307e41638c891d92321a0fccf5717e501fe2ba873f0e7a1cec39c89230082011c0248ba903f207c481a8c5b00fe061437a8c23057a163c2ca81e318b2317c3d5861310ca01a451d882b0cea15b20fcc049008e01042ba856f0e761ce41a4833f03ce07e481a807f030a1bd461182bd0b2a078c77b8c5f0f563b0c62e407f8092316c0238bd30aba0cfc1a58041025e1ce42aa8349066e0b6427b8c61083e087403f9018883f2f4c63082c70aba155427b873b083e1c5462f85951846082c52aca4f0d92295220fc73900d2107c2f08ac8a06b2f4c39f8739067e0cdc2c9860b184608140c282d918c23c2e16381e51e161ea2522c38b06b5248e2ba873f0e761ce42b3855d0762407c02083f5206a)))) (q (q (ReplayFast.packedGroup 6 0x2ffa4eec9a518611eae39c85750e761bcc37a82d7030a2f0c61c87ab13b713a44d4c0ab184d1eae2c587390aea1cec37a82d7030a30ac37984bd057a01fc2bb856f0e7a308c55d87a311021eac7648c350cd209142b68683083d1eae39f8739105e20ac40b88650ff61eac1dd81e5134f0fec102860a934b0b5c0c2402f8e7e1cf439d89e6805700ac146802e933f3d841c140b393b63a6c57d402f816600ba440c73d0e7201a459589ed0b3e2c2a423c67d13ba3a6c57e479780163ea2015c02f00560a44059434b8b3a167c52e406394f6267c2d08a5a80570d2419b8797043a00bc031807f0aee0d2c2b385630aaa04ec0438007108e126401580d4908f13ac7e340b3827602ca414c13b01b500be19f833705b20ddc01747ed8c6e31ba017c02f067e0cdc16c87b18522093a3cfc20b158d1d2e812873f0e722b142ef8ac8805f1e5c01785990b2d00be19f833705b200bc1bbc28d049d089e3d886e10f922202017c33f066e0b643cb873f0e7a1ce41a4821d005e163463c8c7317c23a7c61582c703ca1d2c52b8a510f5209dc2ee88790d3e1f9c572402f86920cdc3cb821d067e0b6403187390f3e1fb40178227105230c45e18377187120a61fd873d0e7215742aa8847049e09dc4d28a5714a61c54761867b09ea20a452649a5a0421c542f58ec71091211e7858bf2844f0cfc19b82d900fe15dc39c8227108e30c45e18715058e26541de8ad709a2309c22a8f350499211e113833f066e0b6403f857704162f9c0558c69049a211c79a8454908f15dc03f83fb10523cd422948298ade1cf439d8487089e0e0c33387e718f621e44148ec88fdb1ce46398be11d3e31dc1bbc71506ed1e7e63f8c3b191231e4423802f07f6093c13b818b0f3a1e7c40b87c90fda20c442783830bd61a042b6402f80fe15dc2ba873f0e7a0d2c2b38349079e022c0038065005e02a24cac0690fb2172c03347e1849e09dc56347978b22018c03f85770aea158c2aa840f07a61e5c27589f3093204343f0482d905a15b23f0c07f0aee0d2c2b3834901aa001c044802b802200ac054441f8e7e1cf420f8eb5153e167455047978aea15dc03f840f0b261cfc39c860b040a0f3c2c8833f066e0b641278277000e1e5c61d8bc318720b1c3198ece8f2f162c1ea818b0f3a1e7c3cb88170f9221e43f088310f522654005801918a2249c1ad474b98f22f841638ea8883f1cfc39e89a71352166c4d240b38aee01fc003806d849602cc069406380c601b420f8c6118b62f2c2c7859518b21d2c62f4b9b857a093a20fc06300da01fc2b3855506920cdc20f8595173529b639d873914da29ac4eac6cb0d923d424e9c5df13a62ccc2d08aec9377274c4ea859b137527b639e8739165627b2423cc7f041630ea20fc06300da3a742c790291d6e107c7698191049e0af40f287ab10ca20ac7ee88469def1c542f5484783ca1ea443c884718fe31e47ed8fac815f02bc0694ed3a05201fc5a3441f9d6e163c63b8f2718fa184c20f4eb780fe08145a34e9d80c62f2e036807f0ace15541a48337173708742098b478276023a4cac99503c9299e43c88468e971c543a54a5587f60eea113cc7d041630e20fccf4d031501b62c585930b22089c10281f918c2308c62f863300d929262cd89dc80db01b479641f9844e08142c8858b03f229240f287ab10ca20ac533854a8e8f320463787cd189d07e62c885930b160d241a2833f066e31e461d8c890e8e295415e81f903c91d1e2c98c3b0b2232242c58c790aea15bc1a48345067e0cdc25e89f3057a07943d5874710ca068c4158c191d923bdc64349f380fe15dc4f94ac79e5e062a113c5910b26162c39f87390c160fec1138c6118be18cc5638b471db52de6414856c968f15dc243848b08ae315a563cc6118be18cc61184bd149201b42b68633105220ac43c88650fce1e5c43d838303121a1c370406d98b201fc2bb8efb034a01b45c34a4980fe15dc15e89f3849a04ec00380b9021d089e39f87390c160fec2c885930b1601fc2bb822714921e8c4f98a67105e20ac40b88650ff61eac1db81e315762b1a572c48707052b1e39f873d0e7617442e789e796b6279c2d08b04957701fc2bb8ab58ace158c1d28a7f0759299e2b7873d0e7615b431986370c5e320463786670cd23f643e6845904a2305c62781ed07b20e2c7f849f393e63b4c2a54a49857a29941dd87f90ff6219440b882b0f5e2922532c6d70da21f6252ac07f0276045a524c5770b1601fc2c987a30b1626540f181e713e615b43be85910b2615bc39d86330d8e30e47a489b493e7079c2b781f103da2ec4606801302f126562b689618daa1b3c3ec454b9fba31da113c07f0aee089c1db902b07b23a74628422798f21fdc3fc887910ca1f9c415837f15760e2c6284063844e15742aa84f7067e0cdc16c873b00c6152c6308bd3058e258462c899514aa27ca4cacc5b06920cdc10e818f0b2a405c3be496198b60d2419b858f0b1a08744b08c5e8a97152c031855d0aaa13dc19f833705b2159c209899503ca2f2c3d58865105615b439c8349066e18cc7938595043a293c3698a56932b0cfc19b82d9069240841638401083e1edc2c7858d043a2fcc4b0c71513e5152e031833f066e0b642a581e50f5e205c3fd873f0e76159c2aa84131fb62b1c56285cb076d152e0318bfb0aba) (ReplayFast.packedGroup 6 0x410c13b848b0d1a1a9c1368dce90f3219443c504385ae09327c5c01b02f93be61be8bc1876e2a0e1c283d506e921e66e58269049a0b5c43c48f78086048c08a488f87be0eda443cfdf178121e60558d8290ef078c42ac2bd10a921be128878a90cb07b442ecebb1d9a078c3c5885b857a09441264855849a09440b0484b82460044064483f90a6206a41acf770d8a1c4c38f9017112e30b48144831897a40f227fc30509fd1dae1a78a82829305243b548238e6a23da40bc34f1f15204e0158ef88faf012c41840e38946038a3dcc7350f7116d639e85b48d6f1cd435b46b58e6a1ad208fc147023d04760a3811c8e3b1cc438e471f8e621c7a38dc7310e351ace39a86b2812f052c04b40df8292037a385c7330e151eee3eb87ba8f0b1f5c3c247c99046204a3b1c7c90ec51d8640b87608eb7205c3ad47b590aa1ed2406c86f1019201e43788069023221c40847c1910e1f02056c88f015920ce425885c905f219441f475f90ca1d7a412c87910691d6643c8758903f21dc42d481d90ee20ca2b6c82f0ad9153e412854e9037207c2a74819903a153a3e9c81b0a9d1dc640c854e865b1f4c19640ad8ee202b2820c73f00561ce43024ebd869e3af2099c145026504de0a28136812b052c04a4b738e722dca25cc73d0971251600a894484b7006c12d503f85e23eca553c00d154d024e0a58092806b00ac01a486d869e21b27dec34f1f793f060a78fc09f230d3c7c84b3ba04a2cea054c15301510dd61a78374825f053c09743cf86a20f3a314c73f0c51189e39f86268c4b1cfc3124373869e0dca1bcc34f06f1114e1a9845288a30d4c2284e998e6e3a621b8c34f06e111561a9845487970d441e543d386a20f4a1e6c35107990f461a883d08e231cec38846c38e7a1b0a396c7390e591b0639e86c08d7f1cf435f46bd8e7a1af235dc73d0d751cae39c872a8e531ce439447278e721c9a387c73b0e1d1c3639d870c95630d3c55847a190de1e8281ec6fd0df140ee3088f9b87f618223eac32d0a9e3e6c3ea5039834640d60f6887ea06306040ae47cb865a0b243df87caa05f1f2c1965029865a1f5c3ea50238276022280dc4bd1d854066020809900e5405e2e186faa02b068c0c44b47808e2d1a803c48b099a3c5253ac6130bca21262b68a7510913fe61ec835a95672aa4015873f0e7a16e43b78ab29fe3121c41447b3911e1eca7eec37f1fb73b5c3c64fd780220fe23f6c6330fd93f5662f848b18ad21fe306815c904f209c2b6445786a6115a3fdc3a5001e0eb2370c6e110fe1fea7e3d00507013d2631d8643152d048643b81209e5f401c1bf4f0ba00a0d6a769c02b0e7a1ce47ea4ec98dfe31d2057c0af02213b1e015857a9d8704ec7eb4ec180123f2a534c73b0e7229a275cc38b1d6f117c1ae4eb587160d6274ec02b0e7a1ce434e869b04ee121c0fc45bf80561cfc39e85670ac60d241a281d1074e16fa74dc38b1db12f9e319894a97970d241a2816b03a50d9e2b3856306ce0e925acc5670ac60d8c1d24b3980160742595c27717352c2e05d800695ff24740694aef8d4e1a324ddc73f13762bbc2d0859d15d92bbe39f873d1666167c5774afd834a0622418c4eb07a5152e418854a95e31cec39c84e90de5219e425886695cb1b7c43ec84b10f92b5e00380b501a92b260d28a9a958b13bc0c24a49949231f2031c73d00c526ee39f873d137529a627786f2831f1cf40c787429383066c79649bf94d232224d0cc770916318a0c8c73d03210d2e19f8337030a0b62031c063069626842cd899c832306444f0859b138102ce39e80b3137d2aee134824c957309a41254a9f87b23bca534c48b18e129262458c6881671cf40598e9b149126fe0598afd0b3a26fa3c5c1610c1b15b4306878a94bb1e3c0ae4a5994b23fe45ed4a5989a213345e949e58e7a1ce40348b590b3a2792529c73f0e7601a45a986cb15a129361c185e913e721ec3f4482b8c5e1bfc2b686df1ee620aa4f6c8792031277e39f873914b1274e772818a935301fc3f4487b90ca2122423c6330e2a1e5a3fccea50fb51f9e7f0835e8f570e140cd85c08f4721e43f383828f2f1b84760887a883f02dc06b41918e7e1cf457f8b510b42277a031c73f0e7a018a0b1c1a302c5063e2ce8ab882d31c5403fc865109217aa016cb3914d2177c599402b805600b42c8858d0b2a01fc39c85750e761bd416b8185178616544d4407f8e7215d439d86f505ae06146188c2b0de612f415e807f0aee1cfc39e85670aaa13a42098c230f462aec200888113a63d42016c02b0f56158c2aa802d0932163c39e8abb0ff227b40b48191031e220420f8687108d05a6146816881671cfc05941698aee01fc0038349068a092c0c981690f2d27b639c85750e761bd416b858f18c602ac5f047f98e7215d439d86f505ae2fcc01680ab18dd00b639c85750e761bd42c9858f0de612f415e85670aaa13a42098abb0ff200b41028191031e276c440841f13cf1a0c76749db98b23bbc7a8402d8aee01fc0038349068a022c146824b032605a40168fa88ff3159c2aa87390aea1cec37984e9082612f437a82bd00fe1cfc62f8c771e4e31f475c8af11ea11eae01585750e721cec37a86f3097a1eac4ee82bd05ae06145e18c390ff2276c61147f988020eec3fc87fb10ca205c41587af1d92078c61a81ed1fb2)) (q (ReplayFast.packedGroup 6 0x209c790908f0ada3ba4124829b07be0f646a08cdb00820264045808707f60eec267813b1b25107612490d904920a6c876841c88b710042458382883b07b46178879185a384c2cc83d9098e116c0f0841d104d116e1ec87af0f4e3f9c7748f2110760d7c1ad845b076d131e1ec81ed03c63bac3d787a71fce3ba4790883b06be0d6c22dc3b902ba175c22d845d082e3a64263883e88cf1d8c3f1441d86023c84782883b02c205741ad85d705b60a74110841d0fa1092614d86c509be0924428848b08ce1d423dfc23304391d462b68ee90a9b10041db446786aa095a14bc74903c1095e1058ebb1d9a07840f781e903ca15b440180ab104e207c5bc8a671d4a0f742e785d10bd243a42f383b30e621134796818b05920a5c33e87c70f861efc3a88f87205e095c2a6865108cd2146124848b16f215b476b8ee910060e041c28851089a0ee422c83d500320dca428c48b16f23b5c1c180ab1aea0fec75d8ecd097a4152124c6c503da2de475d88271dae3b344178f2103c2078c1058209040e423c24580ab049202ac2cc838107060e1420b8c990bae176430e82e110a243be3df82c8993315fc1ea83df15620dd400a8c98a11f06840ae424983da3aec76681e10416209c7908b791d4a092484744df8536137c6e690ed891620d646f90e289bf2de476b848b21c615b405581ed1d763b340f181e106020af44138f21105e3ba45bc88631dae21e46c2857f07060e041ff83851fbe410c26f827704a20ee42eb85d90d1e1a340ad84bd044a0b841528834a1d7003c7c850e9841a1c642f350e388020e0a86ec40106f9435e1db85e10bad137e1ea83df06ea0054699429b89be0a6c86b90dc9dff079415e8efea1bb4374563cebb1d9a2b1c0f250dd8b16437487181f1091608142e18b791dae42241c0838304ee02ac1fd8fdf1ada34241c68efd0132327a873c3fb168d438e86e8eaf0b16438a872c4bd0775438e102848b0b862de42b68ebb21123ba4766882f04ee02ac81d83d91fbe35b2870c38508b23e4278ac3fb1e29422676b886321120e0a86fc27b04f21f5286ec58b0b8607b45bc8ebb104e3b5c4318ecd1e420784102848b07060fec3078713206340c434750db80320dd214dc4df09160a6c86b90d99b8a0f6486a856d1d760fec7748ecd077202ac25e90551ad5435e44384de9eef237c1c0429b8b16170c0f68b791d76209c76b88631d9a20bc79080ab03c607847bb820507060fec14d860ea1ab0f6455248878b86434a3e0cfe11ff10a6e389868f0d120a6c13b83010d8a05840ae82db04420b2444387c11f5d434e2c590cea1a312f481e50cf869e15fc2bd50cd81ca002c01e50cb899e35f2786cf0d076d137e26f8878a193069479650c583da21da765c1a11e59137e26f8b791d76209c76b8ea510c63b347908249218a122c0558ecb1ada431e1c58380a18b2de47528ebb1d9a209c79082490b8615b4774882f217a218c76b848b01563b2c861cebd1a113b2e7ef827707021a342d08188958f2cac5634249834607b480a815b03c609dc12882bd0491137e2e18ecb09162de42b688631fce3ba405584df1b2243061ec90bf86be11041dc44df9fbe410c16b82770d1e1c4c37d86f509be0bec13687109d97170c2b68ee91d763b3441790bd104e3c840558ecaa17b07c41ef903d217712f41dc4ecb9d963af46894ecba08609448308ecb1a4542e634686890e620c2c82d871ea16f006c1ea83b320ae116422650b587260e0281ec1e30bb20af481e50b38036161c0f390af2163066c0bc5083a1064212857c3d50b9e0dd41c285a6a15b006c2c383d520ae0dd422c8385209142ae2b98fcaa1531a9c32950a7870a0e02852c13b010d428e51f908085ab0b3412642cf859e0b52850c27103662e1284fc3fb15493e2e2c38f8aa13b098c1a642d585aa0d3284dc4bb018d426615e81e2a12f164c10981b10329424622383baa1034204848509583da41fa848d091015641ac6ba509384a219b2848cebb1d9a07b483681e2a11f36c40b08251208542361c68380a11709b482150858b2606640ca82770d1e1c4c3078607084e4212844c3fb0d1e1c4c30750878b4a17343285085847e3ec2840cebb1d9a4204841c20520da0792840c59320dd3fee3898ffaa0ff06ac0ae507d84ee066283dc1ed1d763b340f08205104e3c842c9819520f3066c0ae5077815635ca833cecd1e42419a81dc1e1076e175c102903aa0eb06640cb820503360784839cf3d02b941c610286110c1141be1468198a0db0af41bb4f1d9e3a0eda835c28d1fbd41a63ee882f0bb1419e0ae81e120cb066c831c205032941860218015069e001a3a6c34f0e99413e353904596f2218c346487990f24114826904ea0bb02ac6c2504f8ada200c7748fe716f23b5c24580ab20ba413c1af83811afa0e4c00b82690b0e32840be817b049a3af40e182f103fd413e0558ebb105e2de44318459209e361c353868d20bf09dc55c504f8b0a09ac33786fd2096176468581e7209d417605583d507be0f646858d7d0026161c82b8459089a0ecc77c461b8c3607a42eb505b9042225282cc6fd0c22174a82bc58706f141565a38ec3040a414e15e81e4a0a309dc7ef504f802605f2826c2692085412e0f883df0bb14126353864f0b96168a822c87916f2218c4329045208f02ac6b550459fbe) (q (ReplayFast.packedGroup 6 0x164c8428195033606d48958c3fa1aa335c1c9837e981315b47f38e81181239321ebc0ef040a1b1475d856d0c7a3d8487383d689130e2c1c98d3d1e0e335a1ebd0d5076e0eec1c18c43187e0f741eb85250912203a896c56d1fce392c6a8912721aa0fec783480f901e1352895c3fb06f61824894c6110b4d449e7258c1119d944962b68fe71c1e302471250b780f23aec7668269207b006c2c3911097c740f45f1856d1df23f9c0558db11812364a77cc2050ada3d8424590e707052f8e81e820500f21b14890801b0b0e3aec2b68b790c7a20bc7b088030156218c6d88be309160e041c7839307223be465583fb216e0ffc78383b91a2a12fc0f890b90b36175a890d11b00f140f681e82051d7615b4766863d105e3d84884904d091602ac1c0838307f644841c583931a1a3c1c65151219a263644783838d195141368268078898f12f42634a71899e29c281ecebb1d9a18f441780790ada3d8400d85870b8644841ba83d5077212f481e912383ce3bb2890c385223f122c1c0511d8036161c2e183fb0bfa0edc1dd83d5097a415c37d86f3057a0bd428d81e30e22079c331817ca2370d3c00d8fc2a23301e42c385c3069e15ea88bc1b7032944561ca8ff8a22718f41dc511182fa09340f39098a21f09ac125462b8036161c315823f047605e2886c1c904de05ea87fc11900b543ae3fa8f051da9421e0f880588dd31ba43374eff84163bfa14bc2970ff9084e1db85cf0bd101e603c856d1ec23aec31e908710ca01e410990eaa1f31d2442750eb880243546eb8ebb0c7a0edc1ef910aa10f1004841c3bb20f712f422b8c99890e438a261c4bd1ee9095e75e8d2e80f3219403c8257220e376c26185751d763b3431e882f217a3af469247c388b23b522d6c3a121d5130e432807904ae130c75d863d1d7a34940f883df0f8632641dc42858a361c4203cc4c304ae170c83d8b7900f216b425e8457090e164c10c82848b5b164c1a985c30af63aec31e83bb07f608640ca85ad0c1101e62c983530b8615ec2c484790b8601e283dc25708ee130c2c982570b86433c03ccb7910c63aec7668453090e420a03ac079000201d282ac6fb0de60bd43884d27831a41d2633c2fb0e21319615786be978312f422a42578986084c12b8df11782375c75d856d21aa3b3431e882f1fce0fec8848d2104323c1c65c8c11871a3fe2604c38b1ff12f061098ebb1d9a18f4417910c84af41ec0f68bc11d02163c12b4bc198ca319c0f6817f1d76209c7668f2103c60784180878b02ba0a7416d81a7205e1ece3d9820e8e8b1d143c74ac197820dfa261c4c31d7618f456083d9077212f42b68c079fce43e2261cac121fe21941098df10b86130c43282131be22b041ec856d1fce162c5228dee898715b47b08d2721aa0ff46038c091d7618f41ec83b9097a149c1fd8fe7105e3b345bc903b182207a40f790df098641546b84d27871212241c04c11a1120dec7fc4ac190ca443c5608ddb1d763b3431e882f22123474607c353173b01043384ac1a1fe21945608c0f18222de4431856d1ec23aec417863d1d9a3af469281f107be412c0f181e1076e0ee437e850305c20af410383fd07fe12f437b84570e26121c34483810d1e129486f4ac1a1fe209c40f8b79104a3a942b68f611d7620bc31e8ecd10ca4424843858b0ade170c7e283b122223af46918b9d031209dc12582511582116423a90a91a4d2b0622a8371097a2b025cecb9d03360694646800f007a00ec1ba8fa7096e028428c8b4d0ad5444675e9110a10f170c7e28ebb1d9a18f44179109104e207c5bc88250ada3d8475e9111210e433c69150878b8620948898277049e092c3a682bd04a2421c6935113973a170c7e28ea5031242240cd81a5090e32342298457001e00ec23480a1210144465ce83850702121c229845708b211a423a84bd2102349c1dc83992092348a843c1e303ca1a9c0c09086a1133a94844818aa21f3aec417863d1d9a21941098df11bae4436884910b9d7a3482884c5c3217942261029088a1ff21941098dc91b9a43fc6e2910787b2441675d856d0c7a3f9c881c3b9220312f487c50ff9d7618f476685c3105e42f475e8d1aa1fb11dc7c850fb890e0e0287cc45508b20d7a87bc4ed08a911ce2398454a1eb0fec1c183bb1933121c64c50f386a643c62e190e98b1615ea86cc7131e061a3a85fc83b104d206e1a98f7a8fe31fc440d50918cca162283ec5c320fa1bd2840c4db09c615aa83ec6fd0c1618442ea50678df21c44197872ca06311bc22a4ffb88ee114a7c3c47508a5326625e8456985f3aec2b6863d1fce42fa616c44106bd06fe2c781be850b41f484441bf837e0a140cb48f78252043a41ac2d711ed084e24588350425214675d863d212120fe7b083808f872de42b68ebb10c63ba4766882f077207840f185d9097a081415e86fd03323fec37b44df8b861d32124c6130b4d084e84082488377163c10981bb0329131e15e88f6883b15f42bd429b819e00f212bcebb20ce209a124c2570492131c14d875109bd095e20e86c50536092426384df07b2122c12b44df9bb60f6486a856d1d760fec7748ecd077212f426790551ae9131e20e81ed16f215b475d882710c63ba4766882f1e4207840f182bd098e0ee42ec84bd0dfa1bdc389848b2061131e0f6841d1d763b340f0820b040a) (ReplayFast.packedGroup 6 0xfec1c146a99d7618f42b68fe704e201e41a985c31ee23aec31e8ecd105e44245bc88630ada3d8410281bb000e01046a186a70d521aae38986890d16121c13b84570dde093a354d0f50c1d18ae1a98007008234aa244c585091107be04e8079002e06ec75d8ecd0c7a20bc884856d1fce07bc138c3d9220507be1a98edd1a7d07161a98fca837706ec0e288788377071403c83530b86161c2bd801b0ce607bc75d81bb1d9a17fc0f081e503ce0af4776817c83df09d40f7420786a63f0a0f7c35308ea096c00d8587170a19b415c84b8838b081403c83530b86161c2bd801b06aa19cc75d856d16f2209c766863d105e3d84752882510c6207c85e911d0376081c37281e703de05e40be819b0c5609443058713038a09c485983b7077212f42938457090e1a2434787350d5a1aac353838107fa0e4c41185d30a06437c5c88f07176909c644882710dde2b040c4845507fa0ffc22c86530caa1cd4354870721be3af45d746e5840a06ec75d8ecd16f23a940f182bd0dca066c448cf0303111b9603c801b0b0e3d62138cebd1ab506ee03c83530b86161c2bd8ebb0c7a3b3488e882f217a209c40f8b79104a164c00d867304e2079c0bc817d033618ac128860b038a06ec44886a716be17342d2427180f20d4c2e185870af63aec31e8ecd223a20bc85e85930ce6078c15e907d037609c44488475038a19bc372845491233af469a4271904e207c5bc88251d7620bc7668079215a434477941c58b0e0d4c23a827104b6115425c86e50ccd06ee75e8d30813b01e404e81c50376224474085811822389c75d8ecd03c227045d64c2585ee08bc1a64c118b0206dc7578bad83ce07c40bc80131aa522460dd81c5013a01e475d88271d9a18f440f81e103ca079c0f882bd1aa6004c4488e27182239341ec83b9097a27045d64c118026161c152489180f206ec0e2809d1d763b340f081f11aa6004c0f282bd03ce209c40f856d1fce18f44488e4d07b244541dc8cef097a06d45d6c17902ea15c42c282510df23a2437e8b5e912307c475e8d52842f005c0bc41bb9822170c0e2809d00f20ec45d68c250b02162c44881bb036e2aa410b8c08912316047078ebb0ada3b3431e882f1fce078488481e71a5e004c0bc81cb112130965d685c3038a01e46129125036a15b47f391270432310a612cbad038a027403c8ebb0ada3b3431e882f1fce07840f2910903ce0af46128013001a354464a91151a793096413881f0b8605e40ba856f0b0a0944612821903293bb637d86f50a2a319a612ce251c52383c35383d90ca220c47794bdb83e207825d6c0790036161c0e2809d175a3aec766863d105e078488481e702f206dc12b4bad80f2006c2c385c3038a027477681e703e205e40be819b05623aec5bc8ecd0c7a20940f282bd223200ac2c9911d1c4a309469790af00820ee425e86f90df60bec2ff87250116026c1a64bab975a2eac1a64bd797b62f5c1a64eed813a3aba620c6a70b5107160e28c11813a2b1a0e2c09d038a01e475d8ecd03c2079c00b85811dd92f8e22f865496bf1a9c32842a593820a92315c01b0b0e18ac11f837516ab10b47d84879938201e400d8587054b05e40f38eae842f085c0cb82a5155206dc2c0841d000a000c0bd817921420bdc7d9834d0abe15a40a7815307de01c2152c01705490f5e1ef83d91a550a960bd817905520bdc1a681510abe053c2b284850185072613182d4838b428c43c409d80f202742c082a5038a42dc726856d1fce3fe41c2838d19de00340e5803b01322d520e2c20507ae221c2c585c300f216043398ebb0ada2de4766863d105e3d847528ef920760e0c1fd8c112082183c0e481c518821c945af8be30aca427281dc5810b86162c77c84871882304277cc0030af531060cd81c9038a062413b8fdf030a093c16982cd069a05440a680d6982344242e1817b02f2079c17b903b03c60f6415e8c45188234f40fa824f04ba0a241a643d780f230241eb8e0f21aa3aec2b683fb1d9a18f44178fe7221234bc7838891982233221ebc07918123aec766863d105e442412b42a580f2081404e83d709163be41048207216e0a942c0856d1ec20e040558d93071a32ac00b8269039605ea152c59900f2160477c90b7091605543628ebb0ada2de4766863d105e3d84752886307020e0c1c283ff20a20624347868d03360a9438f86a5112216f43d085750aee06bc85e838d116a350282ec8670f353be66048ef91c263eae1ec8c2e9df3302488d905c96ab05e40bd82f716a930262c7911697c715ec001824d049605f415e827703ce42243d481e296eb034c2588498891309ac88843d780f2081404e858b222e170c2c08ebb0ada2de4766863d105e3d844318887091602ac1eb8207223e42241c18385082e09dc1fd83ff2082182430786210e261c9434486a50e6a12942de81cb03923f7c24483d9071a0ee481d8b75097e07bc86f4489978e0d34166824e87af15b40558fe71d7618f477c90c11af90cae16b8ec2813b081403c8be3216e3aec2b68ecd0c7a20bc7b08fe7181244242e183d7225a42140c28fab07f612241fd85c31ff234f400980411dfa027404d8fb106561822873c0e5018d3eae86a83b7187e0dfc6208d3d07aa003404c83850082021c01d8073154e04fc0e38faaa10b44b48928c4396f2218c412856d1ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x44de3f4837ea26b18bc2b64af78c5a15b24dec73f0e7a2bdc4de859d15e944ce0c6869ca2630fec0fc47fb8ace158c3fd512f8aba155422784f0a25b3f841ac512b88be2a02893c1a302ba3d7c0c348399e9e20e281ecebb1d9a40f2892c2772247094412549e58dea1bcc16b84f2852f0a5c1db49e398ae1f3462e49b58d4e317a3bec9b50efa29944f249b58e7e1cf439d89e314ca1b2456d8adf0b3a26d24f1c73b14a6448c2ce89e30d9626ba891c73d0e762d5c3658ad28e8f18bc3a3512180560d2419b819704392c0e75881de96031cec39c8ab716061b2c58047478c6618dc3a34aa1851a2a8288ec38b18e5446e015873f0e720d2419b821d2233103c30250fb80561cf439c90fb0d35445e31686311da631ba888c1b5124d2d86353868896170d44275811116161152325c73d0e761ce42b688271fce3c841af816108be192c32690af16c13fbe7f7835a844f089c0f2510990fa1eb2881c02b0e7a1ce43198b19190143d67ff8c2695df18b457750e98ac615742278484a1bf18c422f844ca1b3082c0c350d78c5a3f6464350d59d9a18f40f29025077541ce83981e2a1a3299476750cb9dd20ee2860c047214942f644287d2a16f1164540cfe106b900b6540873f0e7a1ce401650b18bba29f252bc86710591fce53281e284b7159c2ae8349068a096c3f9876a94a3318c22f8c749497292c39f873914a2295a857cc6f0e2a31c2528c5dd14a142b663c871518ed428e7f5815ca1432de441285a8a13b0344046509788023c4e78983b693e31cfc39c89f09707082c757418f98e600ac39f819518622e0c0c2834b138640840c75089836a06523b4c095054e12a43b4877501c142167ff8c76a0fb1b1c3648a6e9503409439f873d0e7229ec2ee8a80a0af31641c58c3ca09b3b3431d8ebaa07b079415e86f4a0770ee425e86f29eb331441c58c788d9b1b3436987d89e171bd463f49f78e761ce41ad87dd1fce18f42b683b90c5e12f43798c7e93e328944f889f69e070d241a2833f066e30341c58c009d8f0d241a2833f066e2ec41c58ba6944b409439f8739143e177c5124a5f86a23b1a52dc1190181277e39f873913be409452d85dd14bd21fe0f5887e971b0e2c5c64ef9a00a0dfa77ac74903c92e36785837e97072e3c63981a51861018e5ff8c0d1826082c0314b7b805602640ca8b8316f62ffc0d28c0c97073bd45c681a317053bd60d081ab18553aae15786c09cab04bc17c80c698cf1474625c2f3025d310e28884f6987f006c1ba4c11802a3e9a2d2c613217e175a12bc6a70b49085e03c8ac7042e095a5dac3850b75130e75d8ecd0c7a21ec2614217836e302410285811d763b340f081e7042d2e46126824b057a09dc7554ac1811e0224152c2330151095e2448bad1582122475d8ecd00f22b1c2c082571c1e082c0f081f11a7a004c1524ac789122eb45c8848904ae2b1c75d887b00f2392c3098ef50ada3d841028401187e06d45d7c28d03252e462448257158e2e445d6c40121a92e4675d887b1c96383c309820b1de92b1e8768488958312245bc8ea51d763b3412b904d1dfe3aec31e840121aa432c1dd48918ae6001a354c5450825095e354848900f2006c2c3834f000e011c12b81e703e205e40cd81b711221f240208d2e912302ac3e488798082342a12bc01b1d7615b47b0882f0c7a3b342c381e1040a082c86b8c0907aa0f7c1ba838504ae122c86e47c984163cb2354c48916f2209403c801b0b0e0d3c00387c903ce07c40be81790336011c02086a90156354430985a504d61a9c6aa46a98d5209ac30985a50d4e345a3e4c07900360d3c00384891d76209c40f8b79104a20bc31e8ecd03c2435c1ef912100821f240558d51215a40f41358d548f931aa481e90ad04d6345a355c8851f5d1aa60238d128987084c0f0448980f2005c04e428588b22f0204ec28500f202742c08ebb1d9a448c0f1428580f207be15e8aba83bb0ee407d805a837707c47fb409d83763aec31e83d9077215b47f39101013906ee03c80171d763b340dd809d06a607740f181f103de3b746a041ef9d7618f404e828509860ee20eec1ef104e207c5bc88631d763b340dd809d00f20af40ee8489049a093c72e825104ee1a9c34686530c57121c26ac45908a507761428ebb0c7a0ee425e80790b0e0af45bc88631d9a02740ee81e103ce05f422a845708de11d42438c6721b21bda0eecebb0c7a0edc1dc8527105e027421b86c503ba0c042ec850305c2040c16484d50f921f1a142c1ef104e207c5bc88250376027403c83d507be42b482b84751d7a35820f7c1bb013a42dc8838e54837702741a980790b8606ec2c090e8837706ec00b807883770a1404e81ef1d763b340f28ac7057a3aec31e8ecd105e44245bc88630ada3f9c0dd85c30d52164c355862a8d530af45bc88630ada3f9c75d882f0c7a170c35486ab87b20ee425e86fb0df21c4c37e85d308ae115424384590d12166c1ac46a980f20d4c2e18f71057a2de443181bb0392093c12682a91dda1ce439286ab0d4e3854625909706990a1604e807903de005c75d863d0ada3f9c10286a904e215bc75d863d1d9a20bc8848b7910c620940dd85c306a601e40e48489000e01046a186a70d560a1425e84db07761c441fd86f50c160af430881e30b4a208e0f390b0850b1bcc14284548dcb) (ReplayFast.packedGroup 6 0x3b4c02a83850b3204d47ac8c890ef61a9c2418c86826b1cec09a84bd0e721bcc2bc85c3061e0e4c1c7859b00d219d435685670aaa104c39d8135097a1ce437b82bd094a0e142cc894b104e15b43a4883b1dd21c6438e807903c6079461f81f1040a249c7838ec68e3b0e1482b8a35170d1c6603485290e5e159c2ae83d507ea1c745b38c5b0ba6186c2eb87190a060bac3ea471d876e079420082051e0e2e3a187c5670aaa104c2cd8069026a14a425280550e7e1cec3978b6b18be31f4793838f1dc22cd41ea85031f6a208418788950e3904d62cd806900aa00ac2b3855d0aaa04d433a8ed31912317c1c58393189e2e541a7857b1dc2170c1ea83f518fa104c7938fb50837081478342a180aa0e1422784ed0ef60e2c8a14191801a40420a3c349066e087439f8c4d186a31ec1ec820b14c104d62cd8069094a0e142cc873f0e761cbc1a48345067e0cdc0a3802f104e15b441d8ee90ba617541ea841b229e0a840f481f1026a0f641ee8ba7077614c42a78753124e007404b809911c104d62cc8385005e0f5409a41478b42166c1c2859903220f542e8814720ae1d0e4a5856d07b21d2477483bb134e1004624470598c20f6462841919de60e142b3855d03220fbc3bd8c1108b200ac39e87390d4e317c34d848708ee315c799844c832316842cd83850b321cfc4e58135a29e415a02ac3850e7a1cec362880500d2015436586c90d8e1c0c38286ff026a06443a187d31de6199c62e47d38e7e159c2ae83ef104e3c1458f806900561cf439c8459225e1a6c58d867b06be313a3a1c77b09061d0a3bdc5670aba3e9c1b8801507e91d0e7798c5c832301a439f873d0ace15742aa8b5115b22c8c27b810b021a0fd40778947130e01341888535028b047c455877a826b015437f8805070a1cfc39e83d50ba204d451d814513620dd20a2c349067e07ec7ec8880826b015440280690d921b142ae8555067e0cdc09a80ef09ee0b6452941358b320e1440283d500aa17442d0814700d204d4298814500d241f461e41458b320e1440283d500aa17442d08147032104d62cc8385100a0f5402a85d10b42051c12d82a1094a106c381872f0fa604d47bc814485432d941ec8b6684b740dc5e941478e7e0dd44d8914f132d05163628385100a01a402a86c90e061c142d081450dfe16640a3819187b2415a0a3c06900561cfc39e873b0e7230f462683df0cce047c897869b127a19ec596414587aa166439f8191127e453c08f83e107be30f209ac0550e061294397841b0ee21d5441086ff100a01a4364813500aa201403486c90e7e0514082810b12fe0c4409b41458b420f5402a86ff100a01a436486cb0d8a0e142cc873f0e7a1cec3a18a53229e2cb433d8acf225e199c5668357189904d6439889500d21b14015855d0aaa19cc3598327054e0a8439085db026a13c41a98f9e826b1cfc47d80b11529015640280690d8a1cfc39e873b0e5e15742aa8b5b094a096c2788b530d9a29942948a59104e2b6c077883b0ba6175420d850100aa25240828135131101560a382e900aa3e5a09ac145062204d2455c755026d220662e83d91899096e39d873f100a22cc015857b0b320e14017825b0d8a159c2ae833f066e22ac56d82d914863b8c1fa88811649290e1c28349068a249c0ed8355187e1d1c1ea8f69104d22ae39d873f100a22cc015857b0d8a15742aa896114ca2de44138b53104a20ec27b85d30baa0e14017859906920d1444089272166076a440cee3040e003c82b83df1d8d096e39d873f11661b141c2802b0e7a1ce434d857b11022b6c4b08a65104e2d4c41d912f0ba6096c82b892707be3b8c76348818e7a00ac39c869d06920d1419f833705b23ffc12281d303b200340be81c503fd201644088ab100928d600783749157166c30985cd0dfe172c4558a430d922d5c362873d0ace15742aa8349067e3f640fd8a3514320fbc3e684f094871cf439c8349067e290c0fd8fd916af1fcc63d48ab8e7a1ce42b3855d06920cfc3638a4300ce07fc1f7806111552b7e38a8688900b22042cd86c5070a166439e873b0ace15742aa913b2292079c30985cf16520fbc12d880509e22d5c36684cd12963aec63487490c7a3d92402c4590ace157439d873d16520fbc40283550f9a2b7c3a3894b104e3aec40f87490c7a193c63d8f658e7e1ce41db83b907f629947b2860a95bf1b14015873d0e761ce41a483450d361a748978b5714ca2b7c1228fff02fa074a8a4c73d0e761b142cc802b0e72159c2ae861322922ca42ec83ef105e0d5412d8ebb0d9a1d1c5ab912f0d3545261ea83d92292453e4028374a2931cec39e8a4106920cfc624914903f61fcc0b2862f0cd631323f9c94b1d761d2431e87f3134f1cfc39c81e1134e0eea8a6c3fb0c15452622c9149189a18bc327914b903e209a8a4c73b0e7a29041a4833f0cd2451e0b281fa9103166482b859b070a16648a486ff228e3174440848304b545264f1859b070a166489d882d1066096c22c864f1823120c62e480586920d14402425b869e304412d49e38c6e18bc4f151478d8a1cf42ae85550d92173437f8c5d0f9a13c451a89b1228b120c7d35143983e0614628513d8e761ce489e51038c5e440a8a0c0191f8544fe0d18186a27b1bcc37a84bd057a3d4289dc3850e7a1cec017859f0b3627aa89cc01b000d)) (q (ReplayFast.packedGroup 6 0x94424383fb0ae22bc42b9802b0e7e1ce42b38563067e0cdc3e6857d0cca16141d28455078e13ac00382d9049e0a34068911b1796181c0318087031e12940b087a30f19063e39f85670ac60e9439c800916f6249c0c789c31392177c4ce49378ae22bc419f8337049a092c16c80d100962c2a3e6c2690f9923ee1e384548f9b15c457885730ace157419f83370b121f34146824f05b213ac45a804b07f20f423e6c5730b7e1c1e02489248d5f15cc19f801908ee001c22a80c3008a3f021b3c4010bb60ec435785670aaa104c30985990c721cfc39e873b06920cfc59a8b330c8e18ec3248b2f1d762a441b3887b13763eb40b5820503f616244f883690ba22c3a187c73d0e76289451081e11d9a3aec31d8a2282b3174459d402d8e0e00b209ac3d51e2500b6357830f02b204d401685670aba0fd43e683fb1e2622be015873f0e720f7c4578bbb11c3170c303820522791f36015873f0e72182c30282050b861f3481588af8c5e2de43f98825216612923e6c7cd177618bc75d8ef31d9a29940f247cd86920cfc0ff873d0f9a07c450c904d03c11f361a4833f03fe1cec0f88a1a8e371bfc50d46af861e04d401685670aba1554209870707ea0df61a4833f03fe166439f85670ac60df4200900b11c21d0c1d6437d86920cfc0ff873d0e761cbc5d98b0d16d20df40f8806707fa0ffc50d86af14311c1e75e81588d5f1bfc38386a70d5e416c38d47438e7e1cf439d861308022ccc59a85d10c763aec43d87cd1f590df6015873d0e722a941db862d0fee31f476b869b090e0df2187c1351dce00b42cc873f0ace158c2ae8555115e0eb447d8743082631ec3098401161e0c3c7da48fb826a3b9c0ac83df1d7a2eda457cee702b204d401688fb0e860f541ef8375002a2eda3a1c8af0e8523ee39f85670aaa104c63d88e18c26100457648af915e0fec78948af80561cfc39c860b0c0a08142e18c8712c21b347b6474380561cfc39c8ebb154a3b3431e83fb080231ec7b286050b86321a0acc1351dce00b42cc873f0e7a159c2b1855d07de0e94457848702b231341ec8ae700ce2ba4309867b18f63f3464041598ace15741f785630b320e94015873d0e72056445587430c5a1a6c59647438e761ce475d87431d9a12f40f182bd14ca1bdc38248af805a159c2ae83ef0ac616641d28ee7026a22bc1a988e102b20f64455893711f522ae39f873b115524de01585670aaa0d2419b862d0c5e15ec59687050b863ffc209821d13be312247dcb790e863b5c1d9837c82b31cfc39e873b06920cfc5738aeb15d2213c324859d140a056454448e186a6158c2b38599074a0d2419f8c4d07b223ea457c5630ace16641d28349067e238462683d9115e23ee4278a0503f63d740ff48e1a22e3dda459c3d9109d22ae2e785d11609213e39f873b15ce173457547cd86920cfc1028f0914491dee63486351da631f20acd147137104d601685990e7e1cf439d85670ac60d2419f877b18be04d431a862d18ae31743e68fd90cd2199c61e83a503f63014128845903da056450583618b3a283209ac02d026a0fec3bd8c5f0b321cf439d8349067e2de44168ed7104a20cc4598c5b2082170c630836118ba1bfc3538b090ca216a43fd8251033605ec0fd8c0503da29021b0c02d0ef6317c5bc8ed7104a04d41fd88b318b61cfc39c860b115641042e18c61040a15b47f38ebb1d9a1cf439d855d0aaa199c22c884f0fb2172c2e6835900ce077c61e8361057a29943e684f11601213e1028c5f109e1cf439d85670aba0e040f281e11faa1b2c2e787cd07de2ca2459c02d0c2622ae03485a3109f19ec1c0477b826a0fec01690fb00561cfc39e87390fde3d3c34e82771ffe308c0c582050416182c62d4135805a1664015873f0e7a1ce42b38555026a104c62d861300d22ccc1508c5f0d36121c1be87e50fd2207443d82491f5a066c0cac2050416065461142a18cea19ec49b4135805604d463082a118461c7610c906e854300ac39e873906fe3b5c5bc86330c5e317c62e877b0d363f6413b84871df62a6a09ac5c31f4a308c02acfc5116500b602a813500561cf439d87390ace15541a48337109e0d4c2bd85c308261c747ff869b0542087437b802d13b91c7645585670056213c1a9857b0b3215741c98b8711f61c72455c5670aaa0154015884f06a615ec2e18413026a0e142cc873f0e7a23845998f27127a44741c988aa927b1cf439f8b3300d20d2419b802d204a0874146837715560af44f348e18ace155402a802b109e0d4c2bd85c3082604d41c2859907160e4c45589bb0c26238247dcee307e9238639d873d166e159c2ae8c49171e17348a789b3144201841fa48ab8ace15742008c49171e3af400783f506e9213e02a81350e7e1cf439d85630aaa3b4c24c88b30b8622ac5a58b4f0b96213a455c5670aaa104c4558fd491671cec39c855d0aaa2792455c5990e7e1cf4524861300d22ccc7938681158d213e2aa85631da6126409a873d0ace157442783ef20062c72427c1350ace157442788819d7a0fd2427c3850b321cfc39e914f1646167c4e6405580aa0e142cc85670aba3d641a78393172e003c1ba83f500563b8c2bd4805a03a31c23e9c60b18fd1dee015873d0e721a7238cc349068a0cfc19b81ed18311ab677a884e894b07b40f88b9e861f081478383f4826b) (q (ReplayFast.packedGroup 6 0xd8615085550ac6018c2b8911b1ffe126403e82570e7e159c2ae81f103da17342e88b1b06c22ee460b83e90b0a16041d28c4f090a3ca463b838b15e50d86150873f0ae207b412b802b0e7218d45bc8ed706c21b943024361824215cc8098f8d18250a862aa856300c615c488d8fff0932081403e81210e761ce4150877b149228c475d8ecd03be0af43658f0a854315c40f4c02b0e7e1ce488c407d8242018c2b8802b0e7e1ce403e82a103d2181a150ced30e76158c2aa8499149228ba0f4c73b00fa1cf452087d904ae018c2b885630aaa081488d8fff093228bc33d8eaf0c6210ec1468c81144e092c2c1857d0b0a424203ec12100c615c4015873f0e7a1cec39c85670ac6157403e82a10b0e16142c08c47074a12146398a5115f2181c0f48b4516820e1c1c68927223618740da817f10b2275c3d28932854304842b8802b0e7e1ce4460857f0afa0a843038ede854315c4102855d0ac6018c2428257024200ac39f873b0e720d241a2833f066e07b46098c1518021814318845f1682173c58b83bd0de62cf4868871880fb15c4015873f0e7216641b087cd0c0a181c1fd911b05421294022864b07d2005403e80728c9716642b38563074a192c0f68f028c971f64015873d0e761ce4584859d138e063434e864b15450a862b8911b0b32095c03185670ac615742c38585090a0e941508599222244ea150c7d900561cf439d873916122be4150859d1e5244cc4e347cd84ae0484031873b0ace158c2ae81ed1826161c2c28c49090a0e9463d911d08be2be21b0c5990242018c2b8802b0e7e1cec39c85670ac61f343038a7d0ef607b475d8c13105e161c1b085d3074a400445547cd8b3215cc2b8911b06c2129402287cd031a2ad401747cd8e761cf439f8b5b0fb200ac39c869d155a192e33e883c86c3166439f873b0ace158c2c383a5160a444401742578242018c2b8802b0e7e1ce463486050c0e0fec102825706c20d2419f81e703f607842c081670f52318c89d89ec86c3095c0318571024231a439c802b0e7e1814303820507f60d8488b8eaf03da302c2c38581188a3a6c63143618e76159c2b187d718d616642c18585074a3114605838b03da283a12bc0630e7a159c2b18349067e192c3eb8c6b0b32160c2c281fb074a31146058257071607b42e583611509192e0318571024231a439f87390056181c102873b0dfe445c81e8c7084af1cfc2b385630fae31ac2cc85830b0a0e946228c0b071607b4505412180c6095c32581210f9a1bfc49b8c6a8f9b048432580630f9a184c631858111f51f3612b812100c61b143ec90af0f9a192c0f385710aba15541a48345067e0cdc2e983d503e207b45d58c0b008a004c1e88077024613d249bc58511f707b460541219da624dc12b81210c2601a438a80630e7e1cec2b1855d11f624f42c384851e522d0249ec1210c26095c0348715107a192a47dc1210c26095c034871511f6192a49bc2570242184c03487150c961bfc7698c8111f7161441ec1ed182d048612b864b107a15f42c081210dfe3d12090c2570fb21c542ae883d0afa158c031857f090a18dc325873f0e763b4c6408c4f08be2d0441385cf024121563ec873f0e7642c4535483d84ae20f431c874b0e2a3b4c63b483d8c9631d42c288c08faf318c2be8c6a8f9b1cf401587390d3a09dc12b8063107a3a9485f862f18d643d42be858518c6405460547ab905e175a325ced304ae1b1403185710e760d2419f83370c960f543d18715215e1eac1e8804b008a0b645f981ff09a240b23d5c6c50c961e8c85787150fda1cec2b1855d0aaa0d2419f84f50f56320437f87b70afe1604627848508be07ec51347b798ee184c85f85d48f5715cc2c18c4f07c222d45dc47a380d2172c3ec464b8fda1cfc39e864b0e2a1f6437f87a30afe15f42c08c4d182a209c7908f0502ba1eac1ad47a380d2184c39e873b0e96160c2c28c47181a209c7908f0502c20d7c12884590cd5192e3f6864a8e9701a43ec86131d91192e41385a5107631dc2ec857d0dfe320212bc0630ae21cec39c82570de601241e88ed307aa32243d18c1b0e3231c464486350b4a31e42bf857d18a2192c643425784ae19940318ed319121e8c60d8c710c6a209c75d8f211d9a1c6442a874a8f4731c439f873d0ac615742c385850b0231442428c8718f2117c30986a7167d1d2e38c81e284af3b4c03185710e761ce42ae855509ea1bd4562874b04ae3ac415e80630ae60d241a2833f066e078c0f881ed17563e346054257857a1d2c3d182570b0a209c75d8f211d9a02ac0158bc3177e07b40ae906503bd095e15e85db00561f345bc8ebb104a3b340558be10f6e2f0c5f582570336418c0f247cd8b023aec76681e303da3d0a3a5c74b0c6a1e8e0558bf28e971cfc39e8349067e31bc3168c6b0afa161463181fb1816184c0f686af80d219d451d46658ae229a22dfc1a115350f1e364897486df1d2c525406386de15c457883370ae6018c3eb833f05b2159c2ae824f00920a341e7800722360fe40328efc86df15c457883370ae6018c3eb833f05b2157405a812f049a012400c8477123a030a05ac04507d20f3a031c0630ae6115c22983c7000e0dbc05a818f88f2114a05ac57308ae0f1c0038453002e002c05a858901b20a342df40638ae624dc03186af016e23ec48e4063926e) (ReplayFast.packedGroup 6 0x3c84774882f102e184c2ee8827076a12f436686f318f1205e3bd81e70bad0486017819b0242304c3ebc60d02bd07a601781470b0a066c22c81e9182607b44fd8ed483d3051c2c18585135611641ec856700c615741f781e90ef700bc1a4834503b61cfc50b8665894a0d9e004901883d3159c031855d028e160c1f783d900ce17740b8cf0d1da9051e332858703d200bc332816b0ace018c2ae8f8302ce161c0a3836718920f643bd87cd0b3605c23e6c73d0e762ca42e68a188efb0f6c552436786ce051a3bdc73f0e7a1cec5928b230c922a2a0a3c56700c615743328f830b0e00bc63d877b0c2606d40a346438e7e1cf439d8643153218fc5ad477b8e7e31345c9861307b20e545734665805e0d241a281d30cca1f343bd877d18291f3663a862d21091df60178349068a074c33291030242066c2b8873b0e721dec64386f30dea12f415e81ed21aa29723bdc66506ce0482332c665182630541b38c0c8ccb07b44138f2120f200ba1b1c0630ace15741b183ee8c97177c14b46438e7e1cf47a443bd9d7a2ec21b4c1ed142d01f67cc8818805f00bc031807d0ae21cfc39d87390ace158c1a4833f03f60da437a82bd0c96409432681ed06da077c3d38ecd1e42100475d866502c2190c1de8c5c8ccb1ce439d857106d21bd415e807d0c964094031802f0c9a07b40ef8ecd08023aec19f834903f60db439f873d0afe160c7778c5d0c2618ec51d464d88023012325c02f067e0d240fd80630ace1554209807d0e7e1cec2ae864b14462cd430985cf16260fbc2bf88c08c9700bc19f834903f6018c2b38555082601f42ae864b0ba2402c1f783630afe26ec460464b8e721cec2b883690dea0af437984bd005e0cfc1a481fb00c6159c2aa841300fa1cfc2ae8a25143e184c2e5900b07de15fc4ed4369805e0cfc1a481fb00c6159c2aa841300fa0cdc1b48c0503da27c4890828d04390ef62be83a51dde415c3098a0a86db1cfc39d836c86d301f4200836886db1f642ee8a3c86d300bc19f834903f6018c2b38555082601f42ae83bd144a2cec38c85d10dfe402c1f7836d06c60da44dd8816877b00bc19f834903f6018c2b3855508261cfc39d83bd0e32288c50f85cb052d0ef61de86cd12c23d421dec4c300f9065677b8633109105be13b8b9b108d02ce3198a5715bd00be2b380630aba3e0c2c085850b0e01f439f873d016630f462e8c590c260ef401785d1032a18ec3218a3b02de2a5a017cc590ace158c1d2802e832b018c2c38c3d0ace15747c1858518ba160462c8613077a15c4015873b0e72174437f8c610dea0af475d8ecd032a077a1dec73f0e7a0d8459189cb0c76191c2d0912c816716042c3807d016607a662383d90ace018c2ae8f830b02161463a873d0e7615542098eef16260edc78d8b10816716142c380b307b20d9c62640b38c26159c031855d1f0616042c3873f0e7a158c59189cb0b420e94573407d80c615c4015873d0e761ce42b3855d18b602cc639807d18fa1a6c0f485870b0a3e0c6248c7b07b20d8437f8c7f0de61bd425e90e9057a0ef42e69026877b1cfc39e8b230c8e2c521b0c73f0e7a1cec59289cf0b3a2ca203bc043024601da0f4cc1303da02cc609836118fe0484639806318b61d9c3be84bd03d23bcc75e8b0c86c31ce409085710e761bd412bc2bd02af07b47fb407d816631cc39f873d06920cfc12b85870b0631ec353807d02ae17442e581fb1475055e12b80b3024231cc2c38c13104e207c2c18c7b0d4e1cf439d89eb16be055c4d58a4080fb02cc639812104ae3aec31e858318f61a9c39e873b00fa0d8c1b08c7f0dfe44ec584436180c6316c2b8873b0e7240ea03ec0b318e6095c2c18c7b0d4e161c39f873d0e760d2419f807c84af02cc639812100c6316c39f873d0e76159c2ae8c4907de0f640f4858518f61a9c59489cd1646209c2e6859f1e0a28641ac816f0c9a2a320f4c06318b631241ec85670aba0fbc059812118e61cfc39e873b182616244138f211e0a3b541ad8459227619ac128878b02be17342d08b228243018c62d85710ace15740908c7b0b06161462483ef07b207a203ecb2900fa2c8a0f4cc490ace158c1a4833f074a44740fd8171909e2812090c6310c5a18bc6348c7d18fe3ffc7e28c308167018c62d85710e7e1cf42bf857d0b82312463d838507b227da03ec5cd03f62862031c07d04ae048403185710ac615741a4833f03f6161c2c2858102ce121405983610cca07a479d40b380fa0cfc1a481fb0aba018c0b881ff0aaa1b1405990ab09e90d862b3856318a2321c63c845f074a3d644de40b38aba01f419f834903f6161c2b180630b0a12140b3858104ae04842b8802b0e7e1ce42b383a50166181c6248c7b18e6447422f89bc8167158c2b3807d067e0d240fd85870b020e9412b863703fe01142b883d107aa059c2c280630aaa446c7ff849906c21bfc6408c75091602ca1b0c07d03ce0a8685f85d880fb3b4c09085710e7e1ce401582a10c0e018c3bd807d04ae158c2aa84991492209c78283611456172c50983bd0afe15f46248f3718f50ef639e8a2d0e7e28ac6398b590b36281a1b0c73f0ace158c0f685cd1826161c2c083a51892447457d42a180fa095c03185710e7e159c2b1855d22363ffc1508361091607b42e68c170b0e16142c083a5090a3ca44d0900315e9)))) (q (q (ReplayFast.packedGroup 6 0x12f40ac82bd14ca1bdc38c8a2503c105660f2815903c5190e24382771535186e0f88bb88b5f1d240f141218b5e00bc0168c590242006455945af805e04840168c5915660d3c2d78379000e011c5e984770156315a2d7c02f024200b462c85670aba0fd475e8ab286c307b483a412182420814611802f00561cfc39e855d0aaa0d2419b802d043a31642dc85b71026066c1c283fb030e41043ce85c31ec20e0487d84871faa115c0e284f7061f011c8114121984600bc015873f0e7a1ce4090802d18b2082c2dc85b718b6066c1c286070c16170c1fd8c6106fe1fbc7b08f4f031209dc34e8c5f04b718cc2b64121984600bc015873f0e7a04840168c590b72066c0c387991d9a2d1c5e98185203e07920e2c5670ac600cc557816d9d7a0e9a090c1210ace15542094121984600bc39f87390c160fec016881318b1018e56a80f3128500be031812102da317c2b8873f0e7200ac0178607040a18141fd8fa51d3a308a0b6c12100c61ce439d857102da1bd463086330e7e00ac0178607040a3e943f08c2282db04842b8802f00c605b47d289a5184505b603181210e7a1cec1a4833f18c205b42c3857f0b06278c6028c5918ba1bfc0e281fb03da3ffc4da8a40838b018c09085710e7e1ce4015802f0c0e08146118efb1e5905b6031812118c215c439f8739005600bc30382050c0a0fec39e8fa518463a7462f86331e5a15b40cd8f6106fe0e142e09056824315c439f8739005600bc30382050c0a0fec03185670aba44f409083d51f0605b2090c5710e7200ac39f802f0c0a0fec3038205227a0714090816d852e0edc38c87fd0e92079453289611de504860e285710e7200ac39f802f0c0a0fec3038205227a0484031825b0e321c140f0801502da1ebc1b08bfb1dd20eec2678f7518e1096e19f8349038a07ec09085710e7e1ce4015802f0c0e081430283fb00c61cf439d82dd061e160c2be83d90f46096c6238c0313aa42ac0f68fc9147a29042cd8a0e861f0c3c2bf87390ae200ac39f802f0c0a0fec303820505ba04840318573116a096a187c7390ae200ac39f802f0c0a0fec303820505ba0714090858902da2efc5f581ed0c5e1fca16ec4d3058e3d420e2c5710e7200ac39f802f0c0a0fec3038205227a04842c385850b02004c1b082dd00c615c439c802b0e7e00bc30283fb0c0e081489e870502420d8439d83d90f4631344ea862f038a2d4c2e787f2838b0f64090806309a6133412d81c518890b762b8873900561cfc017860507f6181c102913d0bb61cf43978297076e019c0f387f50ffa20ec3a481e505ba0c141878b6d18f2321c30d81e90a521c7c44b90290d620d8e3e68b22861f0af4532830e86c3018c2b9855d0aaa3f2c27b430f8e76019c59086cb157905b619f83490b0e07ec00a8076824315c439c802b0e7e00bc30283fb0c0e081489e816d0aba1554031812109ee159c1fa8361061e0d8c0f4430f82da0c3a1b1c16d0e7215c4015873f005e18141fd86cd15490d862b8873f0e7200ac0178607067e3eca0f4c73f0e7640320b6c1210e7215c4015873f005e18141fd902b1eae076c1dd858307be2edc31789a2824304840ed858302da0f7c5db416d83b615fc39c857100561cfc017860507f60f7c4578bb08243048403185670aba0fd40f4816d061d07a619f834904061cec2528a1a82db018c2b3855d07ea019c363816c8243018c2b3855d07ea15c439f8739005600bc30283fb0b0e16142c081db00ce04840f48c75190e0d843638aa483d30d8c0f4437d90761fd21b1c12100c6159c2ae83f50b0e076c1b086ff061f15c439f8739005600bc30382050c0a0fec5dd81f1052d07a62c381db0b021ce42b8802b0e7e00bc30283fb18f218bc55241db86920d1419f833707be0f645d3416d8e7215c4015873f005e427c302412182da15cc7e1402f83b600bc2b181210b5e159c2c383a483b7048401785af06c60d241a2833f03b607ec3328121005e16bc19f834903f60d140ed836306ce158c2b38121005e16bc1d2858300c61554209833f069207ec1a281d303b60d8c1c2802b0e7a1ce40f489f1031a1a740f485670aaa104c19f834903f61cfc39e830f06fa316462e8c5f0c261a9c51d437d87be2ec43a18bb683d3159c2aa841318b631cc1be8c7a82d707b40b3c3d91509051e14680d2824300bc1a4833f0242059c0fd412180c6048462d802f0336051c2c385850b0205ac62e8c590c26190c413881d20ae169a0a3c063024230140f6802f033605743c78f211d9a018c62d85710e761ce42b38555082628940ef8827057a258437a8c60824300bc0cd80630ace1574090857f0afa16041f781e9067e0d240fd873d0e7631ec6098c4907b207b450d8147143107a60908581067e0d240fd856700c615742bf83ef03d20f6418743b582ba0da61db8ee90f210c3e033873f0e76159c2aa841320163f941b4864c83d304842c0833f069207ec2b380630afe15f42aa8345066e300462681ed0826100418741478c92191c5474121828e16142c181e91826048462441e9876a184c0f443b5828e16142c18c0d0242311a0f4c02f06920d140a385850ace018c2ae858307de26ac0ed833f066e1dec1ec83df06ce2e9a090c1470b0a159c031855d0b060fbc1ec873d0e7607a433582510242019c017819b0ae21ce40af87910f1e) (ReplayFast.packedGroup 6 0xf541f48bbb03e207842d282051f4231fa1a5c94b0f260d8c1a58c7886c700bc015873f0e7a159c2b185b90b6e066c1d381cb04490d2e62881e9190e2de4412856d1fce159c2b18599074a0e2c0138351005e00ac39f873b0af6171463f86130b462c14323835c844b306c38c815c843309dc3cf41e9805e1cf439d8fd90cd2306c38c886e83b700bc52f41d18e7e1cf41b141c58a6a0c447dd41858bba192a0b6c88d0e3d059e22784f282b318b4244414b813200e209cc11f01261d3c3c04121899a3bca033c73f0e76019c50a8a370b9628ca033c1e70e7e1cec75f81e880ab00bc7734033805e2642018c1a5030d00b67b98ecd03c6174436f4027805e00ac39f873d0e7200b4013817f00aa00c463c8033040a3a7c30583fb00ce1fdc31e8ed70706121c34d8ba918ed019e39f8033040a1ce4013817f005e00b40188e9f0c160fec0908159076d00ce017802d00aa00c463c802702fe04842b3855506920cdc0198413043a3bbc5364033804e00bc016803100aa31e4033802f005a00c402a8c7903ca00cc4b089a280cf00ac39e87390f521d24752818b04ee1a742a54033824200bc016803100aa31e40ac8f64806300c402a802702fe00bc015873f0e7a159c2b1855d0aaa0d2419b85b90b6e072c09c819b070a0e9c27b8033040a08740c3879d1ec20e042438fcd00ce115c4df406786aa1d1c7964035858e0792019c0550062159c017873f00561cf42db85630b72072c1d3873900660fec30585c9219d00ce017873f00561cf42db8385226e048402a8031027200bc39f802b0e7a16dc2b385630b72072c1d3863d076e0eec75e8f5680630cfc1a481fb004e05fc017802d024200ac39f873d0ace15741a28031006a16e42db803303a200741d083ef06ce076c25289ef11a6019c50b82250bbe108430e8857012900d6018833f069207ec017802d0e7e1ce4460803507f6182c7774035804e00bc016805518f205fc09080351d3e1fcc4b081591dd500d64fa829680630154013817f005e00b40908349066e081410e8031006a230463c82970fe60f6474e8746806b00bc4094031804e05fc1a48337043a0154017802d024200ac39f873d0e7215742aa834507f618142bc803509e2052c769834b008e001c0b385b90b6e00c40e841678aaa158c24c833f069207ec4608c6318f226842668a28806b009c0bf8349066e08741028055005e00b40908035118231e40ac81e10fe61ebc36690ca806b0154013817f005e00ac39f873d0aba15541a483450b7216dc0e88031040e0d2c27b803482970154017802d024215742aa84f1006a23046318c790c6e1fca01ac33f069207ec013817f024200bc015873f0e7a1cec39785670aba0d142dc85b70066074401a83a107de0d9c0ed84a511a623cc50a806713fe286450d8a170296106411684a9054e149c281830505c21f5202ac02702ce170c02a4167804e06140bf85670aaa0d2419b8413043a2d1a019c02f00561cfc39e8349068a16e42db803303a104e6023802f00561cfc39e85670ac616e42db81cb074e0d3c89c4027824200ac39f87390ace155401383fb0826238409c83690e7a1cfc015802f02da16e40cd802707f6048461d8aa91566306c75e902b076904e61b4802f0e7e00ac39e816d0b6e16e42b38555004e104c1a4833f0d8a059c5548ab3043207140fd8ebd2182159c2ae83f50d8a048439d8555067e0cdc16c84f7027240cc7ab902c82cf00bc39f802b0e7a05b42db85b90ace009c090856306920cfc0b381cb074e0d3c75e801b000e07fc0408083008e248a1b4c02f0e7e00ac39e816d0b6e16e401381210ac60da455f8167002601040e58fbe86d300bc5548ab31d7a12920b6c027005e00b461585670aaa104c015871c82b304841ec83df077a311a013c02f005a009c615816d02b20da4017802d0242159c2b1855d06920cfc1f783a5188e0f64508829715c607fc1028f07124d0da60ac816d0e7e1cec2b3855d06920cfc1b481fb1446287c2e5888114210566017802d0e7e1ce40ac8eee86d300bc1a4833f00360da4808864d9d7a07fa1b4c01b005e159c2b1855d075a22041ba416d805e00b40f388c103e22ec400990111d7a159c2b183ad005e00b4090855d07de311c49388b2804f0484017802b0e7e1cf42b385630b7216dc013816703960e9c0b68ebd157d05b6013812106d20f7c5d1873d0e7e00ac01785b902ce072c2b385b70ac605b21b4c0270e7a1cfc015802f0b7204840b381cb0ace16dc2b183a700360e1439c8369040a182c84b8c3086d304840f082970f5e10047748c31077241042e18c3b099a134c61382071785059e017873f00561cf42db83850b72066c1a4834517fe07440f683a102ce307a013c73f0e72009c0acc2190c15009e19f8349155207ec017873f00561cf42dc8159004e19340f68d2713e1009e0ac8121005e1cfc015873d0b6e0e143b78aa915660cfc1a481fb0b72066c2b3855d171e304c1ff81ed02ba41d43c6878f031a1d64766802703c2078c0488ebd04460c04107909d07ea2c343da8a1300ce2864449867b0e410566017873f00561cf45548121067e0d240fd85b903361cec0ac8c1303da287c511815d0b960da20acc121155205643f4802f0e7e00ac39e85b70ccb0e141bf4159867e0d240fd873b0e723b3431e83b70776)) (q (ReplayFast.packedGroup 6 0x1caa325c38d06b519262b585a88c8713a422b4345895a0d1231dc3130c370aac2e4c23705e200aa2dac15302a200342da4147829a05440a345b5836a00da2d2c017029e05447c045a3829e054406145798716169c1bf856b9ec220da2b3c4ab0a7f14fc0ed45638b221c8c34d455d9dae1d6475283810052062424380dd04ee03622aac4e907a1152e1ec83b689773a9476b83810cfe0622252c4af0d8112262e183c98b1610721e2c49708a50f0615c85b4877f06942d4883903110ed620e8710825b04b41b7c01101810db625d86c286d30bec2bd85c30e1d0d8e2bb85730b710d3627484548697144c28c8454804f009c6124349804e4202167c027059d0d160138b5c867f009c5a14225804e3eda0edc0270ad500ae1a68027804e00ac2e381da83a30f540b2c3fb079d056e8a58650819b018c4c1406781ea24c202ac5c50af500ce0b2824a805f21242f5402b82b6009c1a8802f00561cf439d80670af6171402a80330dfe31ec3348fd904a2089460980af8e8a0582019c05500ce009c0178351005615ec0198349067e07440fd8225015e009c39d8a03019a1cec50d80270b8a0d140088bb307c200646244345804e012c19bc351000d074602a8067004e00bc1a8802b0af600cc0e881e71fed074601385c5005e07441ea8ef1054107467ec8c7b005e1cec0e88bb32026286c0f183e10f4e312440f801b06f205f422c82510ca90746013806986a23e3202ac067004e00bc1a8802b0af6056c1a4833f057a0934034805504d207ea02ac2bd004e00bc1a8802b0af61714810804b02b6299402a822511b6404a02ac7d9049a009c0178351005615ec2e2803302b61cec81683c109d631a41348251004e00bc1a8802b0af61714609805518f6074432a8fed10bd0746017845908be21b4624406994ca009c2e2873906920cfc37f86cb18f601a44ca8fd903a102be1ea82a080cf009c1a8802f005615ec0ad806714ca02bc37f86c900d217340138995077e0cdc0198349067e0d2c7ec83448697056c0198349067e1d2c554834583f6289458143378bb6056c019802f00561cfc39e8349067e0cdc10e89f103f63f643a58c350b72082c4e040af82b6019c53285db0066009c1a48337068a02bc10e8369077e3d8c0f38b02815f0d140ad806714ca12f4015873d0e7202bc58c834a815f009c1a8873f0e762b6c06680491f8604ec14680ae8697056c3ec87150066184c8568aa9107a2c0a1a2c15b0fb21c54019802b040a082c812906f00561cf439c8c390d36121c76d40678bb6056c0138351005e00ac39f873d0e761ce41a483370af60d141a5869d1ffe09dc10e80671fb20d8c1b483c514ee177c5a94369967621521b1c15b0dfe1b2c7568c3480cf176c1a4833706963ffc10e873d00561ce434e827702b600bc01383510af60d1419f81fb00ce27c40f68bff0416062c42a86cb16910d2e0ad802f004e0d44015857b068a1c5439e873b06920cfc1a58c1703f620f40338a2506c61bfc3658c8103be19a43d382510e810d8e39d836d14450d2e0ad83450e2a176c019802706a21cfc39d8349066e3f6464086ff06962d4c1e483c51676215410e8aa90f6e001c009861a8697176c013873b06920cdc30985df0bba42b4554821d14d60f1453b43458bb6009c39c8349067e0cdc03487d9132a17341df83c1166228e481281fb14f23f6410e8aa90e9507460fd85cd078228e2019c15b0e7a00ac39c80330d3a09dc34d89610c6e18bc366802706a200bc7ff857b1ea617140e88fd9186a31ec105818b1d3a1e641fd8ecd10aa077c36385cd00d10746013802f06a200ac2bd833f069207ec39e873b00ce0744112836f048a19a47a24225804e171476f41d1804e00bc1a8802b0af6171439e873b13e231a463d86670cd2113c1228a0080cf009c1df8066806718bc31987ed00663202033c3c500cd056e0138351005e00ac39f873d06920cfc0ad81d118f2089464490d70af6171463f871903f6184c35742259ffe30ec39e802b0e72056c34e827703a231e40138351005e1cfc39d8349067e15ec2e28f5318fe184c105818b14fa29ec3cc863b10f6321c2f48fd907f61c640fd89f083a300bc015873f0e7a1ce42dc85b703360e140e8822519123ffc34d869d0c8630ea112c15b0c6a18b440241d1805e1cfc015873d0b6e0e142dc819b06c62acc3c68c3b1dae3a941de81d083d327441ae415b805e00ac39f873d129615b43c98f4f1ec2056c63c85b90b6e066c1c2837f07f6074461d8aa90449074639f8739030e082c10287d282b70d2c5bc88250ada3d8475d882f12961e4c013802f06920d1419f83370b320da41da83850ff6056c60c81d103d2184c63f85c520820ef61fd837e83d3169c41185d683a30d241a2833f066e056c60c859912961e4c1a58369076a1fec1c28b79104a00bc0e885a7033619340bc41d186920d1419f833702b630641b4834b005e16640f48c8712961e4c1da87fb06f211642b38563075a20b4419802700561cfc39c86130b9631fc32a85c504a2181c0bd81b52235056e1b4834b005e16640f48c8712961e4c1da87fb06f211641c28b79104a20b44198349067e05540f681fb02b641247698c8882b71cfc39d81d1142e286c2ce864902b50ed60178375187e003c60d9095172d0da61a5894b0e92009c015873f0e72) (q (ReplayFast.packedGroup 6 0x2804404801f228e26ba078c8ad02a223e40a988dd029a25b40a78311061a0c243b98769149e2a74079801d003e06344d740e3845a1dd2070c22d09520a9c17680e102621dd2070c50f0842052204bc0df01ae22b40a888f9029e24ac0a988dd029a25b403385650686050c19e855f0202025c1518299053e26bc54e8a8701e203f45688773084214d407087110d7e0f040318673156e143c25381c481c3054447c814f125605344b681430c72197432c8acb00c6142c25186b081bf035c456814d12da019c0a7833d0ad2157c1a387370e621ccc5b78ad10ee6018c37186271f6217bc1da409781ae0b04080822902a223e40a7892b02a623740a6896d00ce15941a18143067a157c1a3832d1f5e1f3c3b6877701c222143d08ab701be26bc00f80e3159609f438886c300c616642d881af15a2055421085cd012e2804026820281bf035c16081010452019c06f42c1915a05344b6814f06220c243b980fd153904060a780d7125605344b6833d0abe0b941768a870202018a06fc15111f2053c495815311ba05344b6856502860cb47d78777110a038455b83c104fa2b2c25180de81c31ddc25380e084fb18e432b80630a1e1c2a114c15311ba08a411689af01e22b42080c6590e2103f62b2855706860cd434986c11266319207dc569068e17cc31340e18042038206bc0f701ad03d619e8347228d03ce2ab83350dc6238c49940d7829a053c07e890a819b40bc3de827c80cf155c0a6833502a21b14066872900ce1a4c34880d680fb2064406848c80cf03342af833d0d8a1c3c0a6814f01e6019c08080fb0da22442033c6c50aae0cd439486730e56054c0a7852f0582019c19380f5117a108420c892d0be224a2033c2c509520a9c2af833d0d8a1c3c0338733099613140a98143029e15a41a3807d104216644398fb10d661c043ea832901ea22f4116892c8653054c0a688c5045a25ba160c55f067a1b143878067058a155c19a872b0e5219cc19482c08a5f05340a7897101ea24ba033c14d029e019a194c153029e0c9c07a830d117a248421085f312590c9e0a9814d118a108420c896f0be225aa162c14d029e054447380f511d50b061938329099613140a184a9104221cc2d940f38d8a155c19a80cd0e5219cc2af833d0e1e15a41a381510a5e3ec438180f315aa23e456982a709521a643bc80de81e7054c0a6814305820b1447680f31302260c46486b512fd1c0e0a98143029e05444958943128222fc474893f05820b1435ac733054e12a411690290d3321d42d9c6ff0d6514be3628557066a033439486730e56157c19e870f029a053c2cc85b305820b14381852f128203cc4c0452f91da19cc0a98143029e1cd415384a90d6a21a443888750f7a214c814894900fa258407985330a5e22fc49c893b04fa088c3018699123d25862ed8153029a232430e822312fe17cc4b149498bb6054c0a6894901e6232430e841912fe17c44bc49498bb6054c0a788bf0c3a106449f85f112711c0e2af833d0d8a1c3c0a6814f12921c0c4a1494981e6143c4c148ed829a053c0a888ed01e623a203ec735054e12a403e86b48b67176c0a9814d0286053c0a8896d11ba2b5449588f915a61ccc28782a709521ad4438887310a6187456885f1158614cc20c882081e315a41a385b31f6103360a6814f0ee6157c19e86c50e1e03344a4814d12da053c078892a819b05340a786d70d9603324a4c14d029e1b24033c06712e5251e5e783df173124f6165824c926f0e2c7bb49338e5212243964931856a197436140a9847202a2493c3d108460f4a491c00f06e523ee412878c91e7161c23b886c91c3116406448db80023f3a2a4c5490e512306135866e916715c433382b50cdd22be12682a9049d22ae2e390548c370c4c0be861b1709159e211834b08ae159c22a48938b8a0f4a446c2d30516093a440c0091db921be03a885503f5217e0f9815c90ab054c0a7801300e1213e3918fd2909309ac5c2483d870a066c2de482382a6053404448179ec21992409cf5f02b920161c681a115091fee1c68b7683070e340c147f38d7219a23f6c6ff0c5e0a820c1c01103051dd606f87750f9d1f66176870a8f9b15f435c85bc8307051c00c8ba50686054c0a6833d068e0cd40a88ba10f9a00fc5b880171f1e06843f687f30fb2060a3f9c14f02a21e743ca8fe71e420d740af845904a203123f6c0010fc3054c0a687d28fb309dc06947d3840a021a3e6c343068e005c59c47b785620aa40cb47a3872a1a9c1ae873f0b511e061348ae082cf144429b81668403092c177824e83fb07f419d82008ef70d0419c82a903fe05d23b7c005047a08c4045461d845a108430e4759895a12623a7c34f06a2147c1f7418d855608c40c681d88e97125429e84568e8f0fa478c47458aea1d0e0cc81970496093c18a82310562099c015474183ea07dc015473f9fce20da39ec3df07711cee2e2840f079d1ce625786ba8c4b109c312472f832e0c6c15480268e43161c0bd471d8a2a1c3a38cc53b0dde1ca2382c605046b183c11a8fb0868b14dc1a246cd8c26175a363c3db06b51ac685e870a82e30f6c0b841c7801a071c0bd46af872a0d6a298c00d036a1942185c53106161f5233dc51903b519460bc82f702f50fde0c881b50ade065a1f9c3f70ab60fca326c69d0d4612bc36145458a8a) (ReplayFast.packedGroup 6 0xf541ec8bc706f2027423a863517ad047e371814d0ad2047c7b8874f1139047e0a9814d01e1035e026855f067a1c4407f8153029a255c06b88c281ff079c0f681f1177a2e642c280131ecd03d6371855f067a1c442ab8153029e15a419a8be50e5a184c5ef858d01fe03d40f381ed03e22ef45cc8f710e9e01d207fcbcf07b2433c5e340f58ad2047a04bc061009e0b7c07e80fb00c6007c2b480970df2171c07a80ff0b96047e08080410d52208a080c14d067a15a42af834707ea07fc4aa40ff82a6053419e8347130623344ad850501fe07fa07ac2df02a605342e681f11306233406bc5050271025e06b80fa809f03ec04b85c30df2040407d809701fa1c8c0a68153118a226c0318061003e053c089856506860cf42af871101c22f7c36089710b3616744b3894f00ce2e64028804f12d1019e2b28153029e15a44a283a4809f05340a988c50ad2157c026804f00ce0fe44a8858301ea19b2080c0fb01fa025c3918063029a054c46284210c220ca40a888eb113625b40a78113003e15941a1833d0ad2157c5e781010e2203845ef86c112e20a9c254859b12ce04c44b483f5009a047a098c5c3029a0ecc1ec896b178e17f43a6411f829a054c462815111d615942b488fd0759040607d80d7012f01840a6896d0a0a054c462889b01fa03ec031814f0226007c2ab85690abe0cd45f2872d0c262f7c04b85c70dc625cc17685cb12d20fd407fc04d0271025e19e855f012d03f607d806300c2007c0a6814f0226405c37d85c701fa03fc4ba40fd829a053c089801f00c603ec80b833d0df6171c0308153068e0b7c07e850501fe233c09c804d009e07fc4ae40ff97ca17745e78153029a0404463882300822e644a380fe8203155c2b4841281ff013c0c240fd97ca155c0a68569130a1774209897881f7007c0a6814f0226155c19a8bf701f603f439580ff0da21b2c4c240ff878e25b207ec14d029e044c00f8bf701f61bfc5f480630b9a0cf41a380ff020225b444d895112be1b2407e89748203053419e83470da21b2c450895712c6261407ec5ff0bf203f207fc14d029e044c00f8bf701f61bfc5f480630b9a0cf41a381010da21b2c4508957130a037c07f8978820305340a78113003e2fdc07d86ff17d2018c2e6833d068e25b444d89510d92037c4ba896b01ff17f42fb80fd8af616140fd40fb829a053c089801f17ee157c19e870f00c601845b1898312e6141436b82df0db2263c07d82c3029a054c466822d02860cb43c1811f009e014415040fb82a2053447788a505320a9c4b280fd1319037e1028153029a0fec0464063803e05340a7811302a60cf42b4855f068e018c3878bf701f6189c07f898312e61b5c06f898e81ff0d1c2b4814d0abe0cf4031870f003e053c0898bf701f63ec43138557066a1bfc5f4810112da226c36480ff12e904062ab814d066a1b4436588a1130a03fe39485ed11c503ee4b7897f0da22622031c10101f605340a7833d0abe054409885c301fe06bc451897b131217f40318710835f05342b483471f6217c444f80e112f905263c1811c8263040407d8061003e05340a781130ad20d1c313897b02621bf437c85c70d5104c65f2814d02a615a41a3862711961c4c0a785e5108a20ec2e985d507aa01440f380751731040607d814d0aae15a41a390170df6189c2e3841312f503ee030801f029a053c08985690abe0d1c1fd813101f6405c37d86270b8e04044bf40fb87f6054c0a6814901f602320a4c3fb02a605344c486e3011a157c19e814d13121c440a988cb114625fc0a88713029e08140a48be50bfe018a0a4c3fb02a6053c2f388451076174c2ea83d500a20ecc0f383cb00ea343a098c3fb003e05340a781130ad2157c1a386fd01fe189c4bf86f90b8e04065e783b312ee0fd4020882281ff1bf406b40e39ef20472030c01f029a053c08981530ad20d1c481890b1132018448686271f62038448886d117ee1bdc06fc0fb0be20232030c14d029e242c4818113003e15a42af80df01c6244436885cb0b9a2fdc48288ff0dee1be42e383f500c203fc1fd882281ff05340a785690d52241a071c14d029e044c00f80df17ca184c5ef815311721084116889902a22394485890316c6050c19e855f0e1e1c4407986c512261bec18285290bbe17742e38bcf0986038c48086590cc6243c48484a90cea13fa071c2db053e1f2a06fc14f02a6053419e855f01be2444387901701c603c62ff85fd0119038e2af833d0e1e170c388814f029a22640a8806380c6197c06240df829a053c48589030226007c37e86d117ee035e2e186f880c719841b4401f80c6040c00f409791c61c4437c4067829a054c462814f120615a42af804d00a21dfc4b44063803e05340a7806301f2240a031c0ff003f05340a780d712da007c568806306220c343b980fb149d018e0a780d7125605344b688ad0ad20d1c00f8ad10c4e3ec4070806305da143c2ed815111f2025c56984a9054e037c0a988dd00ce050c07187730a6a1c7c44a8897104240a420c8223158617d452740e38ad20d1c313815311ba05344b6814301f617c45278ac3044614cc20c87d481c30cf42af870f09121c4200fc15101ae23e404b8ad309520a9c06f814f1256054c46e814d12da050c19e855f068e08b421080e100c61c3c38880f101c60b94174811b150e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1caa2a8c2510aa11b2e41d85d48d931a9484945b5905a219c02841918b6a064235ac6b90cd91ace25e83cc8a631ae434d41b79ce218cc73741918a6242240da8191032e05ec117831b0f6e00aa0bccc09036e05ec39781788d630c6439642b58cde199c15a84a48d53094433746999b5a18cc6d746039bea18cc6fb45458c061512348c62d042d19d67b785d68cc307b40f0465fa1d6152a32cc8fb0491195e3c2880a8cab078430dc2050c1117fe27783d08bfb198437a45f98a560d7a2fbc4370c6a085a2fac09900e116ce0d1820b0b6517ce15786c288071dc43ff84028be317cc2c085f08be717cc6b945e58bca16042c28e748be715f46bb45f18b0a36ca2f7c80708c917b639186f4877b0ef478345e59bd215f46f245df8b0a160c6b645dd83e2078a2e8cd550b0a3482233c46700b517361f081f300b5172e39186fa8b83068c42f45b99aee161c6ca45b3902644fa2aac555104d16c611d8fb0835b3a640d687a510b116761f08a448b373df46cb402d858e00b22b3c1d902e915567828a448a7f0e3429f45518dfa13120b2c3d502ca0dfa2a4c6a50b5101be04c806e84531bfc114453f9df2192a29ac38b197514ce1c6837e8a5f11ec1cf89228a571eac3ee4529871a3cba079c5e901e644fa282c233005508d62b8856f0e4608d40a24025810e024401245038246030a27fc2b50d8513ee7f080fe89f3053c0a9806e89af18442e044cb8336057a262c1610bb220bc3c744bb8dfe1b7a254c31b049d129e12882e487cb0a447ef41e9871a07a214fc3e5053d128e1c687c0891b134c779444187a6249c29f44198e461bca202c151029e03021f5c7130db90f1e147824a8783082c89f43b5890e1b921b6c2c71d450da618982d886cb0e341ae4337890a12dc060432d8a2214641e84329892211b42294327808a10141f283ce864b0d74802911e828713a40a183118ace0f4a186c4b508a50c264a582771e9e0622181c6a50ac50ba63fc835c85cb20b44a587e710661e4c32a85d102c10b1625e8ef28587110477942c187b21f9a15dc38b15010a9e88987dc8547068c1c581e8853f0fac0ed429984162e4213ec5850c3508a63188be2840718b45af41df8c5a42a20ebc2ab0ef507562e18f7e829700240a540678b1a019a031c58d00c5071628787d8835f160c00c9144830b075c1a081d4828b170c4274077802201da0a1c5c70aa9038618c80e0827312d44984137864a1522099c2bb06d904c618c8718823f161c61f4101897616a207fc39506b903f628d870e80a318cc02840fb89f6154427c40f390f61e62078c2910495038e2ba856f07c60dd421283ce81c31bbc29d872a81bf209c40f865481af05340a880d4812f07ac3c5409386fe0e1486d4075892e115a035c40f1125014e87c85ea80a31c54347402188ea115200fc14d029e044c00f802103da16945de40218042013e19e834700d50086028804d0042007c0a7804f02a6234446a88bb060614ac28282df02890146010801f029a053c0898153067a15a42af8347173207fc0f8805107ea251c4694051829a053c089801f00420d1c19e81ff173207c40a988d111aa014436288bb05be1414027852b0762035a028c153067a157c3878bf70da2235a010c01f029a053c089802100ea2f3c02483d502a6053c19e855f068e0cd41e883cd0b8e17143878bf70a8a21bc0a9814f067a0d1c5cc81ff00a207c402989190d92246a03ac3d502a6053c19e8347076201d44a3406b8b4a07ea010c14d029e044c00f81530042079c0f681f1177a2e64009804100dd008600f814d029e044c02785690abe025c0108bcf07ea01340208153029a01ac1dc87fd0e921f4c0f0406b812614ac03585d6812721044218ee90e920edc06f81e080d7024c3b28755026500860a6814f0226007c0278153067a0d1c01081ff009a25145e3806b16ee03c429583b101c6192c3ee8ecd105e077c2ec85d701c2024c3a9881481e3007c0a6814f022601ac5bb8153068e0cf401081ff128a2f1c02685650ad21fec1d3864b126a1f7441785d90bae143c09c82df156d01ae1a3833d004207fc04b806b03f6053c0a989450aca15a40a8814b006e072c1d24021812e05340a78113003e15a42af80f307f203ec07880f502a223c4007836516ee00844fe40fb82a223d407a800f06ca2ddc0108a0881eb012419b40f382a6053c022801100dd03c6027852b06060ec400f81370f12204407080e31ed60782071c0490fc1038628186d109ad02760e58178812f007c0a7804f067a0d1c04b81ff122e28544ff85050a560c0c16f809c81af135c40a87850239027609b80e30f11025e0a9814f067a0d1c03ac07503f6010442a40678afa1ae42db40638afa1ae42dc406194ce179a027c01f029a053c089806100c603ec07e8097009e0d4404e86e30abe0cf43888153029e038403381e703da07c45de8b99008a004c03740678aca1c8c1a186c106a2054c0a6806701e23dc2033cbdf0686054c0a6833d068e2ef40fd88c312b2166c2ce8953129a019c0e98b990b2601443a68a85178d02762af833d0e222f9430980d6809f025c030804f05be03f407d8063029a053c089801f0139035e0798bde813b157c19e871101fe02744a38100813b157c19e8711179e03d42ed872317de0d0c1a3833501ae07ec2c28013023e) (ReplayFast.packedGroup 6 0x3f7c05e904280bb000407280c100ba0bf442940d582760352086c41f092e1ec408684568f431164243887080c3184c0308b78844f18cc38a82c70416089a3a2c0e501a906f60dc81bd00551d0e3a687108b97170c2e5470188ea1b9234cc7010c6e1a623a0c4ab09311cee2668a6e8dcb1694229467b9e9a061a300c425086205122fdc32709ba076a053c1a50f45007e00f80a684fb007c13e45c9803e1d0a2d2c01f0f41141600f85048b47007c33d4569803e2272220c01f08810c4600f83108acb007c43a4179803e05e20a1c01f02850a7e00f829e8abf007c3a04345803e0d122abc01f0e8913e600f85c8804f007c0134349803e0d22167c01f059d0cfe00f833e83b7007c0ed402b803e00aa279ceed049901ae024806a8977011c09e8ac0880b003c07a436b8cba092a1a3c62f09750276006809c866b07ac0f04183897a1ef20acc0490e75054e00580f482a3002c061414f8f5e21040f185d90d9e15b20a6c2bd015d051e1ea811e81af06840af408386a22492027cf4b0315007e027801f029a05440a988bb0aca155c0a681510106035400383530931020e0a68147029e054406b80d3090e09dc00880831741053e2b28557029a054406a81471176053c0ac849906a624920acc04f003e05340a881538306034a0a7c14d02a2034c13b804f003e0af40a98205029e3aa45bf414f868e0cd40a9821d040a05440a6814f01aa121c2d2804f003e0af41b58bfd117607ac0f287a90f4e3b5c790907f18520564372882282b3176c0028047114a12240ac436b829a0544069804f003e060c0a6815101a609dc06a84870105054e0a6815101a6013c00f8153010e060e0008182829f013c00f814d02a2034c122814f000210121a1c7eb10ce2bba19ec1ed0541053e027801f029a054406a88bb066a0d442b28557029e0cf42b4855f0222001c16c85c707a2126422a836b1fad013e0a9814d068e0cd40a3804f0092021c450808883070914202417383d6423a046c1eb015d013e2ab814d029e157c02784f309e2011c7e8404f828e05340a8804f184203540698487089e09dc2d18082809f013c0a6815101a609dc06a844f090e12f40a980830002010446181731e2a02320b9c5690abe08140c5879d0f323d847668381070a1dac5ed83428107054c0a68087115a0222027c353009e051c0418ba10082220475e84f916fe060c60e4083829a051c0a880d5089e0d4c25e8347066a231c10e80830b46208a041c20507f6020c2fd860107763d44003857b0ffa0af43a4824d03c205cc0f58bfc918f05340a980870b4700042d141838aca15a41d38182918b0dac22a41e988be07a2378c6f10839230e0a98151006e00e40cd8385153522fe3168ef28bf7054c0a685fb010d22ee0a68151117522f61ef81f10fd90d0e1a1833d068e0cd45b8838d174d22ee14880d291731a9c1df4159984230dc0ac8c32915b081489848a58aae0cf42af833505b213dc00f48a38c5a1552450c40f04390a5e1058401052d227e074847d0185227623d847f03b51cbe2c0872e91370c6416c489984ba092a44bc55b0759225625a909a9127120c2c1866c910b093c199831507562ebc0728fa890eb065c0cc8321005521c61c5900890df14ec22b48698b2a0a3c0cb470d8e1a1c4426d851b08a91b06024808e894b1b04252830c832f065c118819890ab0bd416c472d8e5a2dcc2a08456896f12c425b845289ff12bc27f409d8b020272429c00b0a39141618d850482130424003484f820e319a291c5230e2109f6135827c908b0114492411381ca030205ec24508ae115405e80d1022511c62388454903318cc5bc45cf8346173a40ac44316f1173e5c685cf0af11d0e2bb874290270a0c12f824a9023092c12682ab044919d633a81e08c771d6c7f3802906ba037422c80c68a3b0304063851d025d029e125824d02f618ec0be403f814e07341d1803e89a3204440984cf09a23922409ce5309a63902408cd991b1e13346c6480d901a35ec6b884cd1add20367c984d309a2378a390c01b0e41202624a84568e071c0c7168d8109a6386a381c70309a213346bf47038e06362a220c32d0881201e12e828304951ffe135858502ed1fee14886a2883f0f1424b8291083e03c23f9c27f0faa092a3f0c6ff1aed1f666bc87151ae91f5614082b301a51f3e087831d049d0b6e16d87ce8c5310d431447d38a4604ba3e7c29d205d09f613e824c8d87158c0ea8f7d055e15fc36143118aea0c441e844418956110220cc5c308311e863d08fa68f83426c33647bd87b60ee23d5c4cd0db51e9609181108f430de41a284548f1309dc7dc467b9f4e0dd4255867a8f0b072c3c04783808a012c68445bf871a16fa2dcc5df0b71050e2e381428eff18b45b041798b0205e23bdc57d0fe51cd62be87348bff012c2ff43278b8a0c9a3bcc009013200ea3bbc123021d1dd63fc80fe8ee7068c85141c18b1e07040cb472f839600340bd4179800605e238fc71f1dae3a941bf872f030d17fe2e385fe89970944265477184163c023b4c38b03462a6a3b2c6a50b791d56216823f0c4d1d3e2e28f7e82f3163c0bc47358d72199a399c5410e4d1cbe0cd8bb48e5708f40e946a988b21aa238fc6110bd11c661ed81eb204d152612885490cd91c0e2678e228e03370c31a86988def1e740c446e38a82)) (q (ReplayFast.packedGroup 6 0x1b0a32dc7231efa075432d869c84ff0b54125827f005526ce4ad802b04be26c6140824a865b0cb425989af881a076a4d5c1cd0055269e0d290d88bef35e46b885f71add2696163849d22121b723b5c3e902b112c62ac84b102961daa291c2ff0a45268e18b80868eab16f43aa85b6934313640ed497987b23b541ad8459070a25e2334c6690cde12d475541018726069441281008863068447c43a78a262d3427b4295852a036a19bc0170b0209a455d878104960cdc0be40638d7215f42c680630b7a10c41d3499d803243f24a7c38b129e3ad2442c1ab02bd196e32d84fe8e8715c43a146c3869e1b0a3e0c289110911f623e87c0932f18b4827476d87161db2488c591122112ee2a984ba82930bb40a44949802e2522083c483020d17ee27285fa8f9f0b443e747ab8c6e1eaa4cac4eb1ee9238600888e0925718c4495474f86a21d3a449c26d1125064600681908d6b15f435a433785560cda313c2f50c4d24a628989288b6b18cc2da49918c5a209a4c7c6b90afa199c17d86b4931b0a3406c46ab869e21aa110c1ed0f221ebc0ae816103c6078414e822104aa0c043e544bf87b207b47878ed5097e1f743f18ecd105e1e4c0f181e10bb205740b0830104420b84385829d0d5526263308f3d02bd109e213860e8d63022420886b0930f117c4384629848218a24c2c1a1130707ac44c450f81960dba0a4c1c50a1e05224c0c34908ad1ac620481da862b15043584027862a009a4bfc5130a6e076a4bec005011e022411988c88bdf14242f7497b860a33640d18cc492f31cd482c8066907f20fc12d49778ffa1d243fa8f21218925d614887b1092e03843f9c24b08ae114c34f86a30b1a04e2108c72311350496146804702761fcc087824f05a200ac48f8211047a021a087c1250596043a4b9c00b040d25c61308267005525660c7826d0496033c062c26d049a063c23c8add018a26dc4ac8517189525be2e384e9079505961c5816492db00ac2af81c302e925ae13a8f24835b167c0d649698fc61e4c3ed8ea512cf06244b2d12502bd23860918f9c913343647538f30902b226477b4147870a051a3b6c37f1e5e3b5c40a475d81ca1baa398c0010e03160c380470f8eba3c1402d835f0232238204ac76d01291bae0008038860b32d46ec81a51b890b6e6e2838b1b9505b6398830502da0b6a28fc51f0e1d189e375871c886b10d41208fb10b16189a47ec1ab11fa42524b1c28d063125863fb8ed721c50f8e1f181da92bf068c47c47b7896a04e4755824a8d3f093c350869f0b220382371c637104d0c661258197049d0666350869d06321b8a0cbc19703321edc464495d8afe13b24adc26505a90dbe091836e92b3113c08580c492af01240a1495588de076a4a9c62d2296077a490c0190b0e09a4490824a90eb160c276466d8dd621d2219c56f0cd910962128433011113561c584d5218d254620383ce929f18ac1c0494d8276034e07280d2929309a400f4947895a114a4a2c4871ff5159600c8fb901ca0a3c2b288530eb23e9a4a1c15f04a203c24a0c51903b524fe13680f0927709b412546518ca207fa02ac58b00a924e613480f0926b14dc27b493386260c740874895912a1aea498c38b223d24be5a383b5105124b64958e8f0c663a32495c6370c6a3a5a47bc8f71cca18dc72748f78c5e18c4729489993e60e0a434c27f11310f1e29e84f501f601240428513079d0b3e020813b078e00ac16788f6878f010410a809b010d0a3e40983c70b2a0a3c434824f11920662494c5390846076a0bcc58102f23e12493c04502852486189817d02f60aac27c45318b1a14c248fc2110325246e3168078919b1644466491987c207c42ec484586a221122d5c45508a6136424781da89730abc34a84b8820f160c337834f0032093406482f5020e1f4a25cc5ab0971245e1f0864a922718b435390a09093005c42449118e46170c0a287050c462d52487c3931fba41fa486c05f1ca9242e03d8744807b002c072803c92134234802864a920f0f843f3403d807a00dc21983a4920b13a47ba490387c207cc262490188ae114c25e84591e2123fe47a856c91fb23ec2d448dd9fce237247ccfeb02bd23d67b08fe70702135624384d506b923c681381e3097a301c3d748ef83d63fda476c3d90aa923ae20083d9171923a62008ed891cf036409986a083a33d847f3837f03a20d6a0b2cb790aaa3b5c0b24653a296194a472c47721ed238e1c58fc714892376774827091b7395406148d78ada0e4c41f48d587163f1c2ce456581ca15bc2b28fe88bfb15c412285fc8883115c220845491a70f7c3f648d1849a22bc01348cf847e0aac01548cd8e46170c30348238b8e208a42bc31304950c8e1918728866f0c4c27c400386a60d3c00183370191187630e88570459232e002902284fb09f4887439d873a3e42444c1ed03e23422210c8db1f8508b6210822c8bdf1c2c2f7888891930bbc18a802a8b93163c146857d0aae17242bd41218c6e048239dc6370e7515963db828d04ca159406948c783e2412c461c6d103c519660d58659212922ee200820b1ea1229631a88df223d22860c58ea703c1227621281da911704ec0694875889e19ba29ac5351969150e2a1849890a7150c069482389ba0f420a4c14911151e8e09d810e845b08b404a44ed803211dc37242fd89da) (q (ReplayFast.packedGroup 6 0x186c50342f58afa15c42b78327053e1c1423582f48bdb18e42f885df08ae1e8422a45a58c7217c42ef857307b22204684859d0fb61f7476b863d077212f42d28457090e431a2d2c5730bbe18e42f888811a120f642ce87dd0c7a0ee447685a51aea0ec46b8880d0c6a16e66bc857d0cb511c626d84708b4b177c1ec86390be215cc3098401154a0edc09c87f5193e20ec2eb8493910222221f6c613111228021a2c5b90c5e18c409c8d7b1ae2327c1a28452873f0e7c44e434582b635c46b6800f090e16e431880f50b5a35bc2b68f6107020e0c871838507f635d449189110bed056e1a28d6d0b5a003c2438d7b02b6123c24989f70b72115489a8f6107020e14491897f07da0f8c1d3415b9ada16946bd8d790c6635cc6b684870b0616e43f086a702b644944cb43459ada003c1a7848708aa001c25e84e912820d143988d6f1aea15c416a8ebd1a120f7c5318ef3057a17b421f43e78272327c1a981d51aea1f4c243848f0926250422a8459143625546b783e710e125561a98139193e121c22c8a1b080225841ea89551ada05c4504c8811a11255650489549437003c438c8711ad9250625e84e91e2e35ba3e9c35303aa1ede4ba84568d3f0d4c4404139827235c43188d77127e050a09cc143092e050c2cc845708a603c414881390d3d12d62c887230ac612d42f9467988020efe10587d2828735e431a8d7106a619cc21f86331af616641c983bf0fca3c1441d86790f6e177c6b6873108ea001c0a182b5002a35bc37e904b1a111ede07f835b08b20d341ec8d6e8cf3114c7c3845901fe35b21dfc393003a18d46b88673087e166485a84870d0a19dc2298f87077e1edc1d48aa11ad514863f78f4f0fca20740d28afd0cf216a221fcd790c5a35da1accd0d1102328a0d8c2510b1e36d412f802b104e3c8448f81b9036232bc4428d78832f065c12542a7887e0e0421d8445054e0d6221fc7e50fd23c1431e8359087e0ee2174c18907160ba2211c4231281017e290805f025d215e42b824c827b04f404449af83d6270a3e9c3931dca00c20eec3df03e205743c890730ec23ba40ee40b7816e03623dfc13b0eed1d2e5a387bf061d1a8e22f86528d371d2c62145f38d3617cc35142ff85fe1f4a2d5ccc919da068c65c42f58b56138422a40fd85ea03f219fc0191ff611dc19f837287330e641b84407880e26ba4a3c4b3128d285e26c90309427003c103430d83b612bc18648398c2620e2228c47708a125562558954942307c40f68d208963003c25684ab096100e6007839b014200e2507c583056a14540104839806220e42d3496fa0aa0c54833434586f20d147d3489d8736076a1f3c3e308de25bc44e837487c70f9c1f149518092254232bc657023928361ea81209417161c2764a0987360dd2404c1db069220224fbc00f0dc9031607280c492c325842a649b98ffa26e24bdc07b00710c4602584eb06210c164bd830513ee06ac708461b885a186a503c3e113f5280e0f58a0093ff34844ff81f10a5528061f0852a883b17141a8841c93ff0f84690452b8a560d6a4fec03120e2169a357c7f90d5d268637f89188e5313844d047058e0a0c8c394860906662d52233c46706b527ee7aa8bda93ef068418245a7834a169a11dc1f103da34720ffcfb303fe08ec304461d8f5e1e9c3b0883b0367016430e85d6836306c40d9802a8d6b0e2c0e845d983da0f6426285d904a2210c12687492131154635a85510e6917661ec85d893eb0d7c7f987dd04a23b3484c824c91e317f4128824d057a23c22fec1611fe61e4422c8ee9217611520a0c04902b201ac2078513168e023c0a084f4863f15c4169824f049a0c7c2fe8eec93e718b431a8e4e93e318b449649b58196021a4d5c9b5135527be31786331ac927b60f6907280c318cc38a806093d70e2c45244ff89fe1a721a1c343218d25964b2901493cf0e14866415181ca05424b3c82712963c847a7896693cb22144f1cfdb21690c9622f832493bf06ac1c9864921692776072851c93b7062c4e5c3fb1395275e2b889d585aa1bca4e3c19b138d27463178826939f01ec3ae49cd84ee428a4e5c205168d26f6005826d21cd1cae866875d05021caa4bec459201119ae22a857d049a189c33547d583460e2c4b4835c8e1b121c0c7464d834626f44b485cb8fde135213fc97104fd151676a83d920d10bee0f690151d4e078a16ac70d05f60b52277c5cb08320b34386410784da041a05cc00105ae410c27780b9022901b62a28d5d008e01b22a2c7b105ae357c31b8545127e356a2a2c7b105ae0b4407882910c7215b47b0813b1f8624bc3ea857712fa1514326406d8276122c3558d3f139a3f0c4e5827700d9273631a848b0ce60d446a589cd1ab6117c4168af710023d847f390df07060ecc1af49cd86a2352c2b9826d2086093412586691abe0af437e882d099a2b924e5ced1124a1aac6918c970b7e34fa0dcc1b9123d24f6132893c938f0ca401e484f800215cc13480c7049a213c06049c38416228205ec24f017a09324e0c1eb10ed26fe63380c0937b3d3c3c9896693770a3418c469784a23fa2335c453049619ac15786970949196e2b9856f01e20a4432d49b98fc609c218cc56f063126de15888c88ddf1bbc44d49b585560ac4125477780861dda43cc3511f111b0e0238878846b160c2bf82350ac2) (ReplayFast.packedGroup 6 0x734132802b062e093a0f4c0a703d235bc27ec00d04f907a66d18d7f03d236740d1863f009e18d44c541e99b46029c6c681e907ef11644de41e99276013c2459009070a0a04005826d01ca43343c380c1039a0892053c0a71b1a35fc1fb8da1052232940f48ab91add07a614881a1009e092c12881e887ef24fc053cca51afe368c6c683f71ade417c27e8da1009e117c0538d9d07ee35bc31a8b791d4a06240cd878089fb0fdc6b7846d802e09f220fc38d06490fde02783438c6a0bae0d08b79104e3a9479080b7831202a689280d6809f366c05b804f06a60034003894901ca0104427404f9b36013c0ef804f1b36115c05b8da305d636741a18da1015228fc6bf43a38ade2522054cca5072602a445c43438b0a09ac887824d0c4e19a2175c337016d09ee229846d0a220d4c492874501ca242c29e854f0dd502de6cd804f03be02da137c45708a6093c3f9853b01c21c8c62141df88ae114c4ba8291083e3df434d40b7816e013c6cd845304f6368c1378da11b36013c229845902ce36741c5835d0fbe20cc34b81de84f711dc6c640b79ade368c6bf80b7009e366c229845905d636740d184771b1a09ec17442eb9ade368c6bf80b704f60bac0cd81cf039a23e4128824b049a0894005811285d7368c05b804f1b36433422984570a220e8c4a381db0a7a1d1213dc04f0f1109be6cd804f031d02de0278d9b194a068405481890f3a3f9c22980b708b236742f683931b1a22e413740b7809e366c229845906ca0baa054c04f1b3609dc22980b70495013e054804e836b277c36489e4832f3d8486340a9851a02a20c9cc4111f6057a013c1b507ee009c0c940a99b36013c0548d8d063213b2054c04f090e02a46d081971b3a0a3c6d1862d126d065e02781678b1e258a054c24b049e013c05485570632065c2c9828f1b3a0e2c6cd8da3062a09ec22c81670cc60d743798fe704b6369213dc455056a14dc28a8f948153366c127804f090e163c0e0857d194a0e340548da30d7209ea054cd9b06a6402441f84591b4a1bc422a404f8152013c6ce8d7f090e366c1a185bc88531cc400343439b3610a46b784fd04fa36841a18aef1b1a21842c3881f0dca007c22c825103bd13f6006801b194a36341ca8ac88853366c0d18769202a2a6c6c6879b0726219c6528aef001e1c046d040a99b3602a42de427b86a613f42bd40a9809e36746cd8d7f04ee09ec8878da1090e092c0548d8d0b0e006c372845904a2254a13dcd9b0b7a121c0278d9d04ee366c6bf824b015236346b781a304f6368435389df194a0d4c0078007040211dc7ba8f5b00823f0213dcd9b049609442c184750dca003c0af89e3194902a612890c70fca3c8479582691add013e0278d8d12ba366a027c337009d023e76b8ea5070220f40c4404f9b3616f46b78d7f009e3684243808f0b7e32943168d9b06a6220468783e103e620b415087e710ce191c346408f9b36013c6d0862d090e09dc12582510922023c22a845905c9023e6cd8277049609440478ca5049e0af41a984bd1056369426d8809124a039406983a300f61baa047d08d1fb6035a027cd9b05d609ec2c5865d1ade121c135827d221e1cbc000801304ee0344652838d1536013c0cd82050ffe021c0478429015119762438d9f1b360d4c3828ca50cba09dc44089af1a1d19766cf824b049e094415e81ed04163cfa13dc27b1ade121c135827d0e5e006c0098ca51b1a343c84687e51e0a245a13dcd9b04f616f624b8da28a9f0e8c0ed44fd8402093c1b5c69d0dda226a13dcd9b04f60bae4ae8d8c84f7121c6cd835304f61164804838505d618cc6d284891b3e07b41b5827713850dae2be824b0402093c32e826105a616dc2de823f00550bae2be896705d6066c13b836b0b7909ee6cd8495090e1c14652857d08aa09ec27e8da50c6620fc1c282ea89fb1154248857d06a615ec37886e70692093c12688b30512033c133803f00550bae416896710ce066c3b2868c84f712f46cd8353179a2f4413b827904f6092c1278251057a1bc46d284f70c6620fc3cb84fd104e20b44b3838707121c5c2a78f2110fa0674814816105d61b7a382c5bf0c7f09dc49d461b8ade13b22f6c77515f903fe07f87f90061177e31f85a884df11d46d041c784de071a2dcc395107116268718401135111ae3188b791dae11ac85a8c9f001615b47f38eb907020a446b6838501ca034c4bd86aa88d7121c148846b1f72327a235c291090e18c431c8599072623a46ba859111cd10662458996846b18c41a28d6d069e2de476b88e906fe22941c08d7507f635e4243823503a908f66b88419070a0e4c64f892501ca43343ae83ab047a26ca20cc6310b3223a44528d751af20fb632d81d4868b15b47f38eb885eb0ec42cc81391aee16241aa82f50c6210fc3178d711af613bc1a2816709690bd609c8d7707da342444483df0fda0bd46bd43ed8b3204e475e858885eb3bcc1508079097a1bf420c8d78827311ac6b785ed027235d417a8d710c6e18d42dc8d7a827318e42f885df071604e402683ec827318e42f885ed0272327c2b98a088bdb18e42f885df0bda0f842aa45ed8bbe11ac6b786390be20e2c2b887830b4b07442b6446b8c7217c42ef85a511da0c9e09c8c9e85eb18e42f885df0716160c2b8856f0bda138427484d9081e056417a8d0907f2)))) (q (q (ReplayFast.packedGroup 6 0xe1e21b86990dae370a160c0af0b7a10dc02782c10e0610dc34c8a9e85831b5405785bd086e1a6402782c106ae0c966db81a30716122c1928a9b0c7e3702160c04f058210dc34c8357905a2004266848b114a11341ab812082270b6417981128583013c21b869909162fe45fa859916f2229476b886307120e1c1c190e307fe0b0422f845d1b8242e4410857d0d4a21cc04782790d6d1b661288247057a1e5c33ec67d0d0e278439c89d88daf133454f40a981520d8236ac0af0b7a10dc34c804f101a2a7a2dec04f0b7a36b40df8d788da7220468c40538416100436b80530daa1b642f58f230775014e200820b1176079436980528daf082c7678a6f0dae00ba3aac353110217f4685473fa02a32a2382c487132d1bae6d386992071035e4a5879306a6092c12885fd1e56035c2f645bd809e02bc2de8353037e35ec3198a9f1296209c3a48f051076231c3548d0882d3082c0b446d1910232822dec5bd1ae11aa61ec88810c96327a33acdab07b207b43f646278c5a18cc6e045bd8d3236bc1ec81ed153e0a843688ff688f732ac4408d1482d3062c20081690f3104e61278ecd20a502be09c8d7d015e11ec6b685bd1b2104e6057847b027235e46c48db50b7b09dc0f68772827316f409c44d584a2257a09cc0af08f609dc09c8d791b1236b46da81a30312060e3ce8f611fce135209cc04f08f602bc0c181388bfb0f6c88245b99236361a0c1c04f030606fc6c0418384ee07b40df87731b4d04e613b8d6b1ae235cc09c8d77087e0d4c4cb8a4716f2121c31e8ea515fa327c44084570306342209cc35302723dec6ba83d90c26082c2dc86750927124c64f40af809e02bc2fe856b1b2d17f6362804f0b7a2fb45f88d790bfa36fc22f8ed51fce08822fecbf117da1b1431c82c387b212fc22182c28a770e1435f40af88f609dc362804f015e2fb45f88d791b2e36b41a9853b1b1212243758dba815f11ec13b804f015e35f46c78353086335b403c81ed0c5a22846ca820b0912364a057c04f015e360421886271b0d10c61a98d6b091236142008430815f11ec13b804f0e0a02bc2fe8dab07b218b457b898b1fce066c0d0835b13ce329a2fec04f08f609dc0df8704815f166413b857d0bfa0f645ec8bd50d8a07b414b90a31142067c0ce82090bb21bf432f84590cde094405782e10f95197e0f683d90cbe3fcc2fc83fd05ce1f422fec57d07b207b42ec85fd13ea1bf4354407f831607e43cc868100fd1c5e1ec854d12c21fd42438f050f86114a382cd7106a61c1421f91068e0b12246ba84010a96082c54987f68dd707b44e141bf87b206fa36fc2bd0f0d1b262b58d808d7f066c866469b8c6a35b46b9848b126d1a5e1ec8669834625a4522466383da0a5a32ec3850ef1189e46e8af68c1b07b40a6c24b049e09440a645ed9a26168e4408ca888f7013c49d847b0b46365c6df85c988be18c416045bd8ad6013a2d1c04f08f615ae31a807888f724ec362804f08f62fb45f88d791b2e36b429dcdbf11ba088223dc93b009e11ec48d8d9488f7013c1ec8079087e18b40f68dab049609442fe443192ee152a1b0c1a113150c666518d6d1afa0684105824b04a226220b5c1a102d50c261288430837f07b4478407b87262292027c04f147e01ea027c5bd0ad635bc03d804f1b460c246d081bf1b3a1a9c20c853b04ee329418c800f009e10dc0728fb901a6214c2a187590ac2168a0dfcd6f0612013c6d1856b00f6163c2bf88a5070a006486d8f9108f606fc14686bf06c21d52184c04f1b4618d42b5848b061236742b68f61216a017c65245bf92961e4c84a456b9b1a16f42b5427f850e09fa2dec28f00f515264a5882715021e4c40e84590a92057a2b5cda30ad63684027845f0c6a01ec20f82bb194a367414681c08ad715ac6d1436180f6164c1b0456b809e18d42b68f61061224c46ce43098b9201ea0e7c48b2119051e4b8824c814f0af43d8407b814e01ec040c921157501ee0a3829104020c24053834f001e001c3d8804f0ad636843188d6f1afe204c07280d307563af4040807b00560b646878037047e07ac5c181ce80bf160c007834f01ca249424183791eb6031c17c805e8ad724fc0a343099ade051c0788251194a35fc0d080a7009e129c6d086310fad073e0a28d9e828f029c0e78147001e0d3c003826900ba3e2a0e7cd7f1ade073c6ce81a3014e051c0078da3069e013c00380e5061236842ab825103b20e14395824a83b3076488f455782be3c844c84309890609b406341cf828e029c1d08da3039e35fa0a3cda3028e0c222a7c48b072642d40ecc56b1881051e2a78da1028e029c13487211f1608dc0ec82ab1571051e027848b014e161c31a834f04d23e2c0f385571b3e43c46d2883f028e1fb22abcb831afd153e053853d803609f20b9c60d02e514ee24589de861335bc6bf8ca50342013c6d186350612368c6528d6f2246013c6bf81a10c6a1f5a253c019069e160c136878709060324179886d00be001a053c0a7127236346b78291009e24fc6d0845f0c62129c12541e9814a073401b40a79b46029c6c6804f03d2368429d87851b3a122c4c3453b83d236846d18d8d1afe013c6b7853b1b3a068c1c58eb70e7e310229dcd8d009e07a46d08da31afe029c1928385039f073c13b804f0c6a43340cd898a839f433412580d3039e) (ReplayFast.packedGroup 6 0x110c1ae43f583da080a1b8c1ed170636e201cc20b080200e2186cd6d009e172449f8d76811f0074027808f060e363c6b88da7034608846d483d906190d2e078829109fe1fea186c38b148a2e343ed83fb104a44a40a24307803a077e24b81de84ab0f64334825484df10045c642558cc636c2110c4010416173c893421f83da16ca09cc20b08020dfc057c9d30fd209dc09c408f8d8a013c04780af1b1e35c45ea8bd91b5603361ec82211fce3ba476a835b0a960ee42308463082e149c40740af811e007402780cd043e02ba129c4010a7d087e0278571037e07b4027835305aa087c6c9872309de1bd425e82bd03c61ebc3d38ee91e4216f210fc20b1e6222843d482771dae326413740af86a63dec0df80ae819b35b40668353043e35d4391857107b20d4c16a89d70dea12f415e83b914c61fd46848f050d51087e1ec8401052e14fc24940cd87b20d4c7bd8d75041610042a680390fed023e00e804f019a363c0478d7084070f642a884590a8a3fcc37e82510ef5023e1ec857d0d7207b414b85511b52116439185631daa1a7424387db04ee023a066c01d0afa0d4c46c847915ba1b9c39a40af9b2602a610584010cc21ea401cca670e3d0076054834f003a362401c8d83015e36040668d8b01f61c0c5f38793094e361c00c82030b6e1062101cd831b12361c3538d6b194206140d583f51109033600e804f1b121b24057c01d007202a402782791b12360c6b580af1942003c38085b8815f06ac1c989131b0e137c32c8d84807300746c480a9009e00e46c080af1b161c0c12d880306e102be2b58d88807300740548d89009e00e46c586330afe00644ce847706f20e141ea883f1de6121c25e8450807302a400e8d891ad6013c86780790c5a0c346c3402189063ef200ec0af003a370c6bc8bf117da02a41a784a71b7e18bc01c8db516f23a9400c8279004232bc2db9014804318bc4a5879316f23a94018888506c2423c18380208073013c4ae8dad00720d2c65740398c5e2fc45f681a112960d847658793060e057c0ae802184aa094c10f80cc803b02bc010843701f618d410180a9069e013c01c84a7003a07645f384cd16f23d3c431844d001e156c31a8437131616de13b8543800e034c7dc82e3095a150a2adc19b0916279c41f444d830a32b439f8ca90916068c33e877e83b30d3c6588dc11b6e003c0d181d9070a0d0e00382e38e560b8a00ec635003a06840c283431b82153c6db43f593c2094444a434397ce13341b0879304ee1b640af4039804218d410180af0152013c1a18039099a20b4400837180320bd21a5ca0d15610bd631a848b107e43842264039996216b4558851901ca3af401c83f4815b0f545584021840602a40578021015a0d3c13c8daf1b4e36ac5f381a312263d3c1c28189072609dc653892505c7273c0694279803211dc7ba84530922125427b855b0696145c1b98f5b075902b605480af040600841fe86ea804315fc17a8633004225746d58be7105a209c3c9883310761bfc0568ca7074216b4558845907aa193c2e986a50c2216da056cbd917aa06847658361211e057c1838279043e0b8c056902e80430bd4319804f00420dc46538ab107aa2f9c3a486ad8ada3ba435683b886e318cc17540218afe11d40108f870a6e121c27b834b06e20e1441f42f58afe13b46d74203815e02a40278d7b04061b4c6b984cd0c6620b4400801909160ad4452844d1aea0e1422c82f51f4d1b4e02784a71aee15fc6bd84cd117e0f5486d838511490ad62009006840702bc0548d71056a35cc6bd863307fa35dc353882d10661f84101864f04a21164125845304ee1c121fec4751f0e00845078934856b35c405780a91af618cc02782b50fc2209c41d904b21850ad62bf804f08ea1c047c38021002a121c25e853709ee34241a58371070a0e043f4863d0e7902be05783fd056a11c46da44d584ee135235bc7730c7f09dc0a6449f8da632ba15ac04f0ad60ff4057804f056a01e43168db308e3068c214c1ed07bb27340a642b587fa02bc054834f009e0ad4007842908e10ad626f82b5195232ac3098401041603ca15ac74d0b0606841ee847508aa114c37382b488e3369c0d183dc87fb02bc054804f07fa25746d684711b7e18c44a5879305d632bc1d090cd0336217c75e8d1888e3137c6dd81ed1e621e9c790908f195e2ac41ea829687fb02a4057804f0ad6013c4ae8471194e2ac41ea83fd09be198c6d4447183420f741fec91b1b550f7626f8da90733082c86c8ea70cc10c3623a857f08aa11c425e84e30dce25dc1dc866707aa0e64186439788aa114c0adc4bd090e3c5a057c0a9009e35e405782c11ae635e41aa8079087e050c23a8c9f02b6114a057cd79009e02bc160c56b1ae102be2bf8d79069e3dec03c8d75087e082c23a870108aa00543788889049e09dc45040a9809e02bc1608d971b3235b46be863f015236440d186e317ce3c847a78964815336642668d970c662f145e485990dc620b479088010152401c24588a507fe0ff4226849f02420e5c1ee87f0815318cc054463f858202bc0278d7d1b1e35b41a98d971b3218cc5f38b790e923b5c31f84bd08ae121c1c183b30d5b07b446182a08c7f18cc2b68ee917ce1e4c2dec1ed0772423c1ef835888bb082c0b4840104ee3bdc5cd86ac858302bc02785bd0582)) (q (ReplayFast.packedGroup 6 0x35f41b88ca086eb13b46c843179b1218b46c342c1871615dc2b685fd05763d8422c8453090e42d486e847b0b261d5465042b58aee0bac2d1417183d60f6c4fa4169809e06fc09c414389da35b209cc02f1ae6007402781391ad616542c98d791aea01e421f8143193e23ac1b88d6c8273013c0178d73003a15bc0b485911aea04e433c8401070a0e2c64f8d6d001e0dd41ea83e7154905a6027802f1ae635e403c843f0286327c1b8802f1ae6013c6bc80790286327c6b6838b07b21a7c68481fd11120fcc46a8a050d0a19dc4a389f91d5628620adc3db129d03a62008170815f09844d840ad95ba056c0c7407f9ec23ba4841402f803a162c2c6858f009e02bc0b4807f005e36246c28d81056a362a017c58b0b1a0c5c2c686990b1600bc6de8da9099a00642358db901d22bda03fc169009e00742c5858d0b1e0eb4027801d0b1a162c0b482c1015e01fc6dd8dad08020de46df863105d62a940568cae80ff013c00e858b02d201fc2b58da880ff013c200820b00fe00ba160c2c11af10c5e6e180531b7505a600e861b015d00be10584010f3e15b40178f610d0e438a057c04f003a162c2c6858f015e05a434c849f0ada3d841d68461070e0d5c22d8dbc82d3163c2c6858b02d206fc6be8d971b2611746cc41699ad635ec6bc87d91aea05a4105858904ee121c127820101b60b0e18b82d8815f013c00e858b0b1a02bc2ad82c3093f365c6c9849f1b1d0eb62a88d848587162c2c68577058636ec6d48635114a0eb4413838511023c8468a86bf10bd0b0e027858d0b1e0b0c2a8cd891b02127e31a90ec8587013c20086c50b1a15445f68bf11b5a127c31882c2893f16342bb82eb0efa127a2a8c4010af6082c03fc55100fd15ee200857705d615b43be8f6108b6158e65388811a21156e057801d0b1a17da2a8c6850d0616220b8c17108b20e5a218c1eb170509ee68b862d1a3102be00e858f0b1602bc2bb888104f610c46be8d931a1a15164d781eb0c7d10c602781bf04f700742bb80af1102162c0278d6d1aea34241ed8961090e09ec22b442b9b7618b46dc40a98152365a18cccaf0c5a32b2057c04f003a163c2c580af063206fc6c943198b1e16342bb87171afa365c18c827708610eb62c5858f1b0a0bac65540af9ada35ac6ba8c9f041610041c680af0a650de62c18483035e21b41c2813485eb11dc229815b1ee903a640182f480bf160c00c81af09061aac02f837908560eb42ac80e9121a227a293c1eb1a250cc6198833905b222ba28fc9e320fd12d61ec81ed1dd511ce0d58791106e177c442418789b611ca054c62d1b29029e13684790cd500e61288246803b258c00e40218dc20eea00ec04f003a00e40c38d8b015212d40108d6b1b0618dc371894b02421cec790874907f60f7c84a86611a16106c65040219ad600846c584cd1b0e362c0f680a7068f078c884834689a3100439d44c3880215b45378f6120f5061e01c801d015212d46b581ed030e11143a640a9896a00e4054801d1afa24fc6c383458c620d1225ac039003a077c6c043b587160c1e1bf8f2f0fd2116431e90e508a902a601c801d1ad60c1c6c080a91afa07b425381879b0e18c44a58749014e078a054cd811b06013c05485c91b0d02a61fa804e811f0d3c2c18f7e811b3a9476b87230b8606240c38277040a3df41da860e807302a401c808f003a013c04684b501e21ec41a582ef113512d625a865b07d611c46d98db1080218c410584c287d70fac6b944b5869e15ec3d886ed069511ae2c1848304da1e1c42b88550cdd11162c1848304da1ba43c343eb9aea184c10584010bd22934261884d076f111453943718e620dae1a78a7e815300e400e80a9060e0c362388da686130af41f542a3896a114a101c277061102a60ef8d7080430084241898f0a3e1cd201cc0a9011e00740278039011a080c0278213105a21f407887b105220bbc15e82d905d60c5c0698cad196213341a342138c6e18c46e04203886e35ec40684ff1aed0236253808e807300e4253895b0afe0d3c0ea857b01e21ec41488251057a0dac35282030c62023475e8d1684070bac1b886531d9e116410585ad195500e62bf834f03aa35d42538d770c6200e45bc40a9803a023c10180a9009e129c0ef8daf08a2209c4a58f210e92084a0ccc199049d084e0f686ad211e0f545588ca6840715fc2768d70815315fc1a7804f03aa080c4ae80a91b5108460d08398840715fc1a781d51aea082c01c84010f521fdc44783b71e6234241ea8213002a0dd440b884c811f08440478203003a0a8c6b68d991b22068c3718f2112850a8e00e82110406023c027830d08d60a8c26686370f620d2c15e87130f2d0a8e6db8dc108be03c412882a288d7013c6b9846b1aed0c3649f801c8423023c1018437003a08442688d99061a365427fc7b1057a20aa1d9c3ab05b108460478203003a013c10883b3092718dc36b43b38b923702108c6b9092603c43d8829104210dee2b684470766267a133c56d1fce200c75b8a6f06f6437a108c26704221a72101c203003a077c6c74203809e080c1838d710d2e369a101c04f011e00741838d711b5e07b4101867489bf06844b4864a89271ec4148819888c336bc0298da888a336bc3178daa861b1e1c136893b0ef60a2c42a408f803a023c186844d83da105e148814c86bb) (q (ReplayFast.packedGroup 6 0x14ac45283fb041618446bc81451ae90c9631883ea84070e34503415b86b202e40ad4173a086080c7ef415b80920edc1a8815b1a1a24941748c8a82b70edc0f5804906a224941928ca30342260c6c981731b221dcc0ad8277090e122c2cd4173891236543188172864b171c17483fd064a32a21fec2e903d60d441fe8635029a0a4465743fd970632ac2448cad07d7117c48343e7839a43320ddc2bd037502e602583510172001a1dbc437075b0c3405583ad06b2375a1d6c04906a219c40558049061a171c1a883ad1bde0e2c0e883b707aa056419a8df0876f0e2c52287db124a32e40d2855c875b02ac1868d2106aa01242e38599075a37c42c58159081e01ac1ea84dd14220fe430f8609040a27ec5ed838d0c390eb61a88335124a32e41c3c38d03a10dde105879f16563b3a186c27f06190dd602285c706ea0f3c1e984e5053d0dd6022840d080e0a7c41143618f221e744b24303860616a2186c30d06b301241a8886a861b0c3405589571a7a255c024835105d2249464a43358f5e1e7477f432d871a423c0e88790861b01240bf835112ae02ac1868925065a335c1828e4b130607ac2e0815b0ee639343c6848704ee04047be8e50865b171c1748ced064b170435a8790861b255c0a9830d19ae0c660d0831783d60f72186c1530b32255c02485c705d207ac2a28cef0b160564207806b07aa13741fc861f0c3a1952174c5c703420e340e880b78f221e7405b42c188b22872046c59101190ad607887b104a20af479f427f802221e2071c015008a15bc3a38f39016a038c196427b8dde182a124c795103a092212ac1a1113107660f586b6832b082c765416d87c227d20afc04f003a050c0ca80a91ae200bc04b815f0d3615bc00c88a5150604820afcd7b1b5e36f42c88dc3064a36646bd8dc3091636dc0bf815b094e07620adc1a3072627948928a9a8287025c054801d009e056c0a184d11b16165434c90ed1b85050e0ad804f012e00bc0a1816d02bd08862008a6e82db08840d184d11b32082c796846b0425057e2688db682b7013c04b80a9005e00746b88da71b5e10040ad8d810b2a36b434c871514e9056e6d38daf0bb605fc2cb81a30ce610045ec8bd501e209440af878d0f223b5c77490e306fe0eec1c783910982132403e4097815200bc00e804f012e056c0b68635032a09540d8c1b11b76164c6c442558c6209ec2c88db912761a5412a88931b2509ee31886351b6a36fc0d184a71276365c13b876908760ba20cacd750b2235e20b6cd71061a05b20adc097015200bc00e804f032a09ec20086350c62056c6c385951b7d056e31a827f094e1db40ad427f9b0616546da427b812e013c01780a9032a050c318840104f6068c10583c10cf60edc3ce427b9b661e1c762893a832b35c40ca8d81046b0a343064195843e369a0b6cd810b2636a20adcd7d0b2a365a06bcd830b2636c204bc16d009e0074017815b01ae3aec4138ecd1e42025c4e08194836316542c88d84832b15dc0ca85930b7e11ea0cacd0b0b7e1b4204bc16d009e0074017815b01ae15dc0ca8595036a32840788251012e220468541958bb600740178597050e06541bb828d1fd20b340d84195809e00742bb80a902da00bc0ad80d70bb6165c87681b51fd2094404b856281af360c2ca80d682db013c00e815b1ad602a42ca8d79005e35cc0b682871ae235dc11a8419070a0e4c13b8c9f040206f4866416d809e00740ad8d6b005e35cc2c98d7504f6129c6b6415b815200bc00e804f02b6065481c816c847b003c1a141818e2645320b6cda71b6216446da848b17ba1b14413882d1d762de415a8f2110ce3b3476b8d13070621fc0f5833507fe06740f18161030205b4347419582b606545bc8ea5078106560ad802f003a2e0c15a852682b700bc0548d71003a15dc02781431aea16446bc869b1ae6129c11e8d768287013c01780a91ae2176c1f540d780f236d2054c1df009e0074054815b01ae00bc0a181950b2609fc6e18dbb0c5e10046df83fd076a365a13fc01d0152056c0a181950b26013c06b802f0c66189c6de83fd08020ed46cc41959b1218cc6c54143809e00740ad81431b12164c2618dba8287056c06b8143015200742b7804f104e3c8416084ed1b3235f42c98d93080206541028fe909962eba0adc01d0ade13b4054815b04fe36643198d9684ff035c0a18697009d056e06b9039028702a46bd8d790c66013c06b801d0ade056c6b585931aea050c13dc4011d35056e0548d7b1af2013c06b801d0aee15bc0a1863304b62de47b08fe70202056c5048c9e81af00bc00e856f01ae0dd20b4c19b175d035e02780a9005e35cc00e857704f616442c98db71b6a18cc6c180d704ee0d840b4427b805e02a46db801d009e077c6d885771b6a18cc12d8f6108021df429985ec836b0e4c4744169995222042fe8d1282730f6c88087bc8153077c09c802f003a15dc2b7804f02d20dd40da80a904fe0c5c2c9842b06b20c6444083e704f50d6620081ed121d09fe30d85bf0aee35f47f48251012e0d62054d03901521adc0f58ebd04f506d62b783750aee11c40da83870b2609fc1a084a5087e11d42198667075a094437e81ed07be131221fc0ad1b250f9e0f5828d029906d62b783e708ea3e1c24381b487cf0e4c6be85930cb2364a1d6c3590e02003c00a8c8a870f) (ReplayFast.packedGroup 6 0x5fc0c78b9d1a86351448983bf070a0d0c648404d81c60bf40ef8353019a01f405b804d031e2e746ad891b1ab9013602681eb12b6063c0c3812f01e611dc00c84530186033c0a640f39cb2023472b40b79cee390c75e8d4b031e39d4046c62d08b501f607182fd03be0d4c066835500fa05c40c78b9d1ab635741df862d192e259c01ec19b007901f60718353019a01f45ce8d4a80fb033407182fd03be39dc1aa835302fe01340f5895b031e061c194812f0d7601f40c28ce50752068405b838d21463d844e2867f070101f61aa800b007a0d0c7ad819b070a0b02039c06d011a01f407981a3062e08dc16781a300da03340bf81f91d7a2e740088073030a05cc66b41f9834601b4066817f1a7a0d3c09a83ed1aae129c6aa83bf122607e464a42cf80fa1a5c07942379aa63af434b8e4c81e701b4066817f1d0203cc6a88ebd1c9608dc10f818519da0ea41c688a7173908de03680cd046d03ce18b806d019a066c17480f31c960d3c09a83ed1d0a116c31684a71d0503ce0268355007901f6036840105ca068c10583c1059e1f24079879d0f321cdc30c8f611dd23b3443d837f0a9a0eec0f285eb0722140429282bd0d021ec4636807c85cb0e6403680cd0a8a354411bc2e9043f0024039408d80da03340718e6918aa314c10f8e6b011a352475e8e410faa0e2c1968f611fce431c1bf8a45093614b420a85070805023603680cd01c639a40d185c103d61e343b9808d04ee39bc125825104da155c736421f80da0334071821f1cd107e61c2834283a71e7441b89fc82e70ea41c988a6807b0394005803d219a156425684b301aa236a036c3dd00d904d602386aa813f1f6c1ae8b7880db074c172809f00d901ce04c8881008203940a583ab006e0e144d982370ede01cc1fd8134813f038c1ba406d81c6033405580971fbe05cc0368277192e07e41048cf680db011c8218fdf05ae22bc09d825104ee0a247618fd111f2139c17c819b001600ac0368fc3013e08243bc88cb084a104a172c0e305ca0dd60558097208613547ef42e583a60334071837506f6117472c41d388420eb407181d3087a0b9466a41d3865a3d8406680e3087a34ec44081d306f6391a0e9c17f0916447c1c1838507f6052c3bc80eb0ede074a1d6c0cd01c6352c1d6837b1ced0eb61d680cd01c611ec739843f841210fa23dc6350f9211ec45244218986038c210443d865a3d84863843d0fa9130e06680e306f6117473b44c1808e0daa22ec63508b508f61c2823c884307ac055877320a2025a1eec0e30d56011c21f43ad819a038c1728ce4865712f4267832b012d0dee1f2843e86eb0f6c0a2845d1fce30b2172c173087d05ae14885910e460dd2066c16b05fa033205dcfc301761082167c20b080219ea066c16b008e1aac06641f983f21004224885081df09dc49740cd88d605ac06684c102d605cc0b580e319aa410c7ef826d04ee3374318894b07ba3d3c4ed40cd88d605ac07182cf02e603bc3628ce317162e24821826d019a33c2167c2cf02e605aa167c16b05ca011c82182d7059e09b41d684c30c620dec13344c38f7e326a172c16b01c6410c128826d05ca33a2260c17319ad12e624382771051111e243827703f111160058047024617d20fcc401041607e21fec2bd20350f765bc8a6f1dae111c1c143ad985e0c66221844b1e1d0b3e0f582d707b611740a284bd0ec243fc08a42099fbe410c1548289059d05ae0b5857f09da05ac22280e30afe0d3c878820908d6024c6778ebd0632354a049c401066a08447b083d5012508461d6854c841339ac75e85451a9105ae104816b01c60844235807f03da0f741fe8cda87bb06841ee421188d60ff466a82111c8911c607b805a841308240df816a80ff100403f8334841305ac071846b04120ff60c390f3063e162c2e183291366202410a862108121822104c35307fa082467343fd842215145ce8c9284130fac05bc1a1016d067e243908c82d711ac222816b033b127c66b416b888a038c25c83fd02d62e240f6819d082e11c20cec5d90dfa07b42cc857d0f0e24ec13682bd04ee19bc4f688a108b2067c0ce82090cbd05ae1c6816a87fb082c14c825107f912e6671849f834210a223dc19b0cb911c6678891b19e50c5637983150df10a1638787a682e305c4142845c8237046c2f7445b92961e4c22d446b801603941d589b3039a118604f803688bb1ef43fa87fd1e42116e3a489c0888b038c21fc0ab012d10ae2bf90f0884f170c04743ff870a42dc06343fd9e821982172c45f0c620b92183c401060d063e56e818f014e1e1c136866c87d70e3447a43bf8c5a0baa1dbc5c30e46164421388cc8687002c1a141af9126111449d81af09721d321d6cee906690dd649d834a86c31bd428a8710865b068c1b0430d8b1a1f320f4c00901ca0eac0f489b285d305fc0d085aa828b1e443d789c081c7255c0718145075a02e46b840838096020a071c0b912ae0c340a285c705d2363c1968d1106ea0fa405a80e30ed614bc1fd90cf1b52329c1df8da6865b171c0f5832d1b52434c35b8da6865b260c0d08405194d0ba6186814500920d4419682e90ac50cb61a880490b8e07ac1968925194d051613f814482b709b423e4145817201240ad83b706a205144358d6c828b0edc0ad8d0900920d4444483e1124a327c1c6853f140e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe1c580fe8483002c2a1422b9c160b1c6bc40a78dfe1ec4184834a806b038c2e283510c6a18c431b8e0b1c1237fc0478de1009205641ea89251276330c13b8356806300c46f78dcb01c637fc0538ebb1d9a01ac25e840f0092171417c8d73058e00d43cb82050e26022c30584350c1d029e0718dff0c5e18cc6fd80a71bf900c60188dc904f60b6c6e281d31b8a171417c8d6b0092255c0ac840f03a2374c11587af006a16441028609011609045aa427b8b8a09ec2b68ebb1d9a0ddc659890505f235ac6e9849d06d601140f88d1a84f7171413d808f08ea0d34115427b9b9e18bc3168dd31ba213a4277403182a600c207fc04903a103be1c581d280630d6407785c5030a00c465c8dd7072603fc74d88271296100c1fd881d1e9e0c546fa40ff9bae038c6fb86331bea164402480fe806317140188159081e0f5413d8327996a0e4c413894b080620747a78ddf062b16444fe427b8ada3d847f3894e83a70c5449b40318752038c2e2804900d6056420783d5079a0e4c0e98de106ae074413b8031049d074e0d28393064e18bc31982c7135a074c0188f610e1a0e02018c79d106e2bf401885a704ee0814308820104f5074e1c985c51bba074c70343cd998618bc3198cbf1982029e053874e83a707442c881d286ef3d844a290b481df171402582f901de375c1c585a50716038c2e282f91bee012c1a886331bea164407f8881081e34844ff9071140d03fe1c585c5197207443ce8837081e27f2077c5c505f203bc2028cb881df171417c80e31bee03bc8648205028103be31786331be6023c6fa4061879a01840778de701fe0a96055804e81ff379407f8dd5071622946f583e51bda18dc15240ff9bca03fc2608cb681ff0e4c4d3879d1ec2447c85a849b1bd503be03080ef20ee03bc03080ff06db02ac6ba40ff81de0f341a880610e0e082c07180ff084a330a07fc0ff1d761f2476681a506da327a07fc0e30c6e02ac6bd40ef879a018407780fe860b0f543f640ff81c637fc31b83771bf103be07180ff1c0a18dc0778ddb071624dc452848708a2380a077c04b01de0dac65e40ef81c6381431b81a5219208142b6898b1ec203ba07fc43d00960d4449280e301fe0c14152c93709721e7a0cbc2a5061d03fe10586371bc2330c07f89a70876065c3ce443d887a11ea24dc48708a111ee20280e3198618dc1bb4451852220a2212c393107101861e6842508a201846f382fd1bda0ddc3198414860b32d41c9830488c313ac05dc45506a602ea228cde31be237bc2288dd70716118465c81a500e511862288dd707160d447608d2108bb082c5034451880a32e421ec1a5072601ca212c3cd00c2378c6f38de5084a37541c5843d196e0694220c10d1bd6244c4ac8de8887b04340628deb1bd218b41bb44259bca109465b8393034a04342538deb122637a2212cde7001e1c046f48377084318b420ac10d1bd501861e6806106b2375c6f7838b01c637dc0a98cb9034a15745bc86330c5e37d449f8df280c30f3402486ab01c60d4402480611c0a24946fc8ddb071632f40d284130aba2064701406180c237641a88049082a0e344928cba882b038c6ff84131bfa101e319883f062b18ac540406186a2012449280e300c2104c18a8de1071606141d48cc3034a20e4309840680c30d4402489250092038c0c283a908260c5403083930a69018630984150e2a018458382050c52189404544158c2633046ef81a51072101e4e485e30af1100e0808b7884c30a0c13043cd9b8e0d44201804b0172374c1e68dc90c6e001c35582db1b8a2a045bc845f1dae373c005893b19660a440e78dd0879b012c1a884eb08aa115c22c84870956001c20a88c508de101c1e6441585b640246e244039ad6100c02489570d56373416d8dc502de104e24b87b682df374c6e8822b150211642298455090e12f40b785b4880702ac6e443bf87b630ba1d6c1431b510e660f581e2872b04640a8403d807a01346f7437f8082144c28b85f486f7396457e8cde860b0c146ec80731bb50dd626982c714c50986130824a86bb18cc73240b78c6602da1abc6af15f90cb60e18f46862f0e5432c42e98c660ba218ac73310de1c9a17cc4eb00961102174c62d1cf90b963198430859f146c18a42c1858e20aa124ce630c5e399a11bc2311c7618cc71e42318c5e18b471f422b9ba618cc6e8421f802609f20fcc63506ad077e0aa82e883b318c435141ad845606b20d7ca3f0f8105ce109845082d71584258410d821a077a097c67313e103ce11889b6809b055402640cd851a1592061c4d3058e211a05bc62d1c1101f63188e06807b013403e8dd7007a23ac6f8403d809a02dc6fa80c31972087c026807d1bae166469083db0aaa291447187db0d0a3a9401e8188818701346fa807d1bae0e2c08087db1ff102de2cc816a80fb013403e8df108020d3c2cc804d02fe19e465c83351ec219941a1407d80fa01346fa834f0b3205fc4ad81af003237cc3168b79020232e41a1854301ca0e141408289122600ac0cd846080fb0d3c2cc83ec80e7092486c406d9aa23af4725404d81c601cc17e806d019a1b140bf81df009a068c0ec807d1d7a256c0c78187065213b423b8019025e1aec2b787431eb607b40fe81851332266c48a89930942191c17685ee80fb038c17e804d0c9a068c0ef8353019a) (ReplayFast.packedGroup 6 0xfc05f8cb7071a00940868963051a37ac2c7824f1bca0af4047844102d23b3a063c48712f902fe01f802508260d4c024895708c2020c05f80c1018e082c0f287a91d4a3a8413b824b049e080448e83b2818f32cc1c6816e81830af4163822b049e35ac3198218817f0d4c6e98cc305320cd479a8f61033e114a041c28d1fd2093c100825f035e0b62028c353116900fe0498dd5012600942098ddf06a600fc6e280e31bc2012400384611ada0a6411380bf178100fe4b1828d1fd20c44127820104be06bc4ab82d8804b01440498025010637c401f86310c6a380449f8e02807f376c0558d75007e380c07883e504da0374702403f815635d46ed848b126e37e401f8e0104ce07e41df84bd1c0a20d4692403f801603940558d750762376c49d826d0f0e24f41d582812086031c1b780c100563f0c70284811a4a042c01f84cd07e20f6c4584083804a01446f88de70156020c6ba41bd91023482092c0b91ad503364408d1a80a3009404980511bae04946b880cd1b92082c0a98de308020b746fb803d04220f6c0f48d20819b01440928d71004a0a341478df5019a378c0618df7049e080414382bd037a2ebc1028ecf0c5a24ec6f941c18c5a2a02092c0510126375c01281250382372420082030fd21e6487184b91d410706146828f20d607046fa8df71bde18cc1c5856d1ec23fc486e412580a200940418de280a301441d8830901260094028823301ca100409d8047024a080c06a810f01a61fa424383ab05024374015838507ce0b6a119c3b106290496072813b01aa111c0694051804a024c0668dd5024a371c02881a505222532028c1251b8e01440d2c0ab02bd01460928dc71bd600c409d846b01a637b413b805120ba3a82092c28d051e07046f589eb1bc903360a98024805318dc31a8e0a804b024c0148ddb1be200941b68cbd024a37340668e0307ca03c4702826d0c6e037626682671c0103361c6911f083e1fbc7008f4f04da24ec82182771c0a062c4e59006804b00a46f8836d0126379c05c8e050c6e012c6ed8cbd071a03346e680310b320374701848b223e107c3f287eb0fde38043ab88671e9e24ec13b813b03161a3410287b9004903766ed80f104da44ac70040cd851e0692014c0dd07620334119814300520ec40a182930762050c200853301563d8419a8dc880530a4c0558028852702ac65c4233819a0374200812504061fa43cc90e30a66121c65987711051080e766863d077612f476182bd05ae07941058dc9099a374a066c0dd0762024c6eb8309012603740928dc51bae03341f287b11bc20af426688ba819b375c20083b1069603341958f1681bb08cc04980dd0612378a06ec3510526375c65c8b9d00523724105820280530e34146828f127637d46f98af71ec21d6c1c08487051a27a44c6813f01ba00a40cd8fe9123e0acc100802a85270d440558d6d193e0e345ce8d09052611746b54293851e22946bc4233812608cc6ea8cb7071a378c14983810fca3c1475b8de9024a09b449d893f208609dc1cd42938276121c2458295105237ac6e382770526082c4e983fb0e950a56243848b052a37aa119c3510276049405c804b012608cc1fd840d06f20d2c1bb827707360e0c299832687371fac3f788671e9e3a846e48dd300a237421bcc0f105222bfa1bbc13b16ea20a21a5cdc51bc2082c1a5423382761b041878233043a0dc616884a8840732e41018d208697033440a8dde8687237c29943279972122c66040cd9bae122c6ef4093819a0d64049834f01fe284c4ae83431eea0ca413c839b0691024e066809306b232f40868e0301fe373443a895d1c0237e43168402847b10bc494830e819b024c6f88093026a0db2049c09305ea03fc4ae8030812708f42008359064e0d2c2608143019a3724105809305ba15fc01e8df6819b0a3414780e5019a3ee44298740869713041844327847a0c9c65c834b1b9219e46f7857f01250d2e65c8401051e37d41bc8df30c5a258c2c781b51bdd00861638020864f0d6409a8308862b0494184c0ab028508f61ac823d1bc509ee3188de8847b0d64355804705490146245805083b3274437f86ca83a718c431b8e08834b22947014169840a05a207fc9bb09d9029e0d2854e80c311a44c0403586a20f1407880491e6900c603080311bca00d46f180a71baa0e2c4528deb0b2203fc49b84870f620a443fd82bd1efa1c4c6f6879708722a0207fc6310c6e37a46f6878705ae0a92053cde301fe074c6f580a7020f041c13684831096129a053cde301fe20b443e834f1bd216441f680a71bd9074e1a78dc71bca100c452823d196d03fe31a86310c6e37ac6f484271bd900d66f280351baa0e2c0e98415011f18cc3168ded031e37a201ac4151b8e00d42b68f6106a637942018cb708ee114c243823d070100d66f284150c5a37a41b88f87196e121c1c98521216900c601a8031011e0b6c6e280ff0ada3d8445283811ba2121c2c880f105221a84128826d0d4a07646e740ff8c6e374c05c9046811f023c13d8dd0811f171407f882d10fa0d44047427b8b8a03fc2b68f611b960d4424588a5216a0e141a18cb2811f16440478dcf07da029c6e940ff8c6a18c46e8808f1b9d00d60188359006a17141a8856d01fe37640248925070e32ea07fc0350ada171407f85c506a201242078925064d)) (q (ReplayFast.packedGroup 6 0x39a40c4838b00e506267348e6b031239ba151c5c7115615044b7418383062bf2070ce770652125c03a85f305460382181c47912d50606392818085bb066c0c4427995760af413c42db802e277213cc269049609dc4a580171316066c0ba81e70b5d084e37e86a5164d06261c585910e46062413b8f7d0d3a121c3528649218d06260c48a9b0f2a121c40e8302840723341db85b083bf15cc5ce418186c21bea0b1c21b027e021a016c17f005a01340b184ed0b0e257400c847710ea114c7ba8181006212f42b784870466084c0ef816b052a080c31682791bf5080e13c8dfc82d73dd4271818708ee114c482834f124a0e7c0b5820284f342d41c987e50fd21fbc40e863d1e9e29544fe41df891e077a109c04d0041077e1a484090c0224441b94181805a01340b184ed0b0e3dd425e847708a6121c4ae801902fe00c45bc8ef31dae0f54853837282c700b402680810042170c0bf833521a60f7401e415792961d242ee82bd0b863aec41783df1de620c4825402d869e2e7401684ed02c615fc00c834f02ae00b40b184ed12e615fc13c4163805a030623b845308aa14dc1198019142e265405a88db096e030439440b5942e08cc05a41579f863fec23b8019092a12447ba83a709ee225c1b940b587d20cfc05a40c187c62542036c327007718dc3188e7c807316447e988ad0c0d00be744862f1d1500b60408359007200bc0168107069e00ec03682410346220426083b302e501b60f6810706aa252c3a4896703463a1c74180c111a601b201dc34f007618dc3188e7d1d2a068c44084c11ace0774109403b83da252c3a48967034600ec060ce79093a1304027403b83da0d3c01d849d02420f7c44084c11a2500ee26080ab1b6d00e6017802d0072077c2144039820e00e431b86311a0a0b7474a403983da209c4a58f211e9e423c01d8ce504ae00e201dc1ed104e3c84847882d10fa252c3a48f4f0cc2055c7988205057a00e467c8cfd19ee076437f873b0c2206043d54039a02a058c13b8038805f041c16d8ab10b5a11fc75e8b4d018210bc1d0802d0032130401d802f033602ac1d9c3b3064e07746aa862f1ab10ece0ab887f058e356216dcebd005a006416d81ed093e32546788cf511a6338a195c205125d0b6e1a78fc305b50c9e738862f1cd90906741862f1d0d030600c832a805b020401640a787be1232016c019069e3ff4083834f005a0c9c0858b791d7620bc05383b31bea37cc6f78de302021bfc06040a782fe37dc7058dff1c12106405382770482330a060d04b01810ece055813502bd00b600c832702160ed4016834f1bc60084055858b076500b60168df30dfe274441d904b221500b6266834f1f8600b40af43b5869e37dc0558fc31af50ece7e1801c873b18bc31b8df2864f0064193813502be203405582c11be50c9e1a78ded0f623af47e182bd1a522034531402d9d7600b477942e985d20c9a11ec5610479042e495810a806b00d4086437f80120dfa1cdc0110a050e5e0dc8dc8829f07c40a7437d876204321bcca9f098e3b3a1bbc2d709e50db65ed8f6f12310d2e1e48030868f162c20e4335869e00842158030865715a41ce81da816f02dc705862f1c0d0c9e73d862f1cfd0c5622d8d40819318dc06443118c6218d473143099cde18b4736430799ea18bc67842dd83da16fc224851e85b702ac01742c583da18b442e429f8fc6172a14accc1123632fa149c0450b8e17ec1e883d308160a7a143c4d3058e0d1a133c76108e108ce2b884ec845733f41c68e5a844f0d7c7f987dd04a21d7c00580e514b6016a00ac0150e0108661ed870e818f031c22a42119f3614fa101c187101202843ae41e987aa3c720e0cdf5123637ca0dec235004106e611a8021035f164c4b1407d8c6a01f20cfc6cd06fa15320cbc401111d063e224844b1e2d032631a8e6680070324288800282df14e425d41698156007201bc099001200da097ccf50c6633ca085c12f125a18bc74840e99aae18cc6ac40dd87261962066c4f50092154c2068ac0818306f465c40bf83e2347a05dc197168d02b6317803e81270e341ed9096811f134c110408386a63ff203fc38d0b4900961e380888043024c012802100fe104c7018ddb06a6255c6f38083110234941ed818f08d638044518df88107380c6ed8cbd071a23fc316818f1c0101fe0128413012600846ed802506a601fc4408d251c0a380c31980831bce0f6c047848d1ae9023e01080251c0a380c31980931bb60d4c03f88811a4a020c6f383db058a02ea041c02506a61c1c03fc0250826024c0108ddb197a0e340128e05080e380a01fc38d11fd008601f802506a6023c0568083004201fc06683db0a9a1fd47828a4508d6372a010c3b1021a10040104083851a25cc04140ad804a023c01f807f015a02fc65940ad92c6163c60780ac817f0e3418340ad880203a41da8d2280430e5c05680a900fe374c0108dd0815b011c1a9813b0176113c56b408f807e0094049808e80431c5431984d30041023e1d8810d1bbe0e5c22c807f1b8a02b44b18fe91bba163c12889531bb100fe047803f004a04346f58973017e371c01880c508d602dc6f680c11d6502fe14680838372020c14389b2811f00fc01283530e0d00fe01f80bf196e0e34012808f1b8e04346f583351ec24234243895908a637a422c81c0811f) (q (ReplayFast.packedGroup 6 0x81407580f19a7a22047658cd681d707ac75740bb80a601241a8804d01e20a443d882ef123a0b02057c10f015e1412029c05301760134064886481cf03ec1bf813d09e102ee02980bb009a392431b88648177014c026807301ce03ac08082910f620af40c588810aee02ea0c5c7b1057a01340808eb3009a24fc18141018c6e063c73040eb809a03c414887b105de0b04072893f0329039e029804d00e6164414887b1057a24fc47b80bb81562de4767801d1dae0caa029ce410176013472980531ca218cc0738257049e09dc06a40e7809a394c728863305d6335a029c04d1ca6039c0298e4c81cf010402680f105221ec4177819d013203aa06acb7913163b5c752819b03161de41028385077902ee0268e531c8202ec728863305b902ee69e80a383d6105a04dc02d03b60b64051827f00e6375c6ef80210136378410481a4813701cc6ea900707f6026c05587bf1ad9026e02080ab1ada04ec18782d10596026c5ce8011024600ac088825f015e000a051c073005a0b640ed802102fe08ec05180731baa377c2b58dd6814701cc6ea8dd71bbe378480383fb014602ec05581011ad902ee0558d6d02760c3c5a382cb01a60a0428240a39bae377c6ea8de1200e0fec0558d6d008e04ec25d810105a20c3c05d810f01461584015849901ce035216cc02d00e6076c010817f05b20d441d880e30b8a01ac6f0834b097a13fc6ee42d980e60be46eb40eb86120b0407582d88613086c4d142d985b200ac10a90a485f301cc6ea82f907ca069217cc7b1057a01cc6f084cd127e20ac6ee42c18756222c16c423b86a20ec42e2834b04750a0e31a86371a0d09e66f98df714221fb2124c5c30e460dda0e9c39d03a637da0edc959049102860ed80a10d61092601a8279005a01cc071824910ca01cc0718ddd004237842e2806b05f212f41604279806a00b4184804d049221920cac04d050606544c2832c8493092413c835c861301cc6ef8dd51bba246c1a98b9d06110b6e6fd862d1bf908fe15382da847b08f411f40558afa0152160c2c11ad908ee03980e31bc23774010815907aa08ec3f6428385060c52196ccd500a63382181c28305d6336a0cac0731a82324418181951a390c9e6b1862f1ac10c260398dd51bba378468e823b11a5037e12880de8607350c3178d468487085431180a3048509762af832d043904f60218099082204f206fc45901bd01be020806e83af09740eb824a83030b4c2e18180833f0f7c0cf41139d4a027a066c5c5022601ac0ac81410a260f1c06642ff8b02443216ec16f1a790b6e4f78d6682df0f7c0b742798c7209e2153c62f0c5a35a214cc7630e920a2602d80f781ee177206fc62f0dfe037a142c08302190a0e730862f1cb909e6316824884e70104009800786a6001a0fac2d303e908fe68286331a0508f6316862f1a0d07de015855f065907d6144824e83bf00340e586510139044e207815900d608f405d40c7818e115a039c1df157609a4125831300e6005c08981f712e6077e55d826904960c4c4a4858100e605fc11f81df03e908fe0fb8949157601cc134824b062605fc00b858103ae08fc10382d8847f0cec178856682131614181823f04e6042417f427383062b7438e823f88f22302084c353002e2b7408483028407354c48b8cee83ef01cc00b827904fa24e408541f583120b6202ec26906a2005c02e8007108a0394427817c80bb0d44492804b00b9077e00b833b067209cc0fb8566831315cc00b8fca8307005c13981f702f905be75d8ef31d9a20bc4634127858e134c81341019d86011c09d87a3024e13c429b874502dd033e1f080ce81c3005c07a4073802e03d403940cf83e20a142ee407380e6077c4a44073802e01cc08080e112b60bf4134851d0496033c48040e1820201cc4a485850ae609e40fa80e1030618b40c4888119d1060e07081f5020201cc4a4857304d20c7c125827703060a64101888119d5080e4ad8269002e204c4b6855f19ce0b740ba40e180e625242c085850ade038413c41f5820201cc4a4858504f207d4101862d031209a44ad82fd05b633a2101c10104f2252403981f504d2256c17e824b04ee060c08682db19d507d62c085850ade03860aa85e50c5a038455d4101929215cc5ce8073005a25242c2820315760af413482fd12b6160472b8d4303ea177416d87a902023372101c2790c5a25240ef81f5805a25242c0807312b609a412582fd04ee2aec15e810d05b635141bd8ea70bb901ce4a48279047e01cc0fa8203050609a41258277071616142b983d906ae0a9c4408cf0850725242c0858504f2005c741826912b62aec31a83d9054e092c1698e93071a0a0c4b68cf8840707d4039823f1292161413c8155040609a4821838b07b20a9c2e88dab03e23c7c07c8466840716042c281551d0609a405590430be107d603989490b0a39b41349043054901ce11f89490b0215cc13c86310c5a01cc49c8e8504d2256c1ec824b208609dc1ab8cf311020b6a039c2790c5a18c411f89490b02161400b830900e609a44ad8abb102622340cd802b02ea07d481f8299040639aa11fc9490b0a09e401689f3047e18c449c8e62847f00b413c89490b0a2aec169826912b627cc2c080171ca2204c14c802b1c9a085410188cd047e05d20c4c38b03061484342908c82733f9c774813880e7) (ReplayFast.packedGroup 6 0x38740a98cca8003000402a85910b16164c2ed8063015600e47088e3301ae387484581f91c6900e605585770072385c31a83a31b8a116c2df86c3007500e61c580ab0c7215dc452876d013e06c41fd8ed707460e046e88b9d0052011c224845b0b7e00e2031c001015616442c585930aee018c70b8e111afa012c03d803a80c7000405585910b16164c2bb85750bb6018c71980d70c6a012c492807f1995018e024838b0762000405580550b22162c2c985770ade176c03181b1124a422c1d18cd11c7e00c40d586370a91018e1c588a50003164c2c580550b2238ac707800100c634bc2bb8b9c80c7386c7078e2507161b1c1ed87db1fce238c2aa88250cee16a40a2819b10920e5a000c5930b16018c69785751c4a0e2c00081d1028a02ba000ce25000209f41cb81451fce1672031c5930b1638941c585911c5615d402281d100c6096c71640638ade0a4c008815a80ab164c00180551c1e38a40318e1b0b26162c71285911c5618b447640638b26000c02a8e0f0b1638a404d83a90b2638a404d8cc90b1638942c88e2b0ade018a057c3a3072d018e1d88949030a00c40d580628137164c2c58e250b2238ac316857500160e2c2aa816515023a6c1ea8045009611641fd83cb02a2039404bc5171ca90156001859100aa0c442c985770b22385c2c58e110916235c66280ab00163f0c6be40558b22162c2c980551c6227ac71d407d8172361a02ac5910b16164c22f83451c66122c2bb9009070a0e34665800b124a0b8c134805480cb0e14171406387161a9c4e286bb0d7a04cc25782af01b101562b7801e809b02ac1cb404183e6067a01ec38521b900ee4928cc48073322c64d813b168e0c3c057893a805f026485240258cae1192001c02f10ca00bc001802500c600e449d827706a2012401d403980c60d440248b9d007100ee4928b9d00e6038c1a8803b0f3a051475090150082013201dc07301c600f401d85c50d6a015201ecfe71ec201cc0d0908d06ca428c21d8a10807700ec4d78c950c6e327201dccef0c6e340201cc07301c60d44492803d034200ec01c8f611fce42341b2843b14220954101406384fe01cc071895900c6051401a823e80c701244ac8351124a01cc07183eb006a08f202ac35106aa171402a81d119da18dc115404180aa0102026cd630c6e354a020cd510c6e357a01dc15907aa137a01cc7910f3a217c86c8326805f01cc00183b106a200940bf8021009217141a5802f124a09fc03980210b8a01240718ebb00fe20bc65f8cc313423232017c07301c6074c01a80b68007000c0178865009a00e401d86370c6a24fc73f4039809a00e44ac893f036d00e6026806d021a0ba2017c02500062194017893b04ee1e1c15e8ea9040a09b4026807300c618dc31a803900ca01f40088041012e026c44080991e0e22442bb808708fa151c055801d088a108c425409b8c6e0a0c1fa8cfc80fb357c1fa8d6880cb0e2c089901480c700bc4ac893b04ee1e1c15e8ea9040a09b402680630022019404b807d1e0e0fec25a409783420e3431d86f680fb04bc1fa8cec80cb24ec13b8787057a0bea031c04d00e628440f1877321461ebc3d381a11fce20ec032800b0432018a032c12f12f233b2017c02f10c900e61ed8318805f013401786370c62110c6428c83097d00be026803906aa01cc03281ed07b210a414b88050336068c017803d0482162c005807d11021de477183851fde14ac78e82510c220fec12583630d26181203ec3f303fa22a47e180fb02e6285409381031ab218740f14065809a043401c406381d20fd46a8403d860e18dc3188d04807306fc0854029808e2492001c073004a0d540bf80290006256401c8de3006215f44a5856d0e923d8449d826d0f0e09dc15e898b0bba066c68f801101aa11f465b8063039e37aa01cc07312963eac2518749197224ec3c38277057a03542ee8d20800700a40398021004a209c40f8039007a378c6f483251a3e10fc0398de9064a347c0208ded015608a40af825100222e74091813b0006044201ec0731f56128c65c806508d600f2032c56d1dd2152c1fd83d9153e203413c841b06f100e6014802500e63aec417856d1dd23f9c3b080210bb605fc1a9803f04e200c465b85991102347c05f83e1036500a6012806500fa00e4039802107b224fc01485c312761e1c8458277057a0c4c04b8ea90156081401e858b136611ac3108211197100e6039802102fe378c01886370c6a162c6f68deb0b861c8c130888d0d7214c434e848704ee00e4310802b059a051a014c0290c0501f6039809b03a600841ec807c813709ec6f1407d92b6060404d807d0381026e03981d312b600842e187230b22204c0158215119a183c31083fb007a3c4c318838b1bf50196012895900e601942108de880cb01cc48083d9090e238c0328909021a0b6c235829480cb01cc08680b6804b076c01680250135014e100824f01b620a4161402580a60d4405d80eb004a2e740248351009a03244a5879300ca07ac218908f124a336a032c04d0192252c7a78ebb10f635146a38d4109162294105871501661f241e083850bce1a940cd84d71a7d009602680490b8a01ac2078159019a03d40a08065061e0092066c04d00920d4449280cc81d70d440268e531ca218cc0758e4d04160b9407840eb809a394c31983510282)))) (q (q (ReplayFast.packedGroup 6 0x17471d81cf199d0016002800f1292373a002c0151c2a003c6e785811c620e2c2b8856f000a38dc077829f018e1d2400b832915760a14134824b057a08dc098831303ca0d244d982050c46181a02bc00f1b9e161c1a780051c6e023431b81d51c79005600780811b9d003e43281ed002a38a4226823705aa003c00580c1124e0d3470a8d3508b205b2007c0051c6e08dc2e18e3b03da06fc70a88871c620194667800f00da125402b86f908aa0af42379073073e05340cd829a80af136c02b406d800a38dc0df8e15110e114c22b846f09c6015a032c1ed0a3e0e4c33b88fc80af05541b5839f05c500560028e370c6e023471e824900290016002809b009f013c6e78065181e34d401a8057071a05c401f800b018e13a411b4065999e019401b8d3480cb333c032806d1c2a013c6e785db02e2104c0fa800b0e5a13a42e389d480cb013c6e780050bb638f416380651a6a07ac7fb8413046d019603288450015019600282c7009e373c0368e1506a6134c38c88811a69015e0368e14800b361c032804f1b9e04d470a8e3d00ae34d40028ccf071a01d471d8237114a0d0c714840108c201ba03ace150bb6104c71486370686100413f800a80af013c6e78e3d0bb6015c209845b0c6e38a202bc04700ea08148528091009e373c0f5823712963fdc3b182bd00ae04643d14075809e373c0f582b503c208dc75840659b0e013c03e82fd07ca002c714856b1c75013e02780650016024c71484e90b8e176c03a8643069a0b3c1514093809e01940058083815601f2032c0811c2a0194667825301020f6470a40658802020470a804f07b2152c3fa8f05148a38c404e872f05ee0f6400682ff03ea3c740158385154d013e0278e2900ca01b606082f5001501960278e291c2a0194005801701050196032800d0026333c0498d3480cb38f40278e29040e361c06189391c75013e71e80e109a2002a00ac0ab1b0d002e00580991b8d002e00a8e0d001601bc70d400b80160054706400b80ca0cdc6e3800b00da02ac02780cd05ae388c31b80050161033603283371b8e1e1c00540b18dbe0cdc6e388ef1a59019603280b11b8d019603680cd0c6e18d471180651c4103360058e1d07ee0aea04bc0991b8e01be4ac800b9c3e01bc00580971c35002e00580ab00da013c00281f31a5900160028ec0812f03bc04b8e1c8017387c03780d30f2605740cd816104a2033400580e507fe4332069ce1f00de252a066c0cd00da386a066c03f198d01b6663838d086e22947108065127e01b48958e1e813325242c080b0812f0054706803f198e002c07283ab01320e1486689ab127a09940968097137e093204cc099002b033400a8e1a819b041c70f8631010221946e340b1810202c42368e1e8163383470e806f0162386c0868e21007e0e2c66389c7122502c67068e1d08be01bc15d40a18026010c0918269031205ec1b7817d056e157c1688933048d0026004826912d9026647f8e0c810f006c00f80df0dc9005627680151c46161c2c18dc71c3e02163178864802b021400a8e1f1416371c08682c51c410216696808503e6282c6e3408588ee282c472895d08a6371c70e84870a3e025c663406f8c6218b4710810d1c3500de0028880803b0f6470d40058ae600740e38005013201bc0b1801d0ae600da037c099003a15cc002806f010e04fc01b406f80de026404280b10142034a058c573003a033412e406f813215cc00e80051e0e02241908037830607da017c0050f49007600183510aee00bc00e80ab01aa035c1a980cd069e0d447078e1b072e036c01b877901b20e14125825100de079c1ec8fee80df0024058806e81b70d4c06683511c360d3c7078341066613e43b781cd06ce0fec05281e881b30d4c06683511c360d3c70780370ef20e1406c822f042a0d9c71383d508023c7206cc099000a26d206bc0d70496036415682ab006d03661898009044a00ac178806e81af026400282ef01ae23244d1802a81af0acc158803681ab0d4c06a8397049e02640508353019a093412882a904ca1e1c0158e290f62039471580370296066c0e683850326389206ac3510aee00bc0b440a1800a0c6c18e8086805f0284002802e814b383c1c58e2481430d4c066800506a20dc40528341115e087416b80e71f9e0dc40668341043a04f445780050256041405080ed006e03cc40840a586e20024052802b059604a4468806e814b029411788e0819b15cc2bb81910371009e434828d004e3fa2030c80909220182064c017037102fe6be80ab1c1d02ee0bc81b8816f28fc0dc409781ca002c22a809702a100060548001003902ce0558e2c815f2494647409f924a332204dc0ab1c5101ee03980e2804f009c127406587ca0a92030c06108a500ee023808a80030004016803a80bf18d4432403b807600042ed805f015604d40d8405f8076122c31a858b0ada02ac4a587491ec2026c2ed805f01ae0e0c1fd8b47040a198202fc03b00be164c2c5800100f6019405585930aee0064031409b80be164c2c5803b000216446e58dd10c6a122c2b68f61015642d46b584c11965023631a86311c7501961b580651149018e7e18ca080bf0204000405584fa38a201dc03b00020154040839680ab164c01d858b0b2200042bb8e2b00323f0c5ce805f1a5e0234714403b805a000600180008073) (ReplayFast.packedGroup 6 0x104c004804f00b2000c0dc8e3880b3016443a8009009e008431680030372003a02cc0091cbe18b472e80031fea384a027c0731416384c72f862d1fea3972004c09500b2000c0488e2f009e008410f800500de002c1ec8bad04a618b43178ccb1c660064403888d03920022037c005124e020c05680371995013e0018059012238bc04a81bf00de249c04180c3015a25640274095804a01640018d31012328fc0de4059804a01640018091012a06fc4758021147e34ca04ac003012e0a3c6a780ef0c5a25646a64091804a01644ab80ef00a60a9c04889591acd024631989591ac90166048804506a60ebc02c821f004203bc0f680c10c9a02444938095003218cc0298cd0812b016410f81b88123016410f8003004206fc11a800a80b301640488073016e0012048c021046a1934002405984e6008404881b90c9a0164005409187160f644768a4504de18b47f384730c9a00dc666828f19fd016649380830c5e03ba012c05907c200940f880cd0fda02d4048835f0bf21f7430b86150ebe3b34843805b17b6177416f85e1041a0b2429480950f8d033600181f1004a0f8402c87ed016a02441af87dd0ebe3b34843805b17b6177411182df06020b243e287b5041d02460f883e10c82118c1b689191082210c3b0874900b6177416f8090816b07c41f080250fda01644a58ff7120e0a843b1874908c61c2402d8bdb012304741808fa2804b0f8402c81f1016a009402d87611082246428487af17b6177418082e1029e02443854025816a0f8402c8437019a246442088431fce1d241ad85dd07120b7c01240cd82920bb41f080cd06b60e24012c50b004903361f08fe7029d02d60f883e100b20d7c3ee8fe70ebe3b34417805b17b6177448c8301029e0bb40e28091a1de220a02cc1f107c201641af87dd0ebe3b34144405981220f8402c843708b2114c24380b51f8e0d6a05ac0b507c207c41c480cd1086246406987610f5e177415f85ee81a7046c02d40cd83e20a6205ac3e103e218b457b82671fed024606680cf01aa0f8406980cd051e035c3d78fe70272291405a809119d5035e83685dc81ab0f840f880d481a70334147805903e20f840698d0701ab245c1c687dd08ce3b3407b40d3819a033e4b1828d004e164c3068020819b000c066800b021a05c46e881f113721d2484c8aba819b016400180b080a70a4424b805280b30b1c21b81f107c217743d787a70ec23f9c41d805900b6245c1ad835f1232175c28583890dfe11944058753045901d603a8cd08197216c1cc40c3908a332a060d07f0f260a7a05dc10d12b2385c3168004816b245c67d40b3801602c64ab8018805300a465940a9806e3312051c58506a6042423c82751092122440d81d508660ae425240a18006371204ecd2b0946323a04dc1430002361204cc1070009023e69880071b0501f6317808e80eb00dc69b407188da0012036c0071a5d00fe3c280a4803300d400c810d007e01864ac8004807f00d401f8e190032002c11885fd00ea34e201fc035003221d40408dd3021a08dc432403580fa386471680351ba6006400580711a720f6c00b806d0aaa38d401f878519a500fe1c688a5127238fa01ace2d00c2006400580071a720f6c01a8cd303d6026201ac007007e34e200cc351010634e40508dd3003238b40558d8b0096249466980351c3200fe1c688a5014638fa01ac07d0033020c69c80a11ba600d470c81f3142e006404d8477013a0f0c22a403586a2256401a8237007e1c1c66940a18142020470c40a1810634e400b826903de033a04ec4771ff63dd447983731f7a121c29b8dd3073e38d428f8cd28137006450b8f75046611dc4ca84e111b612dc1f1833f079d020e041809b1c3221146698011050a256411b803e8137026c05a8e2c813710dc03e409981321d7c3c787dd02ba14ec1ad4099844e11641ca805a80af18c402b4093865e0602048c5c70175010e0548042811b01cc005408380e238b203ec34f016645046c54077839616042c585bb0c42077a03ac071181e38b2038c0ab000e362a036c63100c9018671680ab1b15014605580071af9010e00083ac8027385c31986c50e2a01440f88d2b043e004c00286ff105a21f436e86db057a0b1c25e8d7d0086045c08a81370a4622da028ce170e2a18cc02880050dfe20b44d2887d1afa1b741fe86da80a31c54319910f04d609dc12682bd03c61ea43d6886310fa1a2c10986dc80770fec02c81e10122081401d402f9416221c0b5818509da0c7c0c38a0b06a626cc5ce806103fa090a00ecd81003a1232003c00700da09fc001800a800f001c028836f0246010c125893d0f9e0ab401540078086004400383b100a2212c03885192086010c355867100ea00bc278855307dd0146091804304be09943e7802b00e2048c0218fcf1d7a0ec403b805100fa154c28983ee80fb144c278807d1fbd01de607839b011a09940508519010601da046c39b07624184136826504be048c02184850f9e158401583ef00e1020e03881fa80fb0914065877680e3048c021801100e208e403b40758a1e092a036c0a10371019613e8004802b117c31887e6800b003c6e780151c2a001471480650156361c49c82691c76410c0fc8e3c80cb019471e800b000a020c7144065800a38a40058637000a38a400a8e15001e373c2b68f611272)) (q (ReplayFast.packedGroup 6 0xc6e2839706a202e46e986370042171403f8028801b06e40018d6b0012000c0264001801200340008015001e383a006c00910ca00342268e2b0c5a0262006c865020e015a000c15503da000400980110016026c5388ee90019004600088650c6e00640aa801080270004007c8650c6218dc002908b003100060f6800d00120004697800f00160114432844d108a38ac6648633070e171c00c400f8012000469781ed07b200347f3864b001d00363c887af10ed0006000801307c207c400d875f1d9a20bc84385cd03c20e6448c822306021b3c42d8ff3001a07143d988828037004c1f081f10fba0d7c006801b10861d240f8878f0196058200dc78f02c2057414e83e10fba0d6c48c85d705ce3a6442c87bb04b1004e0f8800107c215b475d894b0f163f8c3b0882f0f26175c0ae829d035a008c843400190ca00241f085db02aa05147f38ee9148a0d6c1af8197070a1164005800d000a000400c86370c66389471586b9131e1634186806703320a2c46740018012000408381b900f6007c0098e271c4a006c18b800e803f002408381b900f6007a000c009020e06e403d8001003f004470740018b8e0d442be88d9002607b43c382bd03c61ebc02483870001006e0048e271a5e389405286131405005600480be802701ec0dc80118156049405c844d00be3622007c037199100060048003001e000405b8cc88003002401b8011019e38ac0058d2f1c1e0f6c009839703d600043168633028a001401a87611dd2016c3de80f921163602000c009072e07ac00583db1d761d443be8ff71de61d7c7668e27020600ec00040138012383c27e80050c5a00fc7f1401180120044009853d004e38ac00586910009004e0048011037238ac0058217098218b42538004802300242608011094e042a008c009098200dc0088027001634bc6c080a70031004600481b9072e026c6978019058e23ba007c00f000601241a88ed103722494668400f8026003c001801b01c206e42458635009202ac008800515ee00547b0880307aa0e0c86f83fb0d6500460dc804906a20d1c0108ebb02a63b340318787002202bc15e8398803700240a981671991004e001804906a22494024835106b2331476881b8801f003c00980e102a6006c00f8cdf005a334200fc3b10062000c0048cc90c6a20b4433856d1ec23aec417848b16fa2e044528383071e0e440f690350f16069c0d4859f0b42175c2ea90450d120b9c286830a803700240a9800f0026006c00189eb1991006e0018cd0802703840dc400f80060ec407a80c900710036320864512050026001800f0026003460780090036007c012802f003100960078d1b10ea22f4002401f981e0034007801b1a3607c40098875000a002400580b3060a056200dc00f002621d400280090036002c05981590c5e1bfc1ea833c8037003c0f6801310ea001400684370762006c021801f050e006200fc437001a0ec400d8043001e303c0098875000a002448d8887003e043469b8cd11c6606ac0ee401f82d6004a00dc013001e21d400282fd010a0062009cc0f001a07f4007801303e2006c0508977003e0ec41eb83b907e6256425e800508aa009404d82fd017a006407e871a804b0ec400780a109a6113405d801900f2385a00fc00f001a006c050800b0166255c432863300a6385a00dc0250027303c007800d001234ac68d81bf03da002c03581590092103c26c83d507f210bc30689f508b2114c0688088801b09a400780090026003407a80a3000a002c1038c0f0e5e006c01e81d7003e024c0e485c30ade00ac0e18aa702ea251c0ff8409074900f600780190c5e0f5c01e8d2b06ea35f201ec00f0bfa1234685401b8b0e007a009c0130b0e006c37284770027303c00780090026002c03585c502b20124207895709c2136427583f9085a10bc0298c0f0012022c198821b042a0c8c015860504c608042b7858b049a063481f81768027003c00480a3000a303c0098d2b03e20df470b862d11a6055c00c4013801e00241d880a3000a043400780251a6e18b404e400f835e002600184130012003c1d8803d0165002601e8041004200243628865018a08da004c041004200f40078009009e009464789270032104c0098cd0809f00f4004800f071a031c2748019015a0182004c0090082008401e800f089a385c00980b0801f00240208021007a000c0278865089a385c3168959001d013e01e8003001601040df8020801325740044041866e002201ec1670011004e3198864801300240de8a3f0013013c00480030082016401e8e11002602cc3a881b501520f5a009c413002500f60208587009e0164001806f007a021c00c403d8ada3d8436280b304421d4425e83d508ae047c243803c80b30104001800900de18b45058058808300840f6804f0006020c005806f00fa006448d8009009e000c010804105ea3842020c0dd0082104c03a407d91a601f40ec8613011d020e004804f00de000c01083b1016618bc75d8ecd03da1274041861303b1020e70889951b0501be037802100e601c2037c04f0012000c00288751c2203746628865006e34ac02080b30c6601662098e16809f01640278a0b0041013e02c806f009e3aec76688271e4200b47179095199a270401b8d3280df03fc02cc04f00120164432802080b328fc0018e12809f) (q (ReplayFast.packedGroup 4 0x6e439080331f1500160068a3f000e0034002800900e601447074005801201cc69581f11c1e005c13e8005157618c43b34007801a001c005800f002201cc31880708023005c00580730022004c004856d1ec2023403980350fce0f542ff8018802302ac005400f801a001c004800b00e600d40e4801715762524134827d057a0b5c169858104960014318856d1fee3f9c0f380ab02ea360c15591150056070c650400b801e0024039800b08da001431689391c55002e039800b001201cc2b68fe70946332401b8d2f07b61b1c3a88385014a01dc713400f80ba01a40048073199200d469780b901aa3602003c00d000e003c04680170022005422c86c504d2403c00d824d04960bcc1b4401b801209a4039806d03760932008c00900e6004200ac00906a201cc00a804b15020e3404f401580123aec766801700e6360424e81e704d205f42c08e2509f6241c66488451a5d001e006800f011a18dc2b68f61002a02ac003801980e624e402e8d89039e3282003c00d06a201cc025800715020e3448380ae802b003400b80730027117c032400f801201cc00b8493001e00463178054801f00240398493001e05bc036400f8012124c1d880730039003600480030372003c0058dc507b200341cb85c9024200148458034801f002400680470372) (ReplayFast.packedGroup 1 0x3016e0004002808100120014003834f00060e5c05591411ad5001e0dc8269051a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36978 : (runProg 6 (evenMask 217) (s36978,get4 s36978 0) p36978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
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
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h35 h50 h51 h53 h54 h71 h74 h75 h85 h89 h99 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36978 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5459,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u35 Z1989 35),Z6362,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2832,Z7561,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z341 71),Z3872,(R u71 Z341 71),(R u71 Z341 71)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5585,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u74 Z2181 74),Z6704,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3011,Z7819,Z3011,Z3011⟩⟩,⟨⟨Z634,Z5060,Z634,Z634⟩,⟨(R u32 Z1574 32),Z5781,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),Z6880,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3165⟩,⟨⟨Z941,Z5304,Z941,Z941⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5979,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u113 Z2552 113),Z7416,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3455⟩⟩,⟨⟨⟨Z159,Z3762,Z159,Z159⟩,⟨(R u32 Z1206 32),Z5485,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),Z6418,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2873,Z7610,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z386 71),Z4236,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R u32 Z1426 32),Z5669,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),Z6780,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3049 u121 121)⟩,⟨⟨(R Z697 u10 10),Z5104,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1606 96),Z5809,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z6952,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3236⟩,⟨⟨Z992,Z5337,Z992,Z992⟩,⟨Z1860,Z6050,Z1860,Z1860⟩,⟨Z2648,Z7465,Z2648,Z2648⟩,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3816,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 Z1247 96),Z5506,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u9 Z2090 9),Z6542,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2952,Z7741,Z2952,Z2952⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4767,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1476,Z5723,Z1476,Z1476⟩,⟨Z2303,Z6804,Z2303,Z2303⟩,Z3103⟩,⟨⟨(R u75 (R u71 Z768 71) 75),Z5184,(R u75 (R u71 Z768 71) 75),(R u75 (R u71 Z768 71) 75)⟩,⟨(R u96 Z1652 96),Z5848,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),Z6997,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3318⟩,⟨⟨Z1025,Z5377,Z1025,Z1025⟩,⟨Z1905,Z6297,Z1905,Z1905⟩,⟨Z2680,Z7487,Z2680,Z2680⟩,Z3591⟩⟩,⟨⟨⟨Z283,Z3850,Z283,Z283⟩,⟨(R u89 Z1337 89),Z5555,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2150,Z6628,Z2150,Z2150⟩,⟨Z2990,Z7765,Z2990,Z2990⟩⟩,⟨⟨(R Z590 u11 11),Z4899,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1523 32),Z5751,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,Z6847,Z2332,Z2332⟩,(R Z3131 u53 53)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5227,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z5872,Z1749,Z1749⟩,⟨(R u112 Z2481 112),Z7031,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3378⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5409,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u54 Z1943 54),Z6328,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2797,Z7530,Z2797,Z2797⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1159 21),Z5468,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u71 Z2013 71),Z6375,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2836,Z7565,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R Z348 u67 67) 71),Z3876,(R u71 (R Z348 u67 67) 71),(R u71 (R Z348 u67 67) 71)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5608,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u35 Z2197 35),Z6712,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R Z3020 u51 51),Z7827,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z653,Z5066,Z653,Z653⟩,⟨(R u32 Z1578 32),Z5786,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),Z6932,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u54 Z3176 54)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5308,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u35 Z1820 35),Z6001,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R Z2574 u118 118),Z7421,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3462⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3767,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),Z5494,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),Z6426,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2891,Z7615,Z2891,Z2891⟩⟩,⟨⟨Z405,Z4336,Z405,Z405⟩,⟨(R u96 Z1440 96),Z5692,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),Z6787,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3055⟩,⟨⟨Z705,Z5140,Z705,Z705⟩,⟨(R u32 Z1631 32),Z5814,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2404 48),Z6958,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3260⟩,⟨⟨Z1004,Z5360,Z1004,Z1004⟩,⟨(R Z1867 u99 99),Z6072,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7470,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3821,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5524,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u9 Z2099 9),Z6556,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2959,Z7747,Z2959,Z2959⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4779,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R Z1489 u25 25),Z5731,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2309,Z6811,Z2309,Z2309⟩,Z3108⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5188,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),Z5855,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),Z7009,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3328⟩,⟨⟨Z1030,Z5381,Z1030,Z1030⟩,⟨Z1917,Z6311,Z1917,Z1917⟩,⟨(R (R Z2731 u85 85) u118 118),Z7494,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3613⟩⟩,⟨⟨⟨Z289,Z3858,Z289,Z289⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5563,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2164,Z6640,Z2164,Z2164⟩,⟨(R Z2994 u121 121),Z7797,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4916,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1533 32),Z5758,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2338,Z6860,Z2338,Z2338⟩,Z3140⟩,⟨⟨Z923,Z5259,Z923,Z923⟩,⟨Z1755,Z5938,Z1755,Z1755⟩,⟨(R u112 Z2485 112),Z7036,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3394⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5414,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1957,Z6338,Z1957,Z1957⟩,⟨(R (R Z2810 u51 51) u53 53),Z7543,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3735,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u71 Z1180 71),Z5473,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u71 Z2023 71),Z6387,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2840,Z7591,Z2840,Z2840⟩⟩,⟨⟨Z353,Z3883,Z353,Z353⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5628,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u75 Z2219 75),Z6721,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3031,Z7832,Z3031,Z3031⟩⟩,⟨⟨(R Z666 u73 73),Z5071,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1582 32),Z5793,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2375 112),Z6939,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R Z3210 u118 118)⟩,⟨⟨Z980,Z5313,Z980,Z980⟩,⟨(R u35 Z1826 35),Z6017,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u113 Z2612 113),Z7447,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3495⟩⟩,⟨⟨⟨Z183,Z3774,Z183,Z183⟩,⟨(R u96 Z1232 96),Z5498,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),Z6436,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u49 Z2901 49),Z7620,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u74 Z497 74),Z4604,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1450 96),Z5706,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),Z6792,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3067⟩,⟨⟨Z740,Z5146,Z740,Z740⟩,⟨(R u96 Z1644 96),Z5831,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),Z6965,(R u48 Z2409 48),(R u48 Z2409 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1016,Z5369,Z1016,Z1016⟩,⟨Z1871,Z6080,Z1871,Z1871⟩,⟨Z2671,Z7475,Z2671,Z2671⟩,Z3525⟩⟩,⟨⟨⟨Z262,Z3826,Z262,Z262⟩,⟨Z1307,Z5538,Z1307,Z1307⟩,⟨(R Z2130 u121 121),Z6568,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2968 u50 50),Z7752,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u75 Z557 75),Z4802,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u89 Z1504 89),Z5743,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2314,Z6816,Z2314,Z2314⟩,Z3115⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5211,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5863,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2472 112),Z7016,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3337⟩,⟨⟨Z1036,Z5389,Z1036,Z1036⟩,⟨Z1922,Z6319,Z1922,Z1922⟩,⟨(R u54 Z2754 54),Z7499,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3617⟩⟩,⟨⟨⟨Z295,Z3862,Z295,Z295⟩,⟨Z1348,Z5569,Z1348,Z1348⟩,⟨Z2168,Z6652,Z2168,Z2168⟩,⟨Z2998,Z7802,Z2998,Z2998⟩⟩,⟨⟨(R u9 Z619 9),Z4955,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1547 96),Z5767,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2342,Z6866,Z2342,Z2342⟩,Z3151⟩,⟨⟨Z928,Z5265,Z928,Z928⟩,⟨Z1759,Z5954,Z1759,Z1759⟩,⟨(R u113 Z2507 113),Z7404,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3401⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5423,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1972,Z6343,Z1972,Z1972⟩,⟨Z2821,Z7548,Z2821,Z2821⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3758,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1193 71),Z5478,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u48 Z2039 48),Z6398,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2846,Z7596,Z2846,Z2846⟩⟩,⟨⟨(R u71 Z380 71),Z4124,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u32 Z1419 32),Z5648,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2236 u99 99),Z6727,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3044⟩,⟨⟨Z671,Z5097,Z671,Z671⟩,⟨(R u96 Z1602 96),Z5801,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),Z6944,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3229⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5324,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1856,Z6042,Z1856,Z1856⟩,⟨Z2628,Z7452,Z2628,Z2628⟩,Z3501⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3800,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1241 96),Z5502,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,Z6444,Z2084,Z2084⟩,⟨Z2946,Z7628,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z502 74),Z4751,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1457 96),Z5714,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),Z6799,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3080⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z5167,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨(R u96 Z1648 96),Z5836,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),Z6970,(R u112 Z2429 112),(R u112 Z2429 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1021,Z5373,Z1021,Z1021⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6096,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2676,Z7483,Z2676,Z2676⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3832,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5543,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2136,Z6608,Z2136,Z2136⟩,⟨Z2985,Z7757,Z2985,Z2985⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4812,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R Z1516 u85 85),Z5747,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2326,Z6842,Z2326,Z2326⟩,Z3124⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5219,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5867,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z7021,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3352⟩,⟨⟨Z1040,Z5403,Z1040,Z1040⟩,⟨(R u54 Z1930 54),Z6323,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7525,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,Z3632⟩⟩,⟨⟨⟨Z299,Z3868,Z299,Z299⟩,⟨Z1369,Z5580,Z1369,Z1369⟩,⟨(R u74 Z2172 74),Z6672,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3003,Z7807,Z3003,Z3003⟩⟩,⟨⟨(R u9 Z625 9),Z5007,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1557 96),Z5772,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2346,Z6871,Z2346,Z2346⟩,(R Z3156 u121 121)⟩,⟨⟨(R Z932 u81 81),Z5287,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1763,Z5972,Z1763,Z1763⟩,⟨(R u113 Z2516 113),Z7409,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3439⟩,⟨⟨(R Z1142 u85 85),Z5445,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1976 u118 118),Z6347,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2828,Z7553,Z2828,Z2828⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3704,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1147 u118 118),Z5462,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2001 u7 7),Z6364,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨Z2833,Z7562,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z342 71),Z3873,(R u71 Z342 71),(R u71 Z342 71)⟩,⟨(R u89 Z1390 89),Z5586,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u74 Z2182 74),Z6705,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3012,Z7820,Z3012,Z3012⟩⟩,⟨⟨(R u9 Z637 9),Z5062,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1575 32),Z5782,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z6881,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u54 Z3166 54)⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5305,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5980,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u113 Z2556 113),Z7417,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3456⟩⟩,⟨⟨⟨Z160,Z3763,Z160,Z160⟩,⟨(R u32 Z1209 32),Z5486,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z6420,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2876,Z7611,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z389 71),Z4240,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨(R u32 Z1430 32),Z5670,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),Z6783,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3051 u121 121)⟩,⟨⟨(R u74 Z702 74),Z5111,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1607 96),Z5811,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),Z6953,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3248⟩,⟨⟨Z993,Z5338,Z993,Z993⟩,⟨Z1863,Z6052,Z1863,Z1863⟩,⟨(R (R Z2649 u50 50) u51 51),Z7466,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3817,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1250,Z5507,Z1250,Z1250⟩,⟨(R u9 Z2093 9),Z6543,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2953,Z7742,Z2953,Z2953⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4769,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u21 Z1481 21),Z5727,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2304,Z6805,Z2304,Z2304⟩,Z3104⟩,⟨⟨Z777,Z5185,Z777,Z777⟩,⟨(R u96 Z1653 96),Z5849,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),Z6998,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3320⟩,⟨⟨Z1027,Z5378,Z1027,Z1027⟩,⟨Z1906,Z6300,Z1906,Z1906⟩,⟨(R u113 Z2718 113),Z7488,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3593⟩⟩,⟨⟨⟨Z284,Z3852,Z284,Z284⟩,⟨(R u89 Z1338 89),Z5557,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2153,Z6632,Z2153,Z2153⟩,⟨Z2991,Z7766,Z2991,Z2991⟩⟩,⟨⟨(R Z591 u10 10),Z4900,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1530 32),Z5753,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,Z6856,Z2333,Z2333⟩,Z3133⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5230,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1750,Z5895,Z1750,Z1750⟩,⟨(R u112 Z2482 112),Z7033,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3380⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5410,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1951,Z6333,Z1951,Z1951⟩,⟨Z2807,Z7539,Z2807,Z2807⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3715,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1161 21),Z5469,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2017,Z6376,Z2017,Z2017⟩,⟨Z2837,Z7566,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R Z349 u67 67) 71),Z3878,(R u71 (R Z349 u67 67) 71),(R u71 (R Z349 u67 67) 71)⟩,⟨(R u89 Z1399 89),Z5621,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u35 Z2203 35),Z6716,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R Z3021 u51 51),Z7829,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z654,Z5068,Z654,Z654⟩,⟨(R u32 Z1579 32),Z5787,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),Z6933,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3181⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5309,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u35 Z1821 35),Z6003,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 Z2602 113),Z7422,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3488⟩⟩,⟨⟨⟨Z178,Z3769,Z178,Z178⟩,⟨(R u32 Z1219 32),Z5495,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),Z6428,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2892 u118 118),Z7616,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4512,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1444 96),Z5702,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),Z6789,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3060⟩,⟨⟨Z706,Z5143,Z706,Z706⟩,⟨(R u32 Z1636 32),Z5815,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),Z6961,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3261⟩,⟨⟨Z1005,Z5362,Z1005,Z1005⟩,⟨(R Z1868 u99 99),Z6074,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2662,Z7471,Z2662,Z2662⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3823,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5534,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u9 Z2102 9),Z6558,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2962,Z7748,Z2962,Z2962⟩⟩,⟨⟨(R u75 Z544 75),Z4780,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u89 Z1498 89),Z5733,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2311,Z6812,Z2311,Z2311⟩,Z3109⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5189,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),Z5857,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z7010,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3331⟩,⟨⟨Z1031,Z5386,Z1031,Z1031⟩,⟨Z1918,Z6312,Z1918,Z1918⟩,⟨(R u54 Z2748 54),Z7495,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3614⟩⟩,⟨⟨⟨Z292,Z3859,Z292,Z292⟩,⟨(R u89 Z1342 89),Z5564,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2165,Z6644,Z2165,Z2165⟩,⟨(R Z2995 u121 121),Z7799,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u75 Z599 75),Z4926,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1534 32),Z5759,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2339,Z6861,Z2339,Z2339⟩,Z3141⟩,⟨⟨Z924,Z5260,Z924,Z924⟩,⟨Z1756,Z5946,Z1756,Z1756⟩,⟨(R u112 Z2487 112),Z7398,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3395⟩,⟨⟨(R u21 Z1101 21),Z5415,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1959,Z6340,Z1959,Z1959⟩,⟨(R (R Z2813 u51 51) u53 53),Z7544,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1181,Z5475,Z1181,Z1181⟩,⟨(R Z2024 u99 99),Z6388,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u54 Z2841 54),Z7593,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R Z377 u7 7),Z3884,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u75 Z1405 75),Z5638,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2227,Z6723,Z2227,Z2227⟩,⟨Z3032,Z7840,Z3032,Z3032⟩⟩,⟨⟨(R Z667 u73 73),Z5072,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1599 96),Z5794,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),Z6940,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3211⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5320,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u35 Z1828 35),Z6020,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u113 Z2614 113),Z7449,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3496⟩⟩,⟨⟨⟨Z186,Z3793,Z186,Z186⟩,⟨(R u96 Z1235 96),Z5499,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),Z6438,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u49 Z2904 49),Z7621,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u74 Z499 74),Z4716,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1451 96),Z5707,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),Z6793,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3075⟩,⟨⟨(R (R Z746 u7 7) u11 11),Z5147,(R (R Z746 u7 7) u11 11),(R (R Z746 u7 7) u11 11)⟩,⟨(R u96 Z1645 96),Z5832,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z6967,(R u48 Z2410 48),(R u48 Z2410 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z1017,Z5370,Z1017,Z1017⟩,⟨Z1873,Z6088,Z1873,Z1873⟩,⟨Z2672,Z7476,Z2672,Z2672⟩,Z3536⟩⟩,⟨⟨⟨Z263,Z3829,Z263,Z263⟩,⟨Z1322,Z5539,Z1322,Z1322⟩,⟨(R (R Z2133 u73 73) u121 121),Z6601,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z2970 u50 50),Z7753,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4804,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u89 Z1505 89),Z5744,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2315,Z6817,Z2315,Z2315⟩,Z3117⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5212,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5864,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2474 112),Z7018,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3339⟩,⟨⟨Z1037,Z5393,Z1037,Z1037⟩,⟨Z1923,Z6320,Z1923,Z1923⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z7500,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,Z3618⟩⟩,⟨⟨⟨Z296,Z3863,Z296,Z296⟩,⟨(R u74 Z1350 74),Z5570,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2169 74),Z6660,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2999,Z7804,Z2999,Z2999⟩⟩,⟨⟨Z621,Z4957,Z621,Z621⟩,⟨(R u96 Z1548 96),Z5768,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2343,Z6867,Z2343,Z2343⟩,(R Z3152 u121 121)⟩,⟨⟨Z929,Z5266,Z929,Z929⟩,⟨Z1760,Z5956,Z1760,Z1760⟩,⟨(R u113 Z2509 113),Z7405,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3433⟩,⟨⟨(R u54 Z1114 54),Z5427,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z1973 u118 118),Z6344,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2822,Z7549,Z2822,Z2822⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1194 71),Z5479,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u48 Z2041 48),Z6400,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u54 Z2853 54),Z7605,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R u71 Z382 71),Z4212,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u32 Z1420 32),Z5649,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),Z6728,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3046 u121 121)⟩,⟨⟨Z679,Z5100,Z679,Z679⟩,⟨(R u96 Z1603 96),Z5803,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z6946,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3232⟩,⟨⟨Z989,Z5325,Z989,Z989⟩,⟨Z1857,Z6044,Z1857,Z1857⟩,⟨Z2645,Z7461,Z2645,Z2645⟩,Z3503⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3810,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1242 96),Z5503,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2086,Z6448,Z2086,Z2086⟩,⟨Z2947,Z7630,Z2947,Z2947⟩⟩,⟨⟨(R u74 Z503 74),Z4753,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1458 96),Z5715,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z6800,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3099⟩,⟨⟨(R u75 (R u71 Z761 71) 75),Z5178,(R u75 (R u71 Z761 71) 75),(R u75 (R u71 Z761 71) 75)⟩,⟨(R u96 Z1649 96),Z5837,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z6993,(R u112 Z2430 112),(R u112 Z2430 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1022,Z5374,Z1022,Z1022⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6100,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2677,Z7484,Z2677,Z2677⟩,Z3570⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3842,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1333 u10 10),Z5547,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2138,Z6616,Z2138,Z2138⟩,⟨Z2987,Z7758,Z2987,Z2987⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4848,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1520 32),Z5748,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2327,Z6844,Z2327,Z2327⟩,(R Z3126 u53 53)⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5220,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5869,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z7024,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3357⟩,⟨⟨Z1041,Z5404,Z1041,Z1041⟩,⟨Z1931,Z6324,Z1931,Z1931⟩,⟨Z2787,Z7527,Z2787,Z2787⟩,Z3633⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3869,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,Z5581,Z1378,Z1378⟩,⟨(R u74 Z2177 74),Z6692,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3005,Z7815,Z3005,Z3005⟩⟩,⟨⟨Z628,Z5047,Z628,Z628⟩,⟨(R u96 Z1558 96),Z5775,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2347,Z6872,Z2347,Z2347⟩,(R Z3157 u121 121)⟩,⟨⟨(R Z933 u81 81),Z5288,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u35 Z1770 35),Z5976,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7410,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3451⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5453,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1977,Z6348,Z1977,Z1977⟩,⟨Z2829,Z7554,Z2829,Z2829⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z5464,Z1148,Z1148⟩,⟨Z2006,Z6372,Z2006,Z2006⟩,⟨Z2834,Z7563,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z346 71),Z3874,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u75 Z1394 75),Z5597,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2183,Z6707,Z2183,Z2183⟩,⟨Z3015,Z7821,Z3015,Z3015⟩⟩,⟨⟨Z647,Z5064,Z647,Z647⟩,⟨(R u32 Z1576 32),Z5784,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),Z6882,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u54 Z3167 54)⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5306,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1818,Z5992,Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z7419,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3458⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3764,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1210 32),Z5487,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z6422,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2887 u118 118),Z7612,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z391,Z4248,Z391,Z391⟩,⟨(R u32 Z1431 32),Z5671,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),Z6785,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3052⟩,⟨⟨(R u74 Z703 74),Z5114,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1608 96),Z5812,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),Z6955,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3252⟩,⟨⟨Z999,Z5353,Z999,Z999⟩,⟨(R Z1865 u99 99),Z6062,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7467,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3818,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1281 89),Z5508,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2095,Z6544,Z2095,Z2095⟩,⟨Z2956,Z7744,Z2956,Z2956⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4773,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1482,Z5728,Z1482,Z1482⟩,⟨Z2305,Z6808,Z2305,Z2305⟩,Z3105⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5186,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),Z5850,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),Z6999,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3322⟩,⟨⟨Z1028,Z5379,Z1028,Z1028⟩,⟨Z1911,Z6309,Z1911,Z1911⟩,⟨(R u113 Z2719 113),Z7491,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3594⟩⟩,⟨⟨⟨Z286,Z3854,Z286,Z286⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5560,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R Z2159 u10 10),Z6637,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2992,Z7767,Z2992,Z2992⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4904,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1531 32),Z5756,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2335,Z6857,Z2335,Z2335⟩,Z3134⟩,⟨⟨Z920,Z5256,Z920,Z920⟩,⟨Z1751,Z5914,Z1751,Z1751⟩,⟨(R u112 Z2483 112),Z7034,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3392⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5411,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1954,Z6334,Z1954,Z1954⟩,⟨(R (R Z2808 u51 51) u53 53),Z7540,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1163 21),Z5470,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u71 Z2018 71),Z6380,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2838,Z7589,Z2838,Z2838⟩⟩,⟨⟨(R u71 (R Z351 u67 67) 71),Z3880,(R u71 (R Z351 u67 67) 71),(R u71 (R Z351 u67 67) 71)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5622,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R Z2212 u11 11),Z6717,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3023 u51 51),Z7830,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z660,Z5069,Z660,Z660⟩,⟨(R u32 Z1580 32),Z5791,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),Z6936,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R Z3206 u118 118)⟩,⟨⟨Z967,Z5310,Z967,Z967⟩,⟨(R u35 Z1822 35),Z6008,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2603 113),Z7445,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3489⟩⟩,⟨⟨⟨Z179,Z3771,Z179,Z179⟩,⟨(R u32 Z1221 32),Z5496,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),Z6433,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u49 Z2895 49),Z7617,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z4536,(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u96 Z1445 96),Z5703,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),Z6790,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3061⟩,⟨⟨(R u74 Z714 74),Z5144,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1642 32),Z5816,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),Z6963,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3262⟩,⟨⟨Z1014,Z5363,Z1014,Z1014⟩,⟨(R Z1869 u99 99),Z6076,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2667,Z7472,Z2667,Z2667⟩,Z3522⟩⟩,⟨⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5536,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2104 u33 33),Z6560,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2965,Z7750,Z2965,Z2965⟩⟩,⟨⟨(R u75 Z545 75),Z4782,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u89 Z1499 89),Z5734,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2312,Z6814,Z2312,Z2312⟩,Z3111⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5193,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z5859,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2467 48),Z7013,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3333⟩,⟨⟨Z1034,Z5387,Z1034,Z1034⟩,⟨Z1919,Z6317,Z1919,Z1919⟩,⟨(R u54 Z2749 54),Z7497,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3615⟩⟩,⟨⟨⟨Z293,Z3860,Z293,Z293⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5565,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u74 Z2166 74),Z6645,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z2996 u121 121),Z7800,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z611,Z4932,Z611,Z611⟩,⟨(R u32 Z1535 32),Z5764,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2340,Z6863,Z2340,Z2340⟩,Z3146⟩,⟨⟨Z925,Z5263,Z925,Z925⟩,⟨Z1757,Z5950,Z1757,Z1757⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7401,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3397⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5416,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1963,Z6341,Z1963,Z1963⟩,⟨Z2815,Z7545,Z2815,Z2815⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1184 71),Z5476,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u48 Z2032 48),Z6392,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u54 Z2843 54),Z7594,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R Z378 u7 7),Z3885,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨(R u75 Z1406 75),Z5643,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2228 75),Z6724,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3034,Z7841,Z3034,Z3034⟩⟩,⟨⟨(R Z669 u73 73),Z5073,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1600 96),Z5798,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),Z6942,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3222⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5322,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1834,Z6024,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z7450,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3498⟩⟩,⟨⟨⟨Z187,Z3794,Z187,Z187⟩,⟨(R u96 Z1236 96),Z5500,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),Z6440,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u49 Z2907 49),Z7622,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u74 Z500 74),Z4720,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1452 96),Z5708,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),Z6796,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3077⟩,⟨⟨(R Z747 u11 11),Z5152,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1646 96),Z5833,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z6968,(R u48 Z2411 48),(R u48 Z2411 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1018,Z5371,Z1018,Z1018⟩,⟨(R (R Z1892 u33 33) u53 53),Z6089,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2674,Z7477,Z2674,Z2674⟩,Z3540⟩⟩,⟨⟨⟨Z267,Z3830,Z267,Z267⟩,⟨Z1325,Z5540,Z1325,Z1325⟩,⟨(R (R Z2134 u73 73) u121 121),Z6603,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2971 u50 50),Z7755,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4808,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1508,Z5745,Z1508,Z1508⟩,⟨Z2318,Z6840,Z2318,Z2318⟩,Z3118⟩,⟨⟨Z883,Z5213,Z883,Z883⟩,⟨Z1712,Z5865,Z1712,Z1712⟩,⟨(R u112 Z2475 112),Z7019,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3341⟩,⟨⟨Z1038,Z5394,Z1038,Z1038⟩,⟨Z1924,Z6321,Z1924,Z1924⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z7523,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,Z3619⟩⟩,⟨⟨⟨Z297,Z3864,Z297,Z297⟩,⟨(R u74 Z1353 74),Z5578,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2170,Z6664,Z2170,Z2170⟩,⟨Z3000,Z7805,Z3000,Z3000⟩⟩,⟨⟨Z622,Z4961,Z622,Z622⟩,⟨(R u96 Z1549 96),Z5770,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2344,Z6868,Z2344,Z2344⟩,(R Z3153 u121 121)⟩,⟨⟨(R Z930 u81 81),Z5267,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1761,Z5969,Z1761,Z1761⟩,⟨(R u113 Z2511 113),Z7407,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3434⟩,⟨⟨Z1133,Z5429,Z1133,Z1133⟩,⟨(R Z1974 u118 118),Z6345,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2823,Z7550,Z2823,Z2823⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨(R Z1196 u85 85),Z5480,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2047 48),Z6410,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2865,Z7606,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z383 71),Z4220,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u32 Z1424 32),Z5658,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2248 48),Z6730,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3047 u121 121)⟩,⟨⟨(R Z694 u10 10),Z5101,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1604 96),Z5804,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z6949,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3234⟩,⟨⟨Z990,Z5330,Z990,Z990⟩,⟨Z1858,Z6046,Z1858,Z1858⟩,⟨Z2646,Z7462,Z2646,Z2646⟩,Z3505⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3811,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1244 96),Z5504,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u9 Z2087 9),Z6540,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2949,Z7631,Z2949,Z2949⟩⟩,⟨⟨(R u74 Z504 74),Z4757,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1466,Z5720,Z1466,Z1466⟩,⟨Z2295,Z6802,Z2295,Z2295⟩,Z3100⟩,⟨⟨(R u71 Z765 71),Z5179,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u96 Z1650 96),Z5845,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),Z6994,(R u112 Z2431 112),(R u112 Z2431 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1023,Z5375,Z1023,Z1023⟩,⟨Z1899,Z6294,Z1899,Z1899⟩,⟨Z2678,Z7485,Z2678,Z2678⟩,Z3572⟩⟩,⟨⟨⟨Z281,Z3847,Z281,Z281⟩,⟨(R u89 Z1335 89),Z5548,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2141,Z6620,Z2141,Z2141⟩,⟨Z2988,Z7763,Z2988,Z2988⟩⟩,⟨⟨Z565,Z4854,Z565,Z565⟩,⟨(R u32 Z1521 32),Z5749,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,Z6845,Z2329,Z2329⟩,(R Z3127 u53 53)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5221,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5870,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),Z7025,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3372⟩,⟨⟨(R u21 Z1044 21),Z5405,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u54 Z1932 54),Z6325,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2795,Z7528,Z2795,Z2795⟩,Z3635⟩⟩,⟨⟨⟨(R u71 Z336 71),Z3870,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R (R Z1383 u11 11) u25 25),Z5582,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u74 Z2178 74),Z6696,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3006,Z7816,Z3006,Z3006⟩⟩,⟨⟨(R u9 Z630 9),Z5053,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1559 96),Z5776,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2348,Z6873,Z2348,Z2348⟩,Z3158⟩,⟨⟨(R Z934 u81 81),Z5290,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5977,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u113 Z2550 113),Z7413,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3452⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5454,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u35 Z1978 35),Z6350,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2830,Z7555,Z2830,Z2830⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3710,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u21 Z1149 21),Z5467,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u71 Z2007 71),Z6373,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2835,Z7564,Z2835,Z2835⟩⟩,⟨⟨(R u71 (R Z347 u67 67) 71),Z3875,(R u71 (R Z347 u67 67) 71),(R u71 (R Z347 u67 67) 71)⟩,⟨(R u89 Z1397 89),Z5603,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2189,Z6708,Z2189,Z2189⟩,⟨Z3018,Z7822,Z3018,Z3018⟩⟩,⟨⟨Z652,Z5065,Z652,Z652⟩,⟨(R u32 Z1577 32),Z5785,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2359 48),Z6883,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u54 Z3175 54)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5307,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u35 Z1819 35),Z6000,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u113 Z2558 113),Z7420,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3460⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3765,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1215 32),Z5492,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2064 112),Z6424,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2890 u118 118),Z7614,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z398,Z4276,Z398,Z398⟩,⟨(R u32 Z1432 32),Z5679,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),Z6786,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3054⟩,⟨⟨(R u74 Z704 74),Z5137,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1628 32),Z5813,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),Z6956,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3258⟩,⟨⟨Z1002,Z5359,Z1002,Z1002⟩,⟨(R Z1866 u99 99),Z6064,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7468,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3820,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5516,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u9 Z2096 9),Z6548,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2958,Z7746,Z2958,Z2958⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4776,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u21 Z1486 21),Z5730,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2306,Z6810,Z2306,Z2306⟩,Z3106⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5187,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z5854,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),Z7000,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3326⟩,⟨⟨Z1029,Z5380,Z1029,Z1029⟩,⟨Z1912,Z6310,Z1912,Z1912⟩,⟨(R u113 Z2724 113),Z7493,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3595⟩⟩,⟨⟨⟨Z287,Z3855,Z287,Z287⟩,⟨(R u89 Z1340 89),Z5561,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2162 u10 10),Z6639,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2993 u121 121),Z7768,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4910,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1532 32),Z5757,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2337,Z6859,Z2337,Z2337⟩,Z3139⟩,⟨⟨Z922,Z5258,Z922,Z922⟩,⟨Z1752,Z5922,Z1752,Z1752⟩,⟨(R u112 Z2484 112),Z7035,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3393⟩,⟨⟨Z1095,Z5413,Z1095,Z1095⟩,⟨Z1955,Z6336,Z1955,Z1955⟩,⟨(R (R Z2809 u51 51) u53 53),Z7542,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1173 u7 7),Z5471,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u71 Z2019 71),Z6385,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2839,Z7590,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R Z352 u67 67) 71),Z3881,(R u71 (R Z352 u67 67) 71),(R u71 (R Z352 u67 67) 71)⟩,⟨(R u89 Z1401 89),Z5624,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2218,Z6718,Z2218,Z2218⟩,⟨(R Z3025 u51 51),Z7831,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R Z665 u73 73),Z5070,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1581 32),Z5792,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),Z6938,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R Z3208 u118 118)⟩,⟨⟨Z969,Z5312,Z969,Z969⟩,⟨(R u35 Z1824 35),Z6016,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2605 113),Z7446,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3491⟩⟩,⟨⟨⟨Z180,Z3773,Z180,Z180⟩,⟨(R u96 Z1229 96),Z5497,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),Z6435,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u49 Z2898 49),Z7619,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u74 Z496 74),Z4556,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1446 96),Z5704,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),Z6791,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3066⟩,⟨⟨Z721,Z5145,Z721,Z721⟩,⟨(R u96 Z1643 96),Z5819,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),Z6964,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3264⟩,⟨⟨Z1015,Z5368,Z1015,Z1015⟩,⟨Z1870,Z6077,Z1870,Z1870⟩,⟨Z2670,Z7473,Z2670,Z2670⟩,Z3524⟩⟩,⟨⟨⟨Z261,Z3825,Z261,Z261⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5537,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z6564,Z2110,Z2110⟩,⟨(R Z2967 u50 50),Z7751,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u75 Z548 75),Z4783,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1502,Z5739,Z1502,Z1502⟩,⟨Z2313,Z6815,Z2313,Z2313⟩,Z3112⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5197,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5860,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2471 48),Z7014,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3335⟩,⟨⟨Z1035,Z5388,Z1035,Z1035⟩,⟨Z1920,Z6318,Z1920,Z1920⟩,⟨(R u54 Z2750 54),Z7498,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3616⟩⟩,⟨⟨⟨Z294,Z3861,Z294,Z294⟩,⟨(R u74 Z1347 74),Z5568,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2167,Z6648,Z2167,Z2167⟩,⟨(R Z2997 u121 121),Z7801,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z618,Z4935,Z618,Z618⟩,⟨(R u96 Z1546 96),Z5765,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2341,Z6865,Z2341,Z2341⟩,Z3147⟩,⟨⟨Z927,Z5264,Z927,Z927⟩,⟨Z1758,Z5951,Z1758,Z1758⟩,⟨(R u113 Z2506 113),Z7403,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3399⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5422,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R Z1971 u118 118),Z6342,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2818,Z7546,Z2818,Z2818⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3756,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1192,Z5477,Z1192,Z1192⟩,⟨(R u48 Z2035 48),Z6396,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u54 Z2844 54),Z7595,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z379,Z3886,Z379,Z379⟩,⟨(R u32 Z1418 32),Z5647,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2231 75),Z6725,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3035,Z7852,Z3035,Z3035⟩⟩,⟨⟨(R Z670 u73 73),Z5093,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1601 96),Z5800,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z6943,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3223⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5323,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1844,Z6028,Z1844,Z1844⟩,⟨(R Z2626 u99 99),Z7451,(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3500⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3799,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1238 96),Z5501,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨(R u49 Z2910 49),Z7627,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u74 Z501 74),Z4732,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1456 96),Z5712,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),Z6798,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3078⟩,⟨⟨(R Z748 u7 7),Z5164,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u96 Z1647 96),Z5835,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),Z6969,(R u112 Z2428 112),(R u112 Z2428 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1019,Z5372,Z1019,Z1019⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6092,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2675,Z7478,Z2675,Z2675⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3831,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1328 u10 10) u25 25),Z5541,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6604,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2984,Z7756,Z2984,Z2984⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4811,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u89 Z1511 89),Z5746,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2319,Z6841,Z2319,Z2319⟩,Z3121⟩,⟨⟨Z894,Z5217,Z894,Z894⟩,⟨Z1723,Z5866,Z1723,Z1723⟩,⟨(R u112 Z2476 112),Z7020,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3351⟩,⟨⟨Z1039,Z5401,Z1039,Z1039⟩,⟨(R u54 Z1927 54),Z6322,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7524,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,Z3620⟩⟩,⟨⟨⟨Z298,Z3866,Z298,Z298⟩,⟨Z1360,Z5579,Z1360,Z1360⟩,⟨(R u74 Z2171 74),Z6668,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3002,Z7806,Z3002,Z3002⟩⟩,⟨⟨(R u9 Z624 9),Z5001,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1556 96),Z5771,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2345,Z6870,Z2345,Z2345⟩,(R Z3154 u121 121)⟩,⟨⟨(R Z931 u81 81),Z5281,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1762,Z5970,Z1762,Z1762⟩,⟨(R u113 Z2513 113),Z7408,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3437⟩,⟨⟨Z1138,Z5430,Z1138,Z1138⟩,⟨(R Z1975 u118 118),Z6346,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2827,Z7551,Z2827,Z2827⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨Z158,Z3761,Z158,Z158⟩,⟨(R u32 Z1203 32),Z5484,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),Z6412,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2872,Z7609,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z385 71),Z4224,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u32 Z1425 32),Z5668,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),Z6779,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3048 u121 121)⟩,⟨⟨Z695,Z5103,Z695,Z695⟩,⟨(R u96 Z1605 96),Z5807,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),Z6951,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3235⟩,⟨⟨Z991,Z5336,Z991,Z991⟩,⟨Z1859,Z6048,Z1859,Z1859⟩,⟨Z2647,Z7464,Z2647,Z2647⟩,Z3506⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3813,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1245 96),Z5505,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2089,Z6541,Z2089,Z2089⟩,⟨Z2950,Z7632,Z2950,Z2950⟩⟩,⟨⟨(R u74 Z505 74),Z4763,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u21 Z1474 21),Z5721,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2300,Z6803,Z2300,Z2300⟩,Z3101⟩,⟨⟨(R u75 (R u71 Z767 71) 75),Z5183,(R u75 (R u71 Z767 71) 75),(R u75 (R u71 Z767 71) 75)⟩,⟨(R u96 Z1651 96),Z5847,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),Z6995,(R u112 Z2432 112),(R u112 Z2432 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1024,Z5376,Z1024,Z1024⟩,⟨Z1900,Z6296,Z1900,Z1900⟩,⟨Z2679,Z7486,Z2679,Z2679⟩,Z3589⟩⟩,⟨⟨⟨Z282,Z3849,Z282,Z282⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5550,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2144,Z6624,Z2144,Z2144⟩,⟨Z2989,Z7764,Z2989,Z2989⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4875,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1522 32),Z5750,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2331,Z6846,Z2331,Z2331⟩,(R Z3130 u53 53)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5224,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5871,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),Z7026,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3375⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5408,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u54 Z1934 54),Z6326,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2796,Z7529,Z2796,Z2796⟩,Z3637⟩⟩,⟨⟨⟨(R u71 Z340 71),Z3871,(R u71 Z340 71),(R u71 Z340 71)⟩,⟨(R u89 Z1388 89),Z5584,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u74 Z2180 74),Z6700,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3009,Z7817,Z3009,Z3009⟩⟩,⟨⟨(R u9 Z631 9),Z5058,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1561 96),Z5779,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z6879,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u54 Z3163 54)⟩,⟨⟨Z936,Z5303,Z936,Z936⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5978,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u113 Z2551 113),Z7415,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3454⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5455,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u35 Z1988 35),Z6352,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨Z2831,Z7556,Z2831,Z2831⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36978 ok36978)
