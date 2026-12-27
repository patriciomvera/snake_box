import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s12239 : Store4 := (node (node (node (node (node (lf 90117) (lf 8560262142083443753096) (lf 3260743) (lf 90117)) (node (lf 6107389963) (lf 135254830153943) (lf 76974940848136) (lf 6107389963)) (node (lf 12684992677) (lf 16577781927) (lf 134149948997646) (lf 12684992677)) (node (lf 12685107373) (lf 1144052860663316666) (lf 137454523727976) (lf 12685107373))) (node (node (lf 109962438312073) (lf 5167947789) (lf 3408225) (lf 109962438312073)) (node (lf 1315075283132653572) (lf 138003676356811) (lf 107761266884616) (lf 1315075283132653572)) (node (lf 16174686383) (lf 876619) (lf 108864805060676) (lf 16174686383)) (node (lf 17114325167) (lf 3195139) (lf 17114325167) (lf 17114325167))) (node (node (lf 1171471) (lf 113813078204559) (lf 3252619) (lf 1171471)) (node (lf 1384489) (lf 14967070927) (lf 107761535320076) (lf 1384489)) (node (lf 16443187381) (lf 9298276040563618513108) (lf 135255500439656) (lf 16443187381)) (node (lf 116561924391109) (lf 3244303) (lf 116561924391109) (lf 116561924391109))) (node (node (lf 114908697059465) (lf 22683533398) (lf 9371630615761105649680) (lf 114908697059465)) (node (lf 128104984289445) (lf 2900074) (lf 90169483231246) (lf 128104984289445)) (node (lf 16711622839) (lf 13872496543862660726840) (lf 135251071254566) (lf 16711622839)) (node (lf 57729259987013) (lf 3277107) (lf 57729259987013) (lf 57729259987013)))) (node (node (node (lf 4630585349) (lf 12175256455500821782538) (lf 3244363) (lf 4630585349)) (node (lf 1279072875734867980) (lf 16711885015) (lf 107761266884616) (lf 1279072875734867980)) (node (lf 1433647) (lf 66528037642313) (lf 107763145932836) (lf 1433647)) (node (lf 12684992669) (lf 8389615733) (lf 12684992669) (lf 12684992669))) (node (node (lf 122891) (lf 112713566560397) (lf 3195235) (lf 122891)) (node (lf 125355869667493) (lf 137453853434058) (lf 8560199052099731406856) (lf 125355869667493)) (node (lf 16174686377) (lf 8389484589) (lf 135253084520516) (lf 16174686377)) (node (lf 1564857) (lf 3293443) (lf 1564857) (lf 1564857))) (node (node (lf 9961593105864873598986) (lf 999913480378695822) (lf 3219847) (lf 9961593105864873598986)) (node (lf 57727649128485) (lf 17114587351) (lf 134149814779916) (lf 57727649128485)) (node (lf 3825655847) (lf 9298276040562678857908) (lf 135256305746036) (lf 3825655847)) (node (lf 1630279) (lf 3440925) (lf 1630279) (lf 1630279))) (node (node (lf 936845489248239752) (lf 6241820741) (lf 7379400274593406222360) (lf 936845489248239752)) (node (lf 6789194545579406164104) (lf 16242229476) (lf 127552879132686) (lf 6789194545579406164104)) (node (lf 12416524441) (lf 136905641238713) (lf 134153572876356) (lf 12416524441)) (node (lf 114912455614661) (lf 3506485) (lf 114912455614661) (lf 114912455614661)))) (node (node (node (lf 13745036271621) (lf 120410416455883) (lf 3195219) (lf 13745036271621)) (node (lf 4228112399) (lf 16711885001) (lf 1114120) (lf 4228112399)) (node (lf 11745419407) (lf 128108474212521) (lf 134151425392676) (lf 11745419407)) (node (lf 8523341879) (lf 139104597278908) (lf 8523341879) (lf 8523341879))) (node (node (lf 80999653353768227677749252) (lf 1695823) (lf 3342691) (lf 80999653353768227677749252)) (node (lf 1324087980348211239) (lf 14832853197) (lf 134149546344456) (lf 1324087980348211239)) (node (lf 20535787574) (lf 16174940336) (lf 135253218738246) (lf 20535787574)) (node (lf 1515697) (lf 3449251) (lf 1515697) (lf 1515697))) (node (node (lf 113260302041231) (lf 14027448465) (lf 3441023) (lf 113260302041231)) (node (lf 101716168335525) (lf 1585318752055656528) (lf 107761535320076) (lf 101716168335525)) (node (lf 135802102669479) (lf 69826975031351) (lf 9224254832549881741348) (lf 135802102669479)) (node (lf 179226167279687) (lf 3260709) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 1482909) (lf 14564368581) (lf 7379517368183718068248) (lf 1482909)) (node (lf 12550791341) (lf 16443547845) (lf 137448483930126) (lf 12550791341)) (node (lf 1007675) (lf 2056315) (lf 111063962566726) (lf 1007675)) (node (lf 119310502125705) (lf 3522881) (lf 119310502125705) (lf 119310502125705)))) (node (node (node (lf 110512261243017) (lf 1679437) (lf 3342675) (lf 110512261243017)) (node (lf 14899724447) (lf 745547) (lf 90169080578056) (lf 14899724447)) (node (lf 7583703057) (lf 9150634525732254580904) (lf 1359910) (lf 7583703057)) (node (lf 17114325179) (lf 140204578693311) (lf 17114325179) (lf 17114325179))) (node (node (lf 94568470151309) (lf 114912858300615) (lf 3285391) (lf 94568470151309)) (node (lf 100067236446375) (lf 16980353229) (lf 7231763265011608305676) (lf 100067236446375)) (node (lf 7852171301) (lf 137455464251635) (lf 135253487173706) (lf 7852171301)) (node (lf 1459208065542299652) (lf 3293449) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 9346855575561) (lf 14027399313) (lf 8043465042451602014224) (lf 9346855575561)) (node (lf 101716168335497) (lf 1810649) (lf 9076842996352382992396) (lf 101716168335497)) (node (lf 8120639543) (lf 9372063017957968363734) (lf 8560172046994641551398) (lf 8120639543)) (node (lf 126457663258823) (lf 3309863) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 14563877001) (lf 5973401671) (lf 9150485876150976970798) (lf 14563877001)) (node (lf 1417261) (lf 16577798375) (lf 111060204470286) (lf 1417261)) (node (lf 4094074909) (lf 140204713140443) (lf 137452510462026) (lf 4094074909)) (node (lf 128107668906181) (lf 3293509) (lf 128107668906181) (lf 128107668906181))))) (node (node (node (node (lf 17314168836) (lf 1663051) (lf 3293511) (lf 17314168836)) (node (lf 1270064576834289692) (lf 5973401673) (lf 7453124191697502322696) (lf 1270064576834289692)) (node (lf 11611185293) (lf 15503777959) (lf 135249460641806) (lf 11611185293)) (node (lf 16980091067) (lf 1135045111048782010) (lf 135256305746036) (lf 16980091067))) (node (node (lf 1006739467) (lf 114912724082885) (lf 3514795) (lf 1006739467)) (node (lf 1315079681179164676) (lf 122060556427466) (lf 9076680864566774104072) (lf 1315079681179164676)) (node (lf 11879686313) (lf 8255266891) (lf 111063828348996) (lf 11879686313)) (node (lf 9371806279240076607646) (lf 3227907) (lf 9371806279240076607646) (lf 9371806279240076607646))) (node (node (lf 25840603766799) (lf 122609439694991) (lf 3424633) (lf 25840603766799)) (node (lf 22542605918217) (lf 17114587355) (lf 111060070252556) (lf 22542605918217)) (node (lf 12685058213) (lf 9298276040563618382004) (lf 1998964) (lf 12685058213)) (node (lf 125358017413317) (lf 3244315) (lf 125358017413317) (lf 125358017413317))) (node (node (lf 792713258540826760) (lf 1744981) (lf 7379517363785671557136) (lf 792713258540826760)) (node (lf 101716168319113) (lf 1892581) (lf 91268994875406) (lf 101716168319113)) (node (lf 12416622761) (lf 136905775554793) (lf 108864805060676) (lf 12416622761)) (node (lf 40136939708425) (lf 3309875) (lf 40136939708425) (lf 40136939708425)))) (node (node (node (lf 2483134469) (lf 12175328513094859710474) (lf 3293515) (lf 2483134469)) (node (lf 12684861581) (lf 14564384921) (lf 108860778528776) (lf 12684861581)) (node (lf 11879702695) (lf 1621357445551554600) (lf 111061680865316) (lf 11879702695)) (node (lf 16980091053) (lf 139105067245789) (lf 16980091053) (lf 16980091053))) (node (node (lf 5033287691) (lf 121509793849485) (lf 3228003) (lf 5033287691)) (node (lf 125356406538405) (lf 6241820701) (lf 111059801817096) (lf 125356406538405)) (node (lf 3959873589) (lf 7181279277) (lf 137452107808836) (lf 3959873589)) (node (lf 1564849) (lf 3318163) (lf 1564849) (lf 1564849))) (node (node (lf 113811198713999) (lf 14027448525) (lf 3244411) (lf 113811198713999)) (node (lf 57728185999397) (lf 14967038111) (lf 135249326424076) (lf 57728185999397)) (node (lf 4228309031) (lf 2023543) (lf 7231871364596804927524) (lf 4228309031)) (node (lf 47834058006599) (lf 3490079) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 1286297) (lf 7852499029) (lf 9371648634557661675544) (lf 1286297)) (node (lf 8560118009301034123428) (lf 16443580645) (lf 1163278) (lf 8560118009301034123428)) (node (lf 16711622825) (lf 1121531563521802424) (lf 135253084520516) (lf 16711622825)) (node (lf 119310502125765) (lf 3506487) (lf 119310502125765) (lf 119310502125765)))) (node (node (node (lf 40133315338245) (lf 13826097355) (lf 3227987) (lf 40133315338245)) (node (lf 6375596047) (lf 16711884953) (lf 134149546344456) (lf 6375596047)) (node (lf 12819226767) (lf 136904835670185) (lf 107763280150566) (lf 12819226767)) (node (lf 12819325111) (lf 14093884496544902398014) (lf 12819325111) (lf 12819325111))) (node (node (lf 81000834017446539126980612) (lf 44535523139655) (lf 3211625) (lf 81000834017446539126980612)) (node (lf 161631296618535) (lf 16980353243) (lf 135249057988616) (lf 161631296618535)) (node (lf 1482805) (lf 16577896691) (lf 127556905664586) (lf 1482805)) (node (lf 104466222612656) (lf 3514795) (lf 104466222612656) (lf 104466222612656))) (node (node (lf 113261375783055) (lf 14027432137) (lf 6715299469142098378768) (lf 113261375783055)) (node (lf 92919941079177) (lf 1827037) (lf 108861046964236) (lf 92919941079177)) (node (lf 135802505322663) (lf 1684412239320891446) (lf 9076707901557701165092) (lf 135802505322663)) (node (lf 179226167328839) (lf 3309861) (lf 179226167328839) (lf 179226167328839))) (node (node (lf 1745053) (lf 14832804037) (lf 8855337958876459368472) (lf 1745053)) (node (lf 1425580) (lf 16443547813) (lf 8560172033800502018062) (lf 1425580)) (node (lf 16845873339) (lf 69827377979483) (lf 135253218738246) (lf 16845873339)) (node (lf 128106595147913) (lf 3178821) (lf 128106595147913) (lf 128106595147913)))) (node (node (node (lf 92369178460297) (lf 5167996997) (lf 3391829) (lf 92369178460297)) (node (lf 1351717) (lf 1007707) (lf 7231871349203642138632) (lf 1351717)) (node (lf 11879702701) (lf 9150666052579047833768) (lf 134151559610406) (lf 11879702701)) (node (lf 12819292335) (lf 140204243140798) (lf 12819292335) (lf 12819292335))) (node (node (lf 112160656195725) (lf 114912858300559) (lf 3277173) (lf 112160656195725)) (node (lf 126455515512999) (lf 14832738461) (lf 78074720927756) (lf 126455515512999)) (node (lf 11363716799950966136868) (lf 2007157) (lf 137452510462026) (lf 11363716799950966136868)) (node (lf 1459212463588810756) (lf 3326217) (lf 1459212463588810756) (lf 1459212463588810756))) (node (node (lf 26939175854089) (lf 185823505596500) (lf 8855121781696298680336) (lf 26939175854089)) (node (lf 128105521160359) (lf 1810641) (lf 134149814779916) (lf 128105521160359)) (node (lf 12416639157) (lf 9372063017957968232630) (lf 107763280150566) (lf 12416639157)) (node (lf 126458200129735) (lf 3326247) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 119309428007049) (lf 6376054855) (lf 76974940848136) (lf 119309428007049)) (node (lf 3020201997) (lf 15638257863) (lf 9002920913168100835342) (lf 3020201997)) (node (lf 8389107765) (lf 139105067032763) (lf 9224471026222716846154) (lf 8389107765)) (node (lf 119310502109321) (lf 3342661) (lf 119310502109321) (lf 119310502109321))))) (node (node (node (node (lf 872488965) (lf 58829174317131) (lf 3342663) (lf 872488965)) (node (lf 1270064576834273290) (lf 14564384981) (lf 8559928836122088685576) (lf 1270064576834273290)) (node (lf 12684992653) (lf 1108013067185733798) (lf 137448483930126) (lf 12684992653)) (node (lf 12685058221) (lf 1144052310303523002) (lf 137455329034356) (lf 12685058221))) (node (node (lf 106507) (lf 114912724082829) (lf 3539297) (lf 106507)) (node (lf 1315079681447600132) (lf 137453853442267) (lf 9224254817156718952456) (lf 1315079681447600132)) (node (lf 11879686289) (lf 7584178221) (lf 127556503011396) (lf 11879686289)) (node (lf 1441185969646010416) (lf 3252619) (lf 1441185969646010416) (lf 1441185969646010416))) (node (node (lf 9961448981879765196810) (lf 8191291231262545068174) (lf 3449251) (lf 9961448981879765196810)) (node (lf 57727112241189) (lf 14967070879) (lf 127552744914956) (lf 57727112241189)) (node (lf 16443154597) (lf 9150688575524852891828) (lf 2015350) (lf 16443154597)) (node (lf 125358554284229) (lf 3277083) (lf 125358554284229) (lf 125358554284229))) (node (node (lf 936845489248256140) (lf 5973385285) (lf 7896107262643771342864) (lf 936845489248256140)) (node (lf 128105521160357) (lf 1990885) (lf 107761669537806) (lf 128105521160357)) (node (lf 12416622745) (lf 136905775456473) (lf 111063828348996) (lf 12416622745)) (node (lf 57729259986953) (lf 3326259) (lf 57729259986953) (lf 57729259986953)))) (node (node (node (lf 4630618117) (lf 12175328519691929477130) (lf 3342667) (lf 4630618117)) (node (lf 14832345229) (lf 14564368585) (lf 111059801817096) (lf 14832345229)) (node (lf 11879702671) (lf 1621361843598065704) (lf 127554355527716) (lf 11879702671)) (node (lf 1564735) (lf 139105067245757) (lf 1564735) (lf 1564735))) (node (node (lf 614411) (lf 990906280989769868) (lf 3260771) (lf 614411)) (node (lf 125356406571173) (lf 8389369885) (lf 127552476479496) (lf 125356406571173)) (node (lf 20535754804) (lf 8389238829) (lf 111063962566726) (lf 20535754804)) (node (lf 1548473) (lf 3326211) (lf 1548473) (lf 1548473))) (node (node (lf 113811198828687) (lf 14027448521) (lf 3277179) (lf 113811198828687)) (node (lf 57727112224777) (lf 17114587343) (lf 7231862344203410636812) (lf 57727112224777)) (node (lf 7986405415) (lf 69827109511223) (lf 8560172045895129923620) (lf 7986405415)) (node (lf 1468220762757857351) (lf 3178789) (lf 1468220762757857351) (lf 1468220762757857351))) (node (node (lf 1482905) (lf 7852433477) (lf 6715326495137909162008) (lf 1482905)) (node (lf 8560118009301034123400) (lf 15638241477) (lf 134149948997646) (lf 8560118009301034123400)) (node (lf 1531963) (lf 1121531562716496056) (lf 137452107808836) (lf 1531963)) (node (lf 128106595147973) (lf 3350935) (lf 128106595147973) (lf 128106595147973)))) (node (node (node (lf 40133852209157) (lf 14631403723) (lf 3277139) (lf 40133852209157)) (node (lf 1288081174635470862) (lf 1794139) (lf 135249057988616) (lf 1288081174635470862)) (node (lf 105015105872015) (lf 9150666052579048063176) (lf 111061815083046) (lf 105015105872015)) (node (lf 12819325103) (lf 140204578889951) (lf 12819325103) (lf 12819325103))) (node (node (lf 112711552868493) (lf 52232104534087) (lf 3309929) (lf 112711552868493)) (node (lf 161631833489447) (lf 14832853149) (lf 137448081276936) (lf 161631833489447)) (node (lf 3825639461) (lf 16846332147) (lf 1654858) (lf 3825639461)) (node (lf 1613893) (lf 3547567) (lf 1613893) (lf 1613893))) (node (node (lf 113261375897743) (lf 16174948557) (lf 7379382255796850196496) (lf 113261375897743)) (node (lf 128104447402149) (lf 1827033) (lf 111060070252556) (lf 128104447402149)) (node (lf 104465954168998) (lf 136905775538391) (lf 9224281854147646013476) (lf 104465954168998)) (node (lf 118211393167559) (lf 3326245) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 116560313417880) (lf 16443416773) (lf 9298059816646293913624) (lf 116560313417880)) (node (lf 1523884) (lf 15369543845) (lf 107761669537806) (lf 1523884)) (node (lf 16845889723) (lf 13946297033705294348346) (lf 127556905664586) (lf 16845889723)) (node (lf 128107132035269) (lf 3195205) (lf 128107132035269) (lf 128107132035269)))) (node (node (node (lf 109961364504713) (lf 6241755211) (lf 3490133) (lf 109961364504713)) (node (lf 29139809902597) (lf 8255135819) (lf 7453367386077380771848) (lf 29139809902597)) (node (lf 11879702697) (lf 9150666052578913616040) (lf 135251071254566) (lf 11879702697)) (node (lf 12819292319) (lf 3162371) (lf 12819292319) (lf 12819292319))) (node (node (lf 112161729937549) (lf 114912858267791) (lf 3309941) (lf 112161729937549)) (node (lf 126456052383911) (lf 8523604059) (lf 90169349013516) (lf 126456052383911)) (node (lf 12416622757) (lf 66528305913909) (lf 1900648) (lf 12416622757)) (node (lf 1459212463857246212) (lf 3178765) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 44531361898505) (lf 22683500628) (lf 9150269686876188377104) (lf 44531361898505)) (node (lf 128104447402121) (lf 1777873) (lf 135249326424076) (lf 128104447402121)) (node (lf 12416639145) (lf 9372063017957162926262) (lf 111061815083046) (lf 12416639145)) (node (lf 126458200178887) (lf 3162419) (lf 126458200178887) (lf 126458200178887))) (node (node (lf 118759605084296) (lf 7986667591) (lf 7231754255613330292744) (lf 118759605084296)) (node (lf 11879686309) (lf 15638257831) (lf 9224281842053018107918) (lf 11879686309)) (node (lf 8389107741) (lf 1144052860663513306) (lf 134155988795496) (lf 8389107741)) (node (lf 128106595131529) (lf 3162439) (lf 128106595131529) (lf 128106595131529))))) (node (node (node (node (lf 2483101701) (lf 12175328519692063703115) (lf 3195211) (lf 2483101701)) (node (lf 1270064576834289674) (lf 14564384969) (lf 78074452492296) (lf 1270064576834289674)) (node (lf 846773498580074636) (lf 1908841) (lf 91270471270436) (lf 846773498580074636)) (node (lf 16980091061) (lf 2072701) (lf 137455463252086) (lf 16980091061))) (node (node (lf 5033271307) (lf 121509793849541) (lf 3162467) (lf 5033271307)) (node (lf 98967590600869) (lf 137453719216330) (lf 108860778528776) (lf 98967590600869)) (node (lf 11879653521) (lf 8389484621) (lf 1605700) (lf 11879653521)) (node (lf 1564861) (lf 3260675) (lf 1564861) (lf 1564861))) (node (node (lf 9961593105863934074890) (lf 999913480378728590) (lf 3187075) (lf 9961593105863934074890)) (node (lf 57727112241161) (lf 14967038159) (lf 1146892) (lf 57727112241161)) (node (lf 1499191) (lf 9298262528114529304756) (lf 2048122) (lf 1499191)) (node (lf 125358554316997) (lf 3391773) (lf 125358554316997) (lf 125358554316997))) (node (node (lf 936845489248256136) (lf 7852466261) (lf 9150485859658302554128) (lf 936845489248256136)) (node (lf 128105521160329) (lf 1990887) (lf 111060204470286) (lf 128105521160329)) (node (lf 16711622837) (lf 136905641238745) (lf 127556503011396) (lf 16711622837)) (node (lf 57729259970569) (lf 3424565) (lf 57729259970569) (lf 57729259970569)))) (node (node (node (lf 4630814725) (lf 12175328519692063694858) (lf 3162451) (lf 4630814725)) (node (lf 120958896808076) (lf 14564368537) (lf 127552476479496) (lf 120958896808076)) (node (lf 12819226791) (lf 128108608430249) (lf 1343524) (lf 12819226791)) (node (lf 4228341815) (lf 139104999932092) (lf 4228341815) (lf 4228341815))) (node (node (lf 15944059559941) (lf 990906280989720716) (lf 3309923) (lf 15944059559941)) (node (lf 1368103) (lf 14832853205) (lf 9076842994153359736840) (lf 1368103)) (node (lf 20535787572) (lf 1639378441197944876) (lf 1622086) (lf 20535787572)) (node (lf 1548465) (lf 3350935) (lf 1548465) (lf 1548465))) (node (node (lf 95668115996815) (lf 16174948559) (lf 3416479) (lf 95668115996815)) (node (lf 97318121824421) (lf 14966972575) (lf 90169349013516) (lf 97318121824421)) (node (lf 11437512784544570728486) (lf 66528440148023) (lf 107763145932836) (lf 11437512784544570728486)) (node (lf 179225630408775) (lf 3195173) (lf 179225630408775) (lf 179225630408775))) (node (node (lf 1745049) (lf 12544308438262711230532) (lf 6715398552731947221016) (lf 1745049)) (node (lf 8560118009301034107016) (lf 15638241445) (lf 135249460641806) (lf 8560118009301034107016)) (node (lf 499771) (lf 1121530463204868280) (lf 9224480030123436720196) (lf 499771)) (node (lf 110514274869385) (lf 3408193) (lf 110514274869385) (lf 110514274869385)))) (node (node (node (lf 9740205152083120300036) (lf 14631420107) (lf 3293523) (lf 9740205152083120300036)) (node (lf 14899470478) (lf 8255135819) (lf 7231862342004387381256) (lf 14899470478)) (node (lf 855780697969049742) (lf 9150666052579048063144) (lf 127554489745446) (lf 855780697969049742)) (node (lf 12819325087) (lf 140204578889919) (lf 12819325087) (lf 12819325087))) (node (node (lf 112711552966797) (lf 43435743043599) (lf 3178861) (lf 112711552966797)) (node (lf 161631833538599) (lf 14832804045) (lf 78074720927756) (lf 161631833538599)) (node (lf 4094074917) (lf 16846348531) (lf 134153975529546) (lf 4094074917)) (node (lf 1459212463857270853) (lf 3178761) (lf 1459212463857270853) (lf 1459212463857270853))) (node (node (lf 1187857) (lf 14027432081) (lf 7895891089861657165840) (lf 1187857)) (node (lf 97318121824393) (lf 1827025) (lf 127552744914956) (lf 97318121824393)) (node (lf 3825655861) (lf 136905775308983) (lf 134151425392676) (lf 3825655861)) (node (lf 117661570236615) (lf 3211559) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 12416393353) (lf 1761367) (lf 9150485867354883948574) (lf 12416393353)) (node (lf 1523886) (lf 1099005867796758692) (lf 8560199055398266290190) (lf 1523886)) (node (lf 137451705696443) (lf 13946306040904549089338) (lf 135253487173706) (lf 137451705696443)) (node (lf 114912455598217) (lf 3260741) (lf 114912455598217) (lf 114912455598217)))) (node (node (node (lf 109962438246537) (lf 5167996941) (lf 3318163) (lf 109962438246537)) (node (lf 1315079681447624741) (lf 138003542139083) (lf 8560172030501967134728) (lf 1315079681447624741)) (node (lf 11879702673) (lf 1007723) (lf 137450094542886) (lf 11879702673)) (node (lf 12819226783) (lf 3187075) (lf 12819226783) (lf 12819226783))) (node (node (lf 112161730035853) (lf 122609439695047) (lf 3211639) (lf 112161730035853)) (node (lf 126456052433063) (lf 14967070935) (lf 91268860657676) (lf 126456052433063)) (node (lf 134702591025317) (lf 1675407238955171892) (lf 134155988795496) (lf 134702591025317)) (node (lf 1026937276964864197) (lf 3244301) (lf 1026937276964864197) (lf 1026937276964864197))) (node (node (lf 79724190736521) (lf 22683533396) (lf 9297843639466133225488) (lf 79724190736521)) (node (lf 97318121808009) (lf 122060556402896) (lf 137448349712396) (lf 97318121808009)) (node (lf 12416639129) (lf 2039929) (lf 134151559610406) (lf 12416639129)) (node (lf 1646665) (lf 3195187) (lf 1646665) (lf 1646665))) (node (node (lf 3959676957) (lf 135804250415303) (lf 7305541231908302716936) (lf 3959676957)) (node (lf 11879686285) (lf 16577781959) (lf 127552879132686) (lf 11879686285)) (node (lf 12685107381) (lf 1144052860663513274) (lf 135255500439656) (lf 12685107381)) (node (lf 8560262142083443769480) (lf 3211591) (lf 8560262142083443769480) (lf 8560262142083443769480))))))
set_option maxRecDepth 524288 in
private def p12239 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a5e17180bc848f092c123469583c606e2349c2cd07351a4617e860c8d1f03dc0c080f28d1b0a1c2f7468b82e603d2344c22703d60b7a342c3030d091a1e079819302ba1a02342c0bb02ba03dc0c9868381ee03cc340c123030206ca33fc3c9017119f607e80f28cf706f433cc5b704bd19de1fe85950cb119d618181d88ce70b1c16f429d832e0b1404c420f86460a741074357823e03ca0b0c35702c119c6144836c8cdf03dc0798181024a041a188c18b071d0c3e188830e8cdb01e40fd801c8cd703cc0ca80f48cd309f40e64667852a17d2332c2190cc708c4109466182da03da32fc0230b8510f619f825f0b6610f232ec0c101550fce1f981bc886f017c00e430d81820c32103c58b0812168c2d78207046210dc0ee465b805a083a32cc00f0371195e0ef81ba8cab168c1f0812c8ca716840524651821203ca327c2290425193600d8311003910e60168321087102c608480b08c97034c010443784ee0982197c437065d192600781bc8c8f0314059464581a602a2227c00f089d190e2d7825e8c7318e4097462581821892320c5ff042d18fe06080f90c7518f601485c28c77003c050442f804610ba31cc5ab04bd18de06980ba8c6b11bc0e7463383d60712318c05500a218be08f80688c5b051c05e462b8b1202ca314c09900a9185e0c2811b03650ace1c2837f0566185a058c14d0161189e0a6812c8c4b04cc0554611829a02d406086110155188617e86208c4709f40e8462181aa02ea30fc27703ad187614a825e8c3709740ef827703b518660fe844486fb0e141be81830721185e0c3839082c305841b5444f8372113c050420b846e082c0e7461587060e440d3839a886f10dc18e439f873e06e2309c23707b6074a308c1330259183e12a8330849f093c19842ad855a097a306c33505d60ba2305c1c704c6097a304c1ef0389181e17d81ed03b110ee061843a8c0b0bec3024451800e170a15dc2bb08a118160f681da8c07086413181c68c030a241b545ff852a09822fec2ed05d117ee09c812c8bf3077c2fbc2630389112e0ef844b038917660f281d08b8f034c053441f883e0b421ffc1c3038e077c13181d107fe0972225c26304b904fe09f80d10b9d019e12b80668893050c0564441819a10ee00380a088730a640ec81db046209dc10782ad07d910ce2d983d2885f016400283a3074200ca216c00b014110ae19a85d888470bd40e3441f8b660972209c42d07d9082e10581df0432070a1f8c3350b8d0fb614c826087cb08dc0e9417985620a92044c17901110f2e0b18412878b108c1e5400387da000a1dfc3ed07c90eee1f683ba8773107c1dc43b1887210ea1d6c43907890e8622083be85c3112421942d1885e0b82001c3ad000506261d08002806f062401b41a5834a0b441d883f0882f017c01e437785c2166c217842b083e110420b844b06ee09822dfc02b0b7d11e62c683ce88ef05b407c80f488cf044405f444d8272027a223c4390899010e23b84790086119a1e6c2e1088e0f322fac231042d0ea61708003075210ba2f9c3d7016910c621882e086ef0d441bb45f1824a01922f7c25305620b7a2f6c25900c917ae16982d7045917a614382c70bcf093416f45e5822203da2f1c2290075178613a81c48bbf0ccc17582f905d10c3e18782e88bbb07bc0e145db86660ba22ecc2f105d1175e12082168bab0bd40e2441d820602a21d9c3b3083910fe1ef8449087d174e0b8859a874f0e9c00145cf85e602aa2e2c2750b9d163e08880ba884f163c170434985e6171218ec42705c10c6e18e82e306350d0e1a482e50685174617383148b9f0bc40e3446f8b2a0ff2227c3d307f3107c1fc43f385c20fcc223c447084d110e13084158006105421c83a6876f111c1db441b85da071a1dac2d1083609ba15ac2b50769109617a80aa88430bbc05543b585820b7a122c24d05820d7412282df04220a340e3435d855e0ac40e34245849a091416f40ef808611ba074c0e901de0bf405f424583d609121adc35b05ce0d721d8c3b508490aee1d88442806f0aec01b808e88371084227841a878711041e1444585da07121f3c2f501590f260c980f68113022409d83c9088a0f9a2e6c33705d1172e19a82e88827061409181b287df0ae41c843c7827a0344055428f860602fa03ec28f00f90ab6204841282fb05f415643c188820f02156c2ad034a02241f7844f078d172608180388b8f0bcc17443ab882e0cfc1d5843c886f111c21b45c5828a02b2214c3d70165100e21482e087b7107c20143a38746000a1d7c3db04c20ebc20c45c380060ea61d583a88b830ebc1ed45bf846e16fa1ffc3ff089210422dfc3210749102622084088b7b00942ddc1bd073f0fcc1cf839d873a000a1eac3af07a916e611481c68b6f165420745918006164405245b5829a09f42d645b3883e105a216c42d05c116c6170825f085b10b42d7c43908290f5e17083d7089210a22d6c261026216ae20b841f07c516a60a6859b85c2166c09845a78b120f7a2d2c14d0261168e21682e08b43111c1e6459f8b3a166c170459d827204ba1dec4470779166e21683e188720f822ccc05f00a50e961d2820e8817107c2054597841a0e961d28408880f16342034595888e0fca2c9c0030b230f34223839c8b1f10a42c6c44907fd0e961d2858b88560b822c4c44907ad) (ReplayFast.packedGroup 6 0x1ac293409f81f2027a035c329036e084c10c81e100d60fd420bc2f30a850fd61368666836f0ca40f0806b0462073c1fe84010b2a16bc17981b70a85038e07186c4836f09b432881b6865301ac0c4c2ef0a79058610c85ff042901ae2878189001e058410a829500d600a4001841907ea097a0c4c2eb001e0584109823100d600a40c4858d0652073a0b0c16100d6143c00782190052000c1fd864907eb09b42a1437982a202fa1acc6e903a7101420c81d282c30bac035850f04320584194c1e10a7905860078029073d01ae00d84eb0a1e01ac1758161042e0d64339832886b3086432c83f905a20864175853d044a031415a42258cb20fd4170830b089d05861758219046208940b0832983c607842564225846208641128160856b084428c42258486077c21b80790449084617181bd8222119c2c786870bc901ae287800f00360844035803b0a8501ae10c823100d6078c0b0c677039d02361ea83bf0db901ae258803d84da04e40de403b84da058200dc03d05e2149c01e84eb05d6006c2878213046212440f181cf07fa16342d085950806196419584410a79006e109823b0462085416082e505c6017c20b803b01f201c4035808d00e60ad421b801b054a077c2f4829101820d0c1bd83790bca03dc1ac81090a1e18ec1e7858d0b1219a40598560807b084410982310932143c2488007007a073c1fe84010b420f841948542807b001c0ef81e500790ca609c86dc807b085414a852705da07042be826302720ca200bc0c3087600f400b4499842a0a5424c8543001e04e41368328865b09b4196455784da144224cc557093209b40f180090cf1193617584fe842313ac02f865300be19ec108864d042e01e43734653842a084c01d823b00d60ad4326866d05ed10f60b8831f06ed084610886728653097c2d8843d081e0ca432946e78486089235fc32108610c9610c86be86170c941854415853200b420a467380be19cc1628050807b03e402b803c8d7f077c0e0467b84520bda31ac2310c6919ce02f859900a2067e0cf809882c3085c1098295043219ea090c2310d7e0e7a06ec6d301ba02ec05e8161024105e611282df0472084a033c21704260afc0bc403f847e089201cc03900ce00fa16dc2db049106160c2817f01e906f600781bc845716ac12e41058116041401c4225844a08aa18dc2170dca19ca0eac1b302a2036405e4097858a025a090c1d502420754127831a8243048418d468987aa0efc1d546798cf206ea328c68904bd083614c820c8c5b0f4c1f183ab8c5a028a196c139001e09741d5840f0b421654052832d0c9118b6060862d025910a621883d5018610ec1ee842887ef0abc15b821484b70fdc12d464187b616cc0e9c1d30462190231ac63503750fde20785950c910fce061843b01660f7607c8650876316841ee859c867f0a642cb432783e6076a0dec3f3064e06f41fd83f707aa0ec437380a4864f0cac19380a50e120cfa1f9c00f0b4610c41f983b107aa0cfc19680a48e130ec41e84707863e0c8427e470581ea1c0e33581768d170414345470182e20a6c2d6422b84560b7a31cc13902e20a6c31c46cb8d1a085a344c2950432085220ac41504bd082e015820a8bdb034c2f6415f81a6057a1f9c00f07e51a1617a86ca83d307a4344467f821e19fa147c685051d19f6085867c8bc30bc42f0420f805a083a37fc30303b91b4e17d86d28dfb0c0c0ed416185120582188c2b906211bee17a81c28d7f086410940cf817a02fc06880cf0d7d1be616e822e8553078432c42a785520b4c15346f7849a084a37ac5a701690eae09c83ab04b90ffe13e83fe8de70c0417446f184620e92197c31f065d1bbe114864f042a1b3412281c28ddb000c20281ce8d9f1b3c16f4667836e0fd41fb858d0b5e073c333825e8dd7046c0834125824a01a2374c02900051b9e194833e8dcb085412582168dc70ac411646e183de076a34ac0090d291b7e089810d03651b760528477025d179e10885e68db7044c02f81b300ef01dc00d46d9834e05d435986b08c87073c32184008cc30efc05bc0b702620ebe084866087130ebc059432f87120cba025c25100951b5e0b1815b0179112608084488dab0a6c13046d383e60762368c29b04bd1b3e146828503b516de12e85b703751b3612082128d97075435481c3056e1752364c3010b99050e0a181b2876f0edc00b4697817a066c0ad861682bf17b40b2815f0d2e02aa325c10301e917b600d85ed0c951b1e1e381b28d8b04f405346c385ea0f1a047c08f00e91b0607a80f7020203f435fc10f03651af606a82ef02ce02aa35dc0f10c411076081841c8d730bbc17cc2f90b99107607980f50cd610720c1c2b90305012e08f804b00c91ade0f081b88d6b0b4c11746b38342066407b43c983360f22349c1a10d251ac61c08385066a0e42352c2f50d49060e1888183071d1abe2f382128d5b0afc16f8287050a1752354c5e9058e175414282de8bcf0bd4211821503860a3416082af0bcd1a9e109869f842e07640ee868d857e1a3220ec103083a1a7c35380ac8d4b03d407980a9015a1a940bf86a88d570ccc1b646a782fe1a9a354c1950d4f04740d946a5815a058c05446a3827a1a8607180aa8d3f040c20e816301591a7602c80168d33034c34c469b856e0b7a34cc0a9030a02aa0c1c18301e9)) (q (ReplayFast.packedGroup 6 0x6ee2a3829b087906e62a28039007e0bfc1748333007a150a0c7c26d0072003c09c832d0d1209dc1fd818e834b0f541d541998052083201cc0390a1d055e20e84ca81c70c742ca85a30b5e10dc27582410d9a085c10c829502ae06e2047c00d01c500e60cc803905f60bfc18182e7007e14640a68251031201ac01f826304da150c2a38449028a10740558345068e05ac1b682930716023a0ccc03905fe15120abc26103be187a01cc50f0072146401f808d007e024c29e8491001200fc0f3843b0311042e19981568073143c01c810a83131074263403981a200e42638167001a01ac21d800304da077c20c854303b60fc413b86d50a8d059e01280290975055e1b18344826f090436586cc8217143c0248157021600fc0ab853b02e216a429c813704da176c29b415787e214dc1368137807e107403584c28207040c1a4411b818218aa085c31f0af101ae006806a81bb019c0ee40938d3218dc0698645017a02ac08d819b0dae06ca046c62101aa02ac34b80a880ef197405a406d8dae185a02ec1990735016e088828e80af0d1c1a081670ce1012e1c38133068d00fe00d852f007e0b8c024c3210436081a023c08502ae04ba01fc535031200fc007850f001a05e401c806c807f062429a803f008e0bcc177853f04da06ec17786e900ad011e023826d011a06ec37483f4808f05e41868233046a011c175853c808f00a417181b501ba1a9c147823102120e8c2e1821d07820f7413482650092011c09b81350122024c02d805d034900fe29a826b031214d420b81b5060e0bdc0bc82e505c6143c28c84eb00521a9c147823f0472042c0878267063e151c13f849103aa00fc349804b00ee06cc0b9838d06fd09fe0f3839f073a0cac2d0844084cf05e421b84ea807f0a3c087810b007d0626133827f001e0624287426784ce0cec29a8179036a0c1c17b803904fe0034263427f8a6a099c135c17904da06ec37484ea84cf099c29e82eb0a85099e29a841704ce003c287426782f2143c10f84ea811b003c04642358c9a0ad2119c51b05d6145a06ec0dd092508362e180b681bb0b8c06e82f683ab042c17282e303aa08340b9838d05be0a7c1c1416f8596014203cc10b03a900fe01f868b03e201e40b781b2811b09b40dd8139011901de06c80768397072c22741d5821e07520bcc2e301a100fe01f82a1053e05e210fc0290391087600181ba81bb037419342078532081a0ddc2e3037500fe10b803f0429083613f81f103b500e6081866b007203ca0ddc41907f6186c0dd41cb87f216cc3288648831f195c0ed416f81b2008208fc2e307ee1b3a068c6cd04821a7a065c02d0419029e02f8599009e03dc16781970131006e00d83bd014e0bbc1768508814f006c05380c985ea143a053c3af0642006c1de8299005a087419d82f705a210c420183a50b62165c2d983bf05c2087c1f681cb0a4a029c068401b80360bb408f83af05320c84000821d027214f4218859f0caa16c41d283d502da063c0b7826b04ce08cc11a80f501f2113406480cb0349041619e80f9020a113219ec0f501e605b4084859d0b4e191a08fc21d0272023435f83ae8037087419d8139077a006c291833d07aa0efc046859d0016001c0b6817101ea03dc07c811b089a030414c8489098214ac34585bf0db6047a19ec01b077a1afc291421d877a006c19e82f1043a14da19ec3bd0036148c10ec02d05320c8416883a50b2e16c42d98233046a08741f6827907690c3628682eb0a21055e0ab8088814f040c325816d025e04cc19e830d014d0ef61d7833f805a086c190833e875f006c29a41438b821982082c3cf07a216241f08647075e1672078c2cf0131034625e82f5098101ae11085bc80670094001401b806601ac18382ef05da03c400d800d0a9d006e00d80d081e301ac17682ef00661264012850905d60bbc2ab83bc80d712dc17a82f300d603c400d84c1098a13240f0826d0cce086410a8213052a08c432140f1801a149a036c2f505c6130408284bf0012010433e847b02be17b431b86c100da03c42e3406b828601ac25bc0330a1d126600d84bc816f0f641f180b687eb141c10884e08287050c1fa853c88770884012839e87eb0784090c02502421bb20a1c0330286078400d84bd05e6132401d826d0c690ef62dd80030432106430e821481a3135c17784ce806700cc005801b098d00ce00d803305e203442e18025098d0ad627682110a35034622785428067006c01985c3004a130406884c505d600f4264411f89da00f427240578a2e0844274403387a6113c08f81b70a860bac15a8025073a14941de80fb0442028421d839f0066030424781df00ad0ad617581438036135a08fc54305d614f408f851307ea0ad4271411f842213ac1fa8526820b12dc10884be81c700942e140d183c20f6c1fc808b839e199435b4071820a1b7a01cc0710072045a038c103023e04742e48071014d00e6081867d01c600e4038808b014e03440d940e381c6050c2e3444f82720f7221bc0290751015e02b801e87eb078401486e9073e101410c8663039d0f761e983e30db90ca60f0840507f60aa60e786650551094618f85d28393170c0dbc0c507a60f64039c0a107ba191a035c2f50a4d006e00d82f500d5006e0e4806b0c9e08a410a801b05820104124824d04a2070403985e280d7) (q (ReplayFast.packedGroup 6 0x25e10b82c5012e0a7404c811301ed09b61368630855300342b442a784ae070a02ec2c900b90a7e1c182c306fd05f61508216823304640be4259850a127c062849a83b70b0414f823905bd054e3578223044e1ab4354821682a3054c0a881b28207040c0ed424d838e070c126814a824f017c0784035806a049c12c81c285270c0c05d424b847e08e40a5824b03d2071a0cfc051033e014a142c4970a9a031c2a5428181860314256427f8bde0a842f5427b84460b7a0f0c23903c105260a2834901ba05241a2426d849a0964028420d86460832135c6e1043a0762105c3db0816082a134c0fd0d6606ca133c29106d5047608e81b103561a0a081c2c70205088617680bf0c3217743698285056e0b1c11082de8353098c0d44265860602f2130c16901d9092e0e181c50496052a12ec6750dfa092c3424191857a06441a6839305760d82128c16b036506060c0824582ea06ca0bfc1f9088900d612b8034827705fc0ca81b280db0c0c05d80bd084a04ec0cd806c846b084c1228214846708a43574231884e188a026c04d01ee1a3c0bb422b86a21252112c14b0389072e00d82e881b309f400d83df07c616342d981ca81af035c06c81b28443092c0fa81c2843b0b1c0e1824b0205086e0f9801e841b0a5c1d241e18446084a08ac1d7022a085a092c5f7083d00d601a812480cb01942f8835683a30bc410641cf86aa0a020e6c249042d072e2258622836f002c2c841a983be17520c9c02b046e0f94203820883130bf42fe417b8b26028a0afc59d000e057a0b0c0050b85057e2e183e282af08dc0e7415583c60e7a0a5c27104e60b7a0a4c16b0287048c076413f884a1a040564127824e01a209dc2f5015104b6088815481bf03f406f80a882430484153412986ba0a92090c2a50562084a078c04f01e2014a08ac2af050a0afc16f4103838a070c142869a81ff08a40e140dd828a173a03cc30100f1036e0d8815e81170c0404540bf85f60c9a03bc30102220de403b408f805213e2046c2ef0119020617e80da80d709b403540778b1e0444045868280d7003c0e5400d801a0cfc29a403d880210141f080338b82184200bc27d00ed003610d803f001a09f4035803d0102005c09f80890a7a07840e883fd080212442ca85af001200ca00bc081007e005c03585cb001a0d2c01c8304810300fc00b806b0b96086c08a800c807b00f4287403382c21ada006c03d0436005c035803f0a1e02040ab800d006608841fd86b701fe1502040c03f05f2040c29e81e1098e0034090406b807a150c136806b0a1e00fc0c440738102098201ec00f0436005c01c803f007a0d2c03985cb025204b418284eb002e04442f280f302ea14f400b833504fa003c01f81e101ba098c047837b042a085c10c82310d6e11bc0e6408f868e023c1e580be825b09f41ac4129807e005c03985cb043600f408ac0a705fa146206dc1110bca163c079817501b61a02074c1e1036e0f6c1fc82a8807b086c01f801700e603a4101803c81ff0be42a24073801e01cc2a140e98a8a038e364851881bb003c2db40bf828e02e2053c27d029a050c0e940898d32034c32280fd0111025618282e8811f0d1c1a0813306be04b421f835280ef023c12e8411083216241df8627026604ac03b408f84fa08ac2d2408b82a6045405f40898cfe06ca041c31902520cc2039c26d039501c613e825c809704442f2868f01e6029c0bb819301fe06a4074867e802f005c2a34047805a0a642214017863e005c006800100e60cec0388171053616c42d1859b04d20eb41f08046802f01cc00b803f009501c601f801701ba150c106800f04360a6c2a2827d04c21c042078419028e168437484eb022202e431f80f280970a6c0b883770b62168c168859b04c6012c31e814705ce0ccc23384ee802f0c7c00b808f02e20a6c01f8377043a147200bc31f002e086c047833b02e20a6c07183a90b62168c2cd8437004a09a41d683e10b5e111c0a4814b025e1b541ba808904f605ec041813b012a0f141f4401784360a6c0b885b5011e005c191803d801e14d42a2803d0bbe0f6c1fc853d03c2022a01ec5450bbe06dc29e4017801e086c14d81710b6a023c01f83a90b62168c1688403086210dc012826307c2111c1dc83f90b120f54025812f06ea0ccc099838709de0d0c01e854106d2003c2658071002e1252019c00d0065023e18f8073844a0a6c039803f0a220b44047841d0991089606e8542802f078c34a8219002d01c602f8071014d023617e808c843b0ccc2d882630b46012e1f08447009604ba10dc0390a5d012e0258374841b0ccc37942078b8200f2100c2990cb5079e12c820083ab034427541bb8b0e0cd42c141b988921b1a0ccc1710da216ac2d240b185a216cc1f68299005a02c20c7c299055a032a071c00f001a00042c585a30b3601cc2d883c307c205241348085011204ba06ec26d0c7102c613b86f103b901ce13685b08093151c1918534807b03140394039807206e401e82fb067e012429a814d001e038c29e8199018a13ac36682410432085c112829503be075c13b85ad04c205b420880f70b1202c2024c03d0606146201ec1b90072003c01f8049031e053401e825105d206ec0ea833501ba09040cc84f083ab03440cc84ec837714dc19a853a831f06e401f82e903760cd42a1818f0a31) (ReplayFast.packedGroup 6 0xa8c02e81d6826702bc0ee412f816e067c0f7803f038a098c10380b7033e07cc01f81ef038a098c10581ef038a098c13582e70bba10c420f85b1077e09dc14a81d7048e0b341c2816d02ea16a4097855302661a8409f420b8316081e2d8829b0af107ce0cf80b7007e047c2ae41f1807e02720cfc00d0aca02de00f81ef033e0c8405b419f85c610e2030c2f503de175437d82b7083a08b42f5823d00c100ce1df803281630c840588303001a156a030c061033d0656002865e81eb03cc07a8195055a1c0a0f4c6fd0dfe08fc0f441dd8a16062c28a41db8aa2001c25241c9829a17cc312865480d7053403541438156050c05641bf827a10820dac3230a0901ce011807280a300fc0284103807e040a0c8c159032100f600c803c831f088c0df41878572061a044c03f0111006600c80dc8317026c00e414985e6052200ec01d005a0a64006803f0a4e05f6190815e82f700fc0af41798532057e2d886030b2d007600e853480e316cc03840a5827202920a8c27d082504ae13e8528824f08dc0148003081a0772075c533031e14da074c00f0ac9034617f80b0818f086430540bf84160b4205bc5dd0c12098c0a8409d85fe09aa039c00500b2079406383b7073901ae32a809d0be500ee33286ec804b05f4012401d803a143a012c26d03b50076012801d0076149c114864f042a0a8400d824c807701ac01d853c80d7003c039806b036a15142ef82a8804b0094263407b801e1302039c2bd038209f40a680b7077e04c42d98072804b0094005801d039202fc03d853c817f009400581c90a7a00940058003038202fc01f82f8817f0034294407b804a002c00181c100ca002c17682f90a9209d410e85e102fe077c13f85f50dd901962e183e302720ad42ce405780e217e4311403b801e03a200ec01d0a5e041400fc00d0a4d007629780af003a007c06886cd0482175c11a82fb052a00ec103805704a6095c0eb8053021209dc1c44057846a09a411786cc807714bc00f85d7052a1b3410c80d105f60bfc17382e3046a09a4120801d02fa003c01d86f905be09fc12b81d700a609dc12d826300f6015c032802509b501ee0bc837b01e9007e05f852f02fa076c136801d001a092c03d827b003e13d205fc00d0a5e007405f80e78016001c24040bf81ce007c0b380be803f00a410f85c307c603ac17f801f050212b42be817b02be04ac2fd401f8856007a075c2c70afd039e29382dd05b20a341448604817f07242e1818b0909019600781c90b86003c17f818b057a12ba00ec52f02fa0074366824104d2019416f8257033d019611a82690df21b3200ec52f02fa00740ed826d001a019400f84b9057613ca00fc01f00161342032c6d304720194369823903e602fc17d860d043600fc07385cd0c02020a03dc4d1024e15a200ec52f015e0b740f88065049e007200fc21f0acd007600e801f00f60474075424f83e202fc145801c846b175c150806984821b34034824e81ff08a411a80fe814b0ec405242c780520af20bec23f02f90afe01282bd8b8602da093c139024d0aee005802503910ad623b8590855f184c168425d800e0ea2100c2010881069609c85a308620f840d2425985e2176a10ec2750835076637081ef03b200fc10e40c3818617ca0d4c1a907cd06b612e86fa821709f412c4019828a0d242f08019035100f617a8333028a09d40858148802f0bd401e8016835309d40d68422802f0bd400b81a90c4507de0fd81f6855b06bc08b423b82e204ba062c23b0189070e11a81c2854f0bd420e429d8bae0b14028418786220e3c0c383e6849f07a40eb4137849e183c109405d86fa017430a406983c2175c12080d1026e045415f864f05c61824034428d85f607b417680828513078414482df057e0c6a0fbc1f705bd0a1601f81c48343068407b4069833e01a431781ab0c5109ee17d860c84db089c13d41db8426076c10a41bf8dee06fa134c6cd0562175a12cc41f0bf208c2128c1ef0bc1081e12c8285040e03342ac424b8496002c002849684971334003847c840f030c142413b8246094203ac16302d201d2089c32109a9043608681130c2e04ec07a420188f21762015c02b046e1bb20e9c27d05a216cc36a41c184fa074a0d8c1e30dd9062e1e983d907e505e60c586ea8193193c11d80c88177035c05d411f860609aa082c03f0ddd02de0a680b6819300fc2dc80ff0c9e0fdc14680c584860b7a04fc24b0d4d00fe04f80c9007d027e01f82f1013e150a047c02d011d027e06282110402027c29a811f0272031424884eb000e00a405e409f818a04e4190809e818b09a428c80c5020a081a093c025024d047e01f81e1036208fc08f817903de0704114822700ca19b416f4269807e0bb429e4207807e0bc42a14201803614ba05ec2e30b8618b204fc2e3086219542cf83d5028e05b405e80f50182027a0eec321040106de1ea8206831f053406286f50bf5049e07d81b680bf017c0938197009d054610c818e819f0544067403f807e149a0d8c2e303b20b8c0ee82170d1a084a0b7c1dd02de067a0d6c03700e9020e0418314833b06c40d681070e09055609c80a28133067404c40a3819a001c0514009801205520cdc10104d104561208114825b066c096426b83de09aa09fc2f5027d042e175810a837319f40dc405180aa014413682a70c5d)))) (q (q (ReplayFast.packedGroup 6 0xd6c022402183fa1864131806f04be008408d841080af00ac02f804a809f10c421481b7091d012e05780ba80930bb400381c2808f08541098243025100ae29a85470646168c2c585af0812031a011c0af0a1e008c02386af0d4a086407c8547065e150a011c0190056008a023c0470a6a0c7c17a82970099011e29d82f50642045a013c02702c1002e061810500d200fc005404586720252011c34901ba008c0918260807700e437d81c704e607da01cc227044607dc11240318956065426a402b84ea178406e85c5028a0c4c0c38342804705140d4401d81b6000200dc0e5037d003e02580008017090c14e40078446089c0a5817f05bd000e16b822e8003143c0008003000e003c27a4007800e0174001400985320262003c0010006002400584ba8003008c001801d000e006c074823700020834007856c8037001c011801d0a6a012400d80be800f00740038003004600ac0188039060201e201cc0e9001e0c8409582ae8063002c03d402b8046000c000801d007e1b24015803f0216032a015c03f00a609f41ff82190a6a0a640c940238006008c001805f0016131a011c00f0a4d000e001801e8013017c27c400389d6007400d802900060194018840500ad001e004800709210026004808f001200a40b3805f001a13d2004c01d005600e4011800906e20e9c00185af081a13e40da80c680471ba420680230a6900e6015801d09d6170c1f1823b026a01940578039008a05c42e183e302620e9c1d686e908321b4414d86d5038209e40428087055602440a783eb076600ec1374045801a128201cc0650dd20704018c54303a21512015c02b0a0a00ac018801d0072002627c848709ea078c0048061040a1bb201cc0390bc2074427c81df064208c42814039807214040238139017a09f436485028073120c27d845102720f4c1f183ab01460bf427b402b8062007401c802b0af208dc25a81b10ad900ae3748405005617840ef81570af100ae2e183e307a600ac09c83ab05fa12d40aa8580805700ac2bd403980720072015c2370dd2103420a829904c60824192802a8073019401c800d024e159201cc6e9080a006c36485430bc2077c01586230aed00c600e80310a0a000c03281c10a02140c34881d109fe0ca427a4031803a00c437480650b0a07042c385df03a200e2018c03106021ba40e08544806301943748030807304bc2e1843506520ea425081e5019a0c2c02740318036072c2e681c10375008e11b820e803b143c297801d004600e4022803109f1011627e870700d500e601c83030a0a13d40f080450606041425d80fb063e078435380eb090e13fc1e68440808b0bb40f686050c0e0ba4041823f0162073a011c02300b500c6191806a8047008c00e804900d614d2011c303003a0764011800b000e00c2011c105004610dc18f84de806304142404023804603ec03b805908a20e8c1e983e307420f040508031018209941498147021204c403f804480ef01dc1788303013d01de03b8303034a12c203bc31f0969007600e850e80bf00fc07f401d8a5e007402dc0390a4d007601f86c9003a0c0c02d84e70606016c01f811f0b961b2400e848d000e00a4032853680b70784353802503d6040a025c05b0095013e2c984408097012c03b804f00a600342b582d10b66102c063853880a70c842bb404f80ee0034029856a80970034025804f00e2017c2904071864215c202fc2d1081616cc063852c809f014c2b1404b801a012c08885e502ea05b4347850f009e017c06b80b9028e01c42cd83210ac9017e040827d001a044407980f900be04bc100849d014a054202fc27d022203cc07c821100be080408580a5864212aa02fc0810422017c003810b064212a202fc111037a0b9c07980f90bca05d40b682110102029403881470172017c2be407181b204c202fc0f301f21a3c060868302c604ec050834507a6098c038404f8a1e012c2f281110102013c029805f04fa003408880f301f204bc10084a0825f00342b340cb807e05e429c40c7807e032c14c80c68077078c01d80088097016c0254117805a05e2025c04b003d0136016815e8097151c14d804b064600b40bd404b8a6a0034287804d022e158c025811101e603e407b868f00ee00340bb867f018213442b5827d085a10cc36a4117809a0034295411584fa132a026c0c9009902c617682fd01620b741b281f90105030e01f80c281d70c0c0f78102818707bc30481e1022902ee06180ea80f31a2c03c80f702ea02ea07ac215042e1b9435a8248813300fc0be40538192013e08880f30cde1a3c0278053020e090c08e8099017103ae07a86eb020e03dc068c1ab02ed013608885e50cde013c02981970099030e0d381af022e1a3a05bc2c105b60a92058c18905fa02c419c409d81f20272058c2f105ba07e41b3808280af106402b409d84320cba035c0d1003b0c8401683a9003a01761908001007e05e200ec0390162062c035856f0646080c00e805d005a0ea2035c0b1029a080c00e83210186128202ec18b0002001c0ed84a306460172030c02d04b9017603583a8803b067c05b803f013a15dc0f980b7033e088402e8061007e02740f7828504c600742f080ea803b154c0cc801d0aa901760cf81f1025e012405b819f03de07cc01f826b038a177415b82e70266107412885eb048e) (q (ReplayFast.packedGroup 5 0x5c17a81c900a6006a005c00705ea006401580190466002c00b84a70ae6134c00282be8033002c00b82f500e210c40198530802f001c17a85cd05fe14bc005c0070316143c1538007031602bc00580190a1d002e003818b0a1e002c00b854480370bd408b85388017001c05783370d72002c01c80228017001c35c82f5066e002c22480af0062011401080ad084a030401a80f1021202cc1ec85890806029429a8027098d006619a804904ea00640a4400b800e062c28782f5083a006c003818b0a1e0bd4005802b8d4600ec16982a10892037c36c81b2801700ac003818b0a1e011c003818b0a1e002c00d802b007a001c0c5850f002e137403984b2807b1a9407c86af043200f4217801709b100f605384ae8057001c00d818b0a1e02bc19b803d007200aa01dc2f5007500e617a86a30892037c35786a507de00e40c0829e8057001c0c5850f015e002c00d8023807a0cdc17a86af0d4a054c1118037004210940a1816b02ba01d41ad83950295008609e80208037006c0118007031600ac28740238046001c0c5850f008b0bd43518019000e112406f80310365008e00d832109f2002c00d8575014a01cc089401b800e062c28782f50892006c00c86a301be06cc01880450046011e00b85028047001c0c580230a1d0116003818b0a1e005c2bb403182ea0bd419b8397070a0dfc1ae839080470bd405f401b803613e414c80070316143c17a801b009a13e2010c02101520474076402181fa066c0c082b28037001c0c5850f05ea02fc01882d08017001c0c5850f00360bd422480210096011c0fa8023084609cc0a5818b0a1e0bd400581b307321ae413381f502ea0e44358829f058a0b9c198802b062e03041eb80448047001c02581f505ea008a023c0070316143c17a84490036012c00581b302ea1ae401085d50df609c4139836b0bd608b41f782a3008d012e19a80498bc20c3c06e4047870609542e84045816a02cc0a38109034500ae00b80528047112400d800b036605d437183ef03420e02010c2f50892006c35782270d4a012407e819b054206043584007800e026c011400b81fa038405440078056008417882750bc217142dc818f0306011c0058007008a07fc1488343030a050408680f701e60344083404584ea17842e282f10b72001c0c1822703f603140ce809700aa04341a186ab068d001e11381fd02fe001c0628044808f0bc413a85b9009500860158057019200ac02b80230042011c073804f00a30c7c2a3404785da011c0038243008b085c1628050804300ac02b800b015e00fc023819d00720b54121821700ce025c14a82c300aa0424096802106de) (ReplayFast.packedGroup 4 0xc0dc864109ca022c0954005805a0022001c00300361a9401f867d026e001417e80d5062e1aec35e86c0800b00fc02080270d5e054c0f4804705aa107400e81ff0bc2009c357815303d200fc20e801d0082011c16a81ff0baa19f409b86a5006e0f1c0dc836f0d82066c0c683c9021e065c01580290066054c1ad85d504c61abc352831103d2107400e867d0082018c01d85e7000a0044009846d01de114a009c35b0026116422b845b08ba118422f828306120dcc0c84013802600f400a802f045611aa00ac11508fd0046021846908e6115423a847102b200bc08c4005804a001400a801100861194231834f099500962458025092900ee10b82950075011e09481cc800700fc001828f021e06e2001c041007e107400d80f5016e084c09082b10005006e01f801a805700ac03e4045800a1a72012c025021500f60128124807700942d84039804a10c201ac02505a100ce01283a8806306b4007402b82ca05a4055402785ba0b5c13686ae804b00fc011800f00a2006e1e3801a8047002c28c401d81a600fc04480ab003a056c08880b8803719f400d40218cfa1a9436181810d81006e36081730489006618f81d2802f026c0078518801700342938007800e062c287800705ea002c00c8025002d00661388632802f005c1908534802f))) (q (ReplayFast.packedGroup 2 0xfc071800d0006001c0048001002219f43528101019d004628f82590d5e1a9404e855e801b000c18085188013003c2834007802e000e0038001801a0044004804100060002004c009007e0034272852104820c0c37f8675001e05bc0498287011a079a004c00d0012004600585128013003401f800f006a) (q (ReplayFast.packedGroup 1 0xe429783bb060600c408f810500da077c24884c7018201140ea4007800e00242a280190a8d000e00185188013000400580170012008401140078006) (ReplayFast.packedGroup 0 0x1f0002001429a40018006003c000803f000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12239 : (runProg 5 (evenMask 217) (s12239,get4 s12239 0) p12239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6279 := (m.poolC false [10, 54] [63] 0 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h55 h57 h69 h73 h74 h75 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6277 u11 11) u55 55) u75 75) u119 119)
  have u80 := (R (R (R (R Z6278 u11 11) u55 55) u75 75) u119 119)
  have u64 := (R (R (R (R Z6279 u11 11) u55 55) u75 75) u119 119)
  have u128 := (R (R (R (R Z6280 u11 11) u55 55) u75 75) u119 119)
  have u13 := (R (R (R (R (R Z7303 u11 11) u55 55) u75 75) u77 77) u119 119)
  have u25 := (R (R (R (R (R Z7349 u11 11) u55 55) u75 75) u89 89) u119 119)
  have u41 := (R (R (R (R (R Z7379 u11 11) u55 55) u75 75) u105 105) u119 119)
  have u54 := (R (R (R (R (R Z7388 u11 11) u55 55) u75 75) u118 118) u119 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s12239 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1870,Z3647,(R u1 Z4 1)⟩,⟨(R u13 Z638 13),(R (R Z2238 u75 75) u105 105),(R (R Z6727 u55 55) u119 119),(R u13 Z638 13)⟩,⟨(R u85 Z1126 85),(R u113 Z2616 113),(R (R Z7167 u55 55) u119 119),(R u85 Z1126 85)⟩,⟨(R u96 Z1547 96),(R Z3155 u117 117),(R (R Z7839 u55 55) u119 119),(R u96 Z1547 96)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u54 Z1943 54),Z3759,(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z906 u17 17) u50 50),Z2335,(R (R Z6844 u55 55) u119 119),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1236 96),(R u54 (R u49 Z2687 49) 54),(R (R Z7353 u11 11) u75 75),(R u96 Z1236 96)⟩,⟨(R u96 Z1607 96),Z3319,(R u96 Z1607 96),(R u96 Z1607 96)⟩⟩,⟨⟨Z300,Z2016,Z3854,Z300⟩,⟨Z989,(R u112 Z2429 112),(R (R Z6922 u11 11) u75 75),Z989⟩,⟨(R u74 Z1349 74),Z2993,(R (R Z7386 u11 11) u75 75),(R u74 Z1349 74)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3385,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩⟩,⟨⟨Z386,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z4750,Z386⟩,⟨Z1028,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7054 u11 11) u75 75),Z1028⟩,⟨(R u96 Z1446 96),(R Z3077 u64 64),(R (R Z7628 u55 55) u119 119),(R u96 Z1446 96)⟩,⟨Z1821,Z3559,Z1821,Z1821⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1893 u33 33),Z3665,(R u1 Z39 1)⟩,⟨(R (R Z697 u10 10) u16 16),(R u112 Z2274 112),(R (R Z6769 u11 11) u75 75),(R (R Z697 u10 10) u16 16)⟩,⟨Z1148,Z2645,(R (R Z7310 u11 11) u75 75),Z1148⟩,⟨(R u96 Z1559 96),(R u54 Z3163 54),(R u96 Z1559 96),(R u96 Z1559 96)⟩⟩,⟨⟨(R u13 (R u1 Z205 1) 13),Z1957,Z3767,(R u13 (R u1 Z205 1) 13)⟩,⟨(R (R Z932 u66 66) u81 81),(R (R Z2347 u77 77) u105 105),Z6857,(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1245 96),(R u54 Z2743 54),(R (R Z7360 u11 11) u75 75),(R u96 Z1245 96)⟩,⟨(R u96 Z1644 96),Z3325,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R Z326 u3 3),(R Z2028 u119 119),Z3868,(R Z326 u3 3)⟩,⟨Z1002,(R u112 Z2433 112),(R (R Z6929 u11 11) u75 75),Z1002⟩,⟨(R u25 Z1362 25),Z2998,(R (R Z7395 u11 11) u75 75),(R u25 Z1362 25)⟩,⟨Z1765,Z3454,Z1765,Z1765⟩⟩,⟨⟨(R Z405 u80 80),(R u41 Z2141 41),Z4911,(R Z405 u80 80)⟩,⟨Z1036,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z7062 u11 11) u75 75),Z1036⟩,⟨(R u96 Z1456 96),Z3093,(R (R Z7763 u55 55) u119 119),(R u96 Z1456 96)⟩,⟨Z1845,Z3569,Z1845,Z1845⟩⟩⟩,⟨⟨⟨Z152,Z1899,Z3699,Z152⟩,⟨(R u13 Z738 13),(R u112 Z2285 112),(R (R (R (R Z6775 u11 11) u55 55) u75 75) u119 119),(R u13 Z738 13)⟩,⟨(R u85 Z1186 85),Z2670,(R (R Z7317 u11 11) u75 75),(R u85 Z1186 85)⟩,⟨(R u32 Z1579 32),(R (R Z3210 u118 118) u128 128),(R u32 Z1579 32),(R u32 Z1579 32)⟩⟩,⟨⟨Z268,Z1977,Z3774,Z268⟩,⟨(R (R Z958 u17 17) u51 51),(R u112 Z2376 112),(R (R Z6878 u55 55) u119 119),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R (R Z2890 u118 118) u119 119) u128 128),(R (R Z7368 u11 11) u75 75),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1652 96),Z3333,(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u112 Z2065 112),Z3883,(R (R Z348 u67 67) u69 69)⟩,⟨Z1017,(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z6997 u55 55) u119 119),Z1017⟩,⟨Z1395,Z3018,Z7530,Z1395⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3493,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),(R u74 Z2177 74),Z4992,(R u74 (R u73 Z491 73) 74)⟩,⟨(R u85 Z1070 85),(R u113 Z2556 113),(R (R Z7067 u11 11) u75 75),(R u85 Z1070 85)⟩,⟨(R u25 (R u13 Z1485 13) 25),Z3105,(R (R Z7772 u55 55) u119 119),(R u25 (R u13 Z1485 13) 25)⟩,⟨Z1853,Z3619,Z1853,Z1853⟩⟩⟩,⟨⟨⟨Z187,Z1924,Z3706,Z187⟩,⟨(R (R (R Z773 u75 75) u77 77) u80 80),(R u41 (R u13 Z2313 13) 41),(R (R Z6802 u55 55) u119 119),(R (R (R Z773 u75 75) u77 77) u80 80)⟩,⟨(R u32 Z1221 32),Z2678,(R (R (R (R Z7328 u11 11) u55 55) u75 75) u119 119),(R u32 Z1221 32)⟩,⟨(R u96 Z1602 96),Z3253,(R u96 Z1602 96),(R u96 Z1602 96)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z2004,Z3823,(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z983 u67 67) u81 81),(R u112 Z2388 112),Z6891,(R (R Z983 u67 67) u81 81)⟩,⟨(R u25 Z1316 25),(R (R Z2942 u89 89) u105 105),(R (R Z7375 u11 11) u75 75),(R u25 Z1316 25)⟩,⟨(R (R Z1735 u33 33) u50 50),Z3357,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨Z354,(R u112 Z2074 112),Z4746,Z354⟩,⟨Z1023,(R u112 Z2477 112),Z7025,Z1023⟩,⟨(R u32 Z1420 32),Z3046,Z7591,(R u32 Z1420 32)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3505,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨(R u74 Z606 74),(R u41 Z2191 41),Z5548,(R u74 Z606 74)⟩,⟨Z1095,(R u113 Z2603 113),(R (R Z7148 u55 55) u119 119),Z1095⟩,⟨(R u32 Z1531 32),Z3134,(R (R Z7814 u55 55) u119 119),(R u32 Z1531 32)⟩,⟨Z1858,Z3639,Z1858,Z1858⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z1871,Z3649,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u13 (R Z641 u9 9) 13),(R u48 Z2247 48),Z6740,(R u13 (R Z641 u9 9) 13)⟩,⟨(R u85 Z1127 85),(R u113 Z2617 113),(R (R Z7168 u55 55) u119 119),(R u85 Z1127 85)⟩,⟨(R u96 Z1549 96),(R Z3156 u117 117),(R (R Z7849 u55 55) u119 119),(R u96 Z1549 96)⟩⟩,⟨⟨(R u1 Z195 1),Z1951,Z3763,(R u1 Z195 1)⟩,⟨(R (R Z907 u17 17) u50 50),(R (R Z2343 u77 77) u105 105),Z6846,(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1238 96),(R u49 Z2698 49),(R (R Z7354 u11 11) u75 75),(R u96 Z1238 96)⟩,⟨Z1624,Z3321,Z1624,Z1624⟩⟩,⟨⟨Z308,Z2018,Z3860,Z308⟩,⟨Z992,(R u112 Z2430 112),(R (R Z6924 u11 11) u75 75),Z992⟩,⟨(R u74 Z1350 74),Z2995,(R (R (R (R Z7392 u11 11) u55 55) u75 75) u119 119),(R u74 Z1350 74)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3445,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩⟩,⟨⟨(R Z400 u80 80),Z2136,Z4839,(R Z400 u80 80)⟩,⟨Z1029,(R u113 Z2506 113),(R (R Z7055 u11 11) u75 75),Z1029⟩,⟨(R u96 Z1450 96),Z3080,(R (R Z7737 u55 55) u119 119),(R u96 Z1450 96)⟩,⟨Z1822,Z3560,Z1822,Z1822⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1894 u33 33),Z3668,(R u1 Z41 1)⟩,⟨(R u74 Z714 74),(R u112 Z2275 112),(R (R Z6770 u11 11) u75 75),(R u74 Z714 74)⟩,⟨(R u85 Z1175 85),(R (R Z2651 u50 50) u51 51),(R (R Z7312 u11 11) u75 75),(R u85 Z1175 85)⟩,⟨(R u96 Z1560 96),Z3190,(R u96 Z1560 96),(R u96 Z1560 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1959,Z3769,(R u1 Z207 1)⟩,⟨(R (R Z933 u66 66) u81 81),(R u48 Z2361 48),(R (R Z6859 u55 55) u119 119),(R (R Z933 u66 66) u81 81)⟩,⟨(R u25 Z1255 25),(R u54 Z2744 54),(R (R Z7361 u11 11) u75 75),(R u25 Z1255 25)⟩,⟨(R u96 Z1645 96),Z3326,(R u96 Z1645 96),(R u96 Z1645 96)⟩⟩,⟨⟨Z336,(R u112 Z2058 112),Z3869,Z336⟩,⟨Z1004,(R u112 Z2434 112),(R (R Z6930 u11 11) u75 75),Z1004⟩,⟨(R u25 Z1371 25),Z2999,Z7491,(R u25 Z1371 25)⟩,⟨Z1770,Z3465,Z1770,Z1770⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),(R u41 Z2142 41),Z4920,(R u74 (R u73 Z486 73) 74)⟩,⟨Z1037,(R u113 Z2550 113),(R (R (R (R Z7064 u11 11) u55 55) u75 75) u119 119),Z1037⟩,⟨(R u96 Z1457 96),(R Z3101 u128 128),(R (R Z7764 u55 55) u119 119),(R u96 Z1457 96)⟩,⟨Z1846,Z3578,Z1846,Z1846⟩⟩⟩,⟨⟨⟨Z154,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3701,Z154⟩,⟨(R u13 Z739 13),(R u112 Z2287 112),(R (R Z6776 u11 11) u75 75),(R u13 Z739 13)⟩,⟨(R u85 Z1188 85),Z2674,(R (R Z7322 u11 11) u75 75),(R u85 Z1188 85)⟩,⟨(R u96 Z1599 96),(R Z3234 u64 64),(R u96 Z1599 96),(R u96 Z1599 96)⟩⟩,⟨⟨Z270,Z1978,Z3794,Z270⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2377 112),(R (R Z6879 u55 55) u119 119),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1307,(R u113 Z2921 113),(R (R Z7371 u11 11) u75 75),Z1307⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3337,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u112 Z2067 112),Z4739,(R (R Z349 u67 67) u69 69)⟩,⟨Z1018,(R u112 Z2472 112),(R (R Z7005 u55 55) u119 119),Z1018⟩,⟨Z1404,(R (R Z3023 u51 51) u57 57),Z7544,Z1404⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3495,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),(R u74 Z2180 74),Z5017,(R u74 (R u73 Z492 73) 74)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u113 Z2557 113),Z7131,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1501 85),Z3108,(R (R Z7792 u55 55) u119 119),(R u85 Z1501 85)⟩,⟨Z1854,Z3632,Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u54 Z1930 54),Z3708,(R (R Z188 u66 66) u67 67)⟩,⟨Z883,(R u41 (R u13 Z2314 13) 41),Z6808,Z883⟩,⟨(R u96 Z1229 96),Z2679,(R (R Z7329 u11 11) u75 75),(R u96 Z1229 96)⟩,⟨(R u96 Z1603 96),(R (R Z3262 u119 119) u128 128),(R u96 Z1603 96),(R u96 Z1603 96)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z2007,Z3847,(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z985 u67 67) u81 81),(R u112 Z2389 112),(R (R Z6897 u55 55) u119 119),(R (R Z985 u67 67) u81 81)⟩,⟨(R Z1333 u10 10),Z2946,(R (R Z7376 u11 11) u75 75),(R Z1333 u10 10)⟩,⟨(R (R Z1736 u33 33) u50 50),Z3359,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩⟩,⟨⟨Z359,(R u41 (R (R Z2105 u9 9) u33 33) 41),Z4747,Z359⟩,⟨Z1024,(R u112 Z2478 112),(R (R Z7031 u55 55) u119 119),Z1024⟩,⟨(R u96 Z1440 96),Z3048,(R (R Z7593 u55 55) u119 119),(R u96 Z1440 96)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3506,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩⟩,⟨⟨Z611,(R u41 Z2200 41),(R (R Z6715 u11 11) u75 75),Z611⟩,⟨(R u54 Z1114 54),(R u113 Z2604 113),Z7149,(R u54 Z1114 54)⟩,⟨(R u32 Z1532 32),Z3141,Z7816,(R u32 Z1532 32)⟩,⟨Z1859,Z3641,Z1859,Z1859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1874,Z3651,(R u1 Z36 1)⟩,⟨(R u13 (R Z643 u9 9) 13),(R u112 Z2269 112),Z6742,(R u13 (R Z643 u9 9) 13)⟩,⟨(R u85 Z1129 85),(R Z2626 u119 119),(R (R Z7169 u55 55) u119 119),(R u85 Z1129 85)⟩,⟨(R u96 Z1556 96),(R Z3157 u117 117),(R (R Z7850 u55 55) u119 119),(R u96 Z1556 96)⟩⟩,⟨⟨(R u13 (R u1 Z199 1) 13),Z1954,Z3764,(R u13 (R u1 Z199 1) 13)⟩,⟨(R (R Z908 u17 17) u50 50),(R (R Z2344 u77 77) u105 105),Z6847,(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1241 96),(R u54 Z2738 54),(R (R Z7356 u11 11) u75 75),(R u96 Z1241 96)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3322,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩⟩,⟨⟨(R Z321 u3 3),Z2025,Z3861,(R Z321 u3 3)⟩,⟨Z993,(R u112 Z2431 112),(R (R Z6926 u11 11) u75 75),Z993⟩,⟨(R u74 Z1353 74),Z2996,(R (R (R (R Z7393 u11 11) u55 55) u75 75) u119 119),(R u74 Z1353 74)⟩,⟨(R (R Z1762 u66 66) u97 97),Z3446,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩⟩,⟨⟨(R Z403 u80 80),(R u41 Z2138 41),Z4862,(R Z403 u80 80)⟩,⟨Z1030,(R u113 Z2508 113),(R (R Z7058 u11 11) u75 75),Z1030⟩,⟨(R u96 Z1451 96),Z3086,(R (R Z7744 u55 55) u119 119),(R u96 Z1451 96)⟩,⟨Z1828,Z3561,Z1828,Z1828⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1896 u33 33),Z3670,(R u1 Z42 1)⟩,⟨(R u74 Z715 74),(R u112 Z2279 112),(R (R Z6771 u11 11) u75 75),(R u74 Z715 74)⟩,⟨(R u85 Z1177 85),(R (R Z2652 u50 50) u51 51),(R (R Z7314 u11 11) u75 75),(R u85 Z1177 85)⟩,⟨Z1572,Z3191,Z1572,Z1572⟩⟩,⟨⟨(R u13 (R u1 Z212 1) 13),(R Z1974 u118 118),Z3771,(R u13 (R u1 Z212 1) 13)⟩,⟨(R (R Z934 u66 66) u81 81),(R u48 Z2364 48),(R (R Z6870 u55 55) u119 119),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R u54 Z2754 54),(R (R Z7362 u11 11) u75 75),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1648 96),Z3327,(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨Z346,(R u112 Z2061 112),Z3870,Z346⟩,⟨Z1005,(R u112 Z2435 112),Z6949,Z1005⟩,⟨(R u25 Z1375 25),Z3006,Z7525,(R u25 Z1375 25)⟩,⟨(R (R Z1787 u3 3) u33 33),Z3488,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),(R u41 Z2144 41),Z4925,(R u74 (R u73 Z488 73) 74)⟩,⟨Z1040,(R u113 Z2551 113),(R (R Z7065 u11 11) u75 75),Z1040⟩,⟨Z1466,(R Z3103 u128 128),(R (R Z7765 u55 55) u119 119),Z1466⟩,⟨Z1847,Z3613,Z1847,Z1847⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3703,Z156⟩,⟨(R (R Z749 u11 11) u16 16),Z2295,(R (R Z6777 u11 11) u75 75),(R (R Z749 u11 11) u16 16)⟩,⟨Z1191,Z2675,(R (R Z7324 u11 11) u75 75),Z1191⟩,⟨(R u96 Z1600 96),Z3249,(R u96 Z1600 96),(R u96 Z1600 96)⟩⟩,⟨⟨Z289,Z1988,Z3799,Z289⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2378 112),(R (R Z6880 u55 55) u119 119),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u25 Z1309 25),(R u113 Z2924 113),(R (R (R (R Z7373 u11 11) u55 55) u75 75) u119 119),(R u25 Z1309 25)⟩,⟨Z1712,Z3339,Z1712,Z1712⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u112 Z2070 112),Z4741,(R (R Z352 u67 67) u69 69)⟩,⟨Z1019,(R u112 Z2473 112),(R (R Z7012 u55 55) u119 119),Z1019⟩,⟨(R (R Z1407 u75 75) u89 89),Z3028,Z7545,(R (R Z1407 u75 75) u89 89)⟩,⟨Z1796,Z3496,Z1796,Z1796⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R u74 Z2182 74),Z5019,(R u74 (R Z511 u66 66) 74)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u113 Z2558 113),(R (R Z7133 u55 55) u119 119),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1507 85),(R Z3130 u57 57),(R (R Z7804 u55 55) u119 119),(R u85 Z1507 85)⟩,⟨Z1856,Z3633,Z1856,Z1856⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u54 Z1932 54),Z3713,(R (R Z189 u66 66) u67 67)⟩,⟨Z897,(R u13 Z2315 13),Z6840,Z897⟩,⟨(R u96 Z1232 96),Z2680,(R (R Z7330 u11 11) u75 75),(R u96 Z1232 96)⟩,⟨(R u96 Z1604 96),Z3317,(R u96 Z1604 96),(R u96 Z1604 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z2010,Z3848,(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z986 u67 67) u81 81),(R u48 Z2404 48),(R (R Z6918 u11 11) u75 75),(R (R Z986 u67 67) u81 81)⟩,⟨(R u74 Z1347 74),Z2962,(R (R (R (R Z7384 u11 11) u55 55) u75 75) u119 119),(R u74 Z1347 74)⟩,⟨(R (R Z1737 u33 33) u50 50),Z3372,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩⟩,⟨⟨Z360,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z4748,Z360⟩,⟨Z1025,(R u112 Z2481 112),(R (R Z7032 u55 55) u119 119),Z1025⟩,⟨(R u96 Z1444 96),Z3050,(R (R Z7608 u55 55) u119 119),(R u96 Z1444 96)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3553,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨(R (R Z616 u75 75) u80 80),(R u41 Z2203 41),Z6721,(R (R Z616 u75 75) u80 80)⟩,⟨(R u85 Z1122 85),(R u113 Z2605 113),Z7151,(R u85 Z1122 85)⟩,⟨(R u32 Z1535 32),(R Z3152 u117 117),(R (R Z7837 u55 55) u119 119),(R u32 Z1535 32)⟩,⟨Z1860,Z3642,Z1860,Z1860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z1892 u33 33),Z3663,(R u1 Z38 1)⟩,⟨(R u13 (R Z644 u9 9) 13),(R u112 Z2273 112),(R (R Z6744 u55 55) u119 119),(R u13 (R Z644 u9 9) 13)⟩,⟨(R Z1147 u118 118),Z2628,(R (R Z7307 u11 11) u75 75),(R Z1147 u118 118)⟩,⟨(R u96 Z1558 96),Z3158,(R (R Z7851 u55 55) u119 119),(R u96 Z1558 96)⟩⟩,⟨⟨(R u1 Z201 1),Z1955,Z3765,(R u1 Z201 1)⟩,⟨(R (R Z930 u66 66) u81 81),(R (R Z2346 u77 77) u105 105),(R (R Z6852 u55 55) u119 119),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1244 96),(R u54 Z2742 54),(R (R (R (R Z7358 u11 11) u55 55) u75 75) u119 119),(R u96 Z1244 96)⟩,⟨(R u96 Z1643 96),Z3323,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R Z323 u3 3),(R Z2027 u119 119),Z3866,(R Z323 u3 3)⟩,⟨Z999,(R u112 Z2432 112),(R (R (R (R Z6928 u11 11) u55 55) u75 75) u119 119),Z999⟩,⟨Z1360,Z2997,(R (R (R (R Z7394 u11 11) u55 55) u75 75) u119 119),Z1360⟩,⟨(R (R Z1763 u66 66) u97 97),Z3452,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨(R Z404 u80 80),(R u41 Z2139 41),Z4865,(R Z404 u80 80)⟩,⟨Z1035,(R u113 Z2512 113),(R (R Z7060 u11 11) u75 75),Z1035⟩,⟨(R u96 Z1452 96),Z3092,(R (R Z7755 u55 55) u119 119),(R u96 Z1452 96)⟩,⟨Z1834,Z3566,Z1834,Z1834⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1897 u33 33),Z3697,(R u1 Z45 1)⟩,⟨(R (R Z721 u77 77) u80 80),(R u112 Z2281 112),(R (R Z6773 u11 11) u75 75),(R (R Z721 u77 77) u80 80)⟩,⟨(R u85 Z1185 85),Z2664,(R (R (R (R Z7316 u11 11) u55 55) u75 75) u119 119),(R u85 Z1185 85)⟩,⟨(R u32 Z1573 32),(R (R Z3208 u118 118) u128 128),(R u32 Z1573 32),(R u32 Z1573 32)⟩⟩,⟨⟨Z258,(R Z1976 u118 118),Z3773,Z258⟩,⟨Z936,(R u112 Z2375 112),Z6872,Z936⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R u54 (R Z2759 u50 50) 54),(R (R (R (R Z7366 u11 11) u55 55) u75 75) u119 119),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1649 96),Z3328,(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u112 Z2064 112),Z3875,(R (R Z347 u67 67) u69 69)⟩,⟨Z1016,(R u112 Z2436 112),(R (R Z6955 u55 55) u119 119),Z1016⟩,⟨(R Z1385 u11 11),Z3009,(R (R Z7527 u55 55) u119 119),(R Z1385 u11 11)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3489,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),(R Z2162 u10 10),Z4967,(R u74 (R u73 Z489 73) 74)⟩,⟨Z1041,(R u113 Z2552 113),(R (R Z7066 u11 11) u75 75),Z1041⟩,⟨(R u25 (R u13 Z1472 13) 25),(R Z3104 u128 128),Z7768,(R u25 (R u13 Z1472 13) 25)⟩,⟨Z1848,Z3615,Z1848,Z1848⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R (R Z1923 u69 69) u97 97) u117 117),Z3704,(R Z164 u3 3)⟩,⟨(R (R (R Z772 u75 75) u77 77) u80 80),(R u41 Z2312 41),Z6796,(R (R (R Z772 u75 75) u77 77) u80 80)⟩,⟨(R Z1199 u119 119),Z2676,(R (R Z7326 u11 11) u75 75),(R Z1199 u119 119)⟩,⟨(R u96 Z1601 96),Z3250,(R u96 Z1601 96),(R u96 Z1601 96)⟩⟩,⟨⟨Z293,Z1990,Z3810,Z293⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2385 112),(R (R Z6885 u11 11) u75 75),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u25 Z1312 25),(R u113 Z2930 113),(R (R Z7374 u11 11) u75 75),(R u25 Z1312 25)⟩,⟨(R (R Z1733 u33 33) u50 50),Z3351,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩⟩,⟨⟨Z353,(R u112 Z2071 112),Z4745,Z353⟩,⟨Z1021,(R u112 Z2474 112),(R (R Z7023 u55 55) u119 119),Z1021⟩,⟨(R u32 Z1414 32),Z3035,(R (R Z7561 u55 55) u119 119),(R u32 Z1414 32)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3500,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩⟩,⟨⟨(R u74 Z605 74),Z2189,Z5274,(R u74 Z605 74)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z2574 u118 118),Z7146,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z3131 u57 57),(R (R Z7813 u55 55) u119 119),(R (R Z1515 u77 77) u89 89)⟩,⟨Z1857,Z3637,Z1857,Z1857⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u54 Z1934 54),Z3756,(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z905 u17 17) u50 50),Z2329,Z6842,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1235 96),(R u54 (R u49 Z2686 49) 54),(R (R Z7331 u11 11) u75 75),(R u96 Z1235 96)⟩,⟨(R u96 Z1606 96),Z3318,(R u96 Z1606 96),(R u96 Z1606 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z2014,Z3852,(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z988 u67 67) u81 81),(R u112 Z2428 112),(R (R Z6919 u11 11) u75 75),(R (R Z988 u67 67) u81 81)⟩,⟨Z1348,(R (R Z2971 u50 50) u57 57),(R (R Z7385 u11 11) u75 75),Z1348⟩,⟨(R Z1759 u97 97),Z3375,(R Z1759 u97 97),(R Z1759 u97 97)⟩⟩,⟨⟨Z380,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z4749,Z380⟩,⟨Z1027,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z7033 u55 55) u119 119),Z1027⟩,⟨(R u96 Z1445 96),Z3052,(R (R Z7627 u55 55) u119 119),(R u96 Z1445 96)⟩,⟨Z1818,Z3555,Z1818,Z1818⟩⟩,⟨⟨(R u13 Z621 13),Z2223,Z6722,(R u13 Z621 13)⟩,⟨(R u85 Z1124 85),(R u113 Z2615 113),(R (R Z7159 u55 55) u119 119),(R u85 Z1124 85)⟩,⟨(R u96 Z1546 96),(R Z3153 u117 117),(R (R Z7838 u55 55) u119 119),(R u96 Z1546 96)⟩,⟨Z1869,Z3644,Z1869,Z1869⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12239 ok12239)
