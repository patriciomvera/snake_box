import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s21158 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371927866530652176424) (lf 57349) (lf 57349)) (node (lf 16443154581) (lf 115458251046926) (lf 16443154581) (lf 16443154581)) (lf 8120901657) (lf 3514795)) (node (node (lf 918828891648401546) (lf 141303082745889) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8523341871) (lf 137449020801046) (lf 8523341871) (lf 8523341871)) (lf 778333) (lf 3260747)) (node (node (lf 1253401) (lf 10805755926) (lf 1253401) (lf 1253401)) (node (lf 114912455614661) (lf 13288407110) (lf 114912455614661) (lf 114912455614661)) (lf 17114734767) (lf 981891933633462330)) (node (node (lf 100617059377319) (lf 81372988112904) (lf 100617059377319) (lf 100617059377319)) (lf 7583965263) (lf 1153058410180837560) (lf 8043618171436002656284))) (node (node (node (lf 4764803079) (lf 9372026952319524274228) (lf 4764803079) (lf 4764803079)) (node (lf 3825655833) (lf 1107963581578412046) (lf 3825655833) (lf 3825655833)) (lf 50033349713947) (lf 3473689)) (node (node (lf 927837191354310794) (lf 88520619294732) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 499761) (lf 1062940778772611098) (lf 499761) (lf 499761)) (lf 2105565) (lf 3375457)) (node (node (lf 50029859659787) (lf 17247830052) (lf 50029859659787) (lf 50029859659787)) (node (lf 927853687049044106) (lf 16509747304) (lf 927853687049044106) (lf 927853687049044106)) (lf 16846332147) (lf 9371720687753653223440)) (node (node (lf 11068532865974057410572) (lf 666610819571761164) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 1728595) (lf 1135045111048782010) (lf 9372080982320913285148))) (node (node (node (lf 110512261243017) (lf 8855419042361449857082) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622809) (lf 891803995617148966) (lf 16711622809) (lf 16711622809)) (lf 6241869909) (lf 3309861)) (node (node (lf 7674638256168252833928) (lf 141296773840910) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450145) (lf 882796790993436708) (lf 1450145) (lf 1450145)) (lf 860231) (lf 3178869)) (node (node (lf 990895282853224588) (lf 16510099574) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 130305886871749) (lf 1107996566927245386) (lf 130305886871749) (lf 130305886871749)) (lf 139104664576181) (lf 6198817663272125448220)) (node (node (lf 3288719377) (lf 882782499758440460) (lf 3288719377) (lf 3288719377)) (lf 121510330785941) (lf 9445872513900345000124) (lf 7379535385880762466334))) (node (node (node (lf 1155085) (lf 9372026966613175435342) (lf 1155085) (lf 1155085)) (node (lf 12685107381) (lf 1062960572666839114) (lf 12685107381) (lf 12685107381)) (lf 14832738461) (lf 3522881)) (node (node (lf 117110136348821) (lf 88520753578006) (lf 117110136348821) (lf 117110136348821)) (node (lf 954875284611965122) (lf 11140923430) (lf 954875284611965122) (lf 954875284611965122)) (lf 1639378441399271468) (lf 3473789)) (node (node (lf 999903581619609742) (lf 141303082745960) (lf 999903581619609742) (lf 999903581619609742)) (lf 52232104534031) (lf 136905775538359) (lf 9371702679952213475356)) (node (node (lf 12282405011) (lf 78072305106958) (lf 12282405011) (lf 12282405011)) (lf 16577618119) (lf 1056881) (lf 9298086841542593069086)))) (node (node (node (node (lf 1597579) (lf 8043618180232095678508) (lf 1597579) (lf 1597579)) (node (lf 11437260579666835849238) (lf 135249460641806) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1777817) (lf 3375377)) (node (node (lf 43432789811215) (lf 1157502079175065608) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325087) (lf 7453376400973216923670) (lf 12819325087) (lf 12819325087)) (lf 761937) (lf 3359055)) (node (node (lf 84122774184073) (lf 1318938) (lf 84122774184073) (lf 84122774184073)) (node (lf 972891882211819716) (lf 137452242026566) (lf 972891882211819716) (lf 972891882211819716)) (lf 17047617710) (lf 1144046259834699888)) (node (node (lf 1384489) (lf 1107960283042971656) (lf 1384489) (lf 1384489)) (lf 7583965257) (lf 68727731871803) (lf 9371783744745506291740))) (node (node (node (lf 2617434119) (lf 9371864823832450269238) (lf 2617434119) (lf 2617434119)) (node (lf 3825541145) (lf 909809598033641494) (lf 3825541145) (lf 3825541145)) (lf 138003542139091) (lf 3244315)) (node (node (lf 26939175854089) (lf 141296639623180) (lf 26939175854089) (lf 26939175854089)) (node (lf 96718788214909369626001440) (lf 13556596762) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1777825) (lf 3490145)) (node (node (lf 1286173) (lf 17248337958) (lf 1286173) (lf 1286173)) (node (lf 51132458688581) (lf 135256305746036) (lf 51132458688581) (lf 51132458688581)) (lf 16577880275) (lf 9372026932528314974224)) (node (node (lf 129754989985965) (lf 82472767504396) (lf 129754989985965) (lf 129754989985965)) (lf 22683533395) (lf 68727732084829) (lf 7822194193255813709854))) (node (node (node (lf 109962438312073) (lf 9298239979323086733370) (lf 109962438312073) (lf 109962438312073)) (node (lf 16845873339) (lf 13557203018) (lf 16845873339) (lf 16845873339)) (lf 8389369941) (lf 3506477)) (node (node (lf 1237139) (lf 1157532865903755278) (lf 1237139) (lf 1237139)) (node (lf 1614019) (lf 13556596772) (lf 1614019) (lf 1614019)) (lf 581671) (lf 3424633)) (node (node (lf 52228882915351) (lf 1157533969039278148) (lf 52228882915351) (lf 52228882915351)) (node (lf 130305886871693) (lf 1126035154961088616) (lf 130305886871693) (lf 130305886871693)) (lf 136905641074869) (lf 6715326497336932417564)) (node (node (lf 3288670225) (lf 81373390127118) (lf 3288670225) (lf 3288670225)) (lf 119311307415701) (lf 115457138711704186634616894) (lf 8043618172535514284062))) (node (node (node (lf 42334217805837) (lf 9298239996915272777818) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685058221) (lf 135249863295080) (lf 12685058221) (lf 12685058221)) (lf 6376087583) (lf 3260741)) (node (node (lf 954862087519248530) (lf 1319060) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1630279) (lf 137450094542886) (lf 1630279) (lf 1630279)) (lf 139104396091597) (lf 3383707)) (node (node (lf 270365) (lf 1157559260491448428) (lf 270365) (lf 270365)) (lf 14027448523) (lf 17114783987) (lf 9371720694350722990108)) (node (node (lf 133053390700724) (lf 78072305188878) (lf 133053390700724) (lf 133053390700724)) (lf 14966907031) (lf 2105585) (lf 9298140884738121613342)))) (node (node (node (node (lf 2483101701) (lf 9372026947921477763116) (lf 2483101701) (lf 2483101701)) (node (lf 135802102669479) (lf 7748524301755060109326) (lf 135802102669479) (lf 135802102669479)) (lf 16711885001) (lf 3490065)) (node (node (lf 113809185431691) (lf 88519813136392) (lf 113809185431691) (lf 113809185431691)) (node (lf 17114325175) (lf 8707809041183276679190) (lf 17114325175) (lf 17114325175)) (lf 106390194915959185433296928) (lf 3227987)) (node (node (lf 7969822190145161576584) (lf 10805379098) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1663051) (lf 134153975529546) (lf 1663051) (lf 1663051)) (lf 13577380161132188794928) (lf 8043483056850111528976)) (node (node (lf 89462576903014139050622984) (lf 108860778528776) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14027448521) (lf 140204713140443) (lf 8043708243428550230044))) (node (node (node (lf 13745036271621) (lf 9372026953419035902006) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416639145) (lf 1212442) (lf 12416639145) (lf 12416639145)) (lf 138003676356811) (lf 3391773)) (node (node (lf 82209907429036952849072140) (lf 88520082128908) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564833) (lf 16375513114) (lf 1564833) (lf 1564833)) (lf 1990885) (lf 3244397)) (node (node (lf 10478164998020239958042) (lf 13154656324) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 44535388872717) (lf 909834883848290372) (lf 44535388872717) (lf 44535388872717)) (lf 1990867) (lf 8043483061248158040088)) (node (node (lf 1062952877965025420) (lf 945832893064970252) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1744981) (lf 114852675792889672658288700) (lf 6862972508620426952734))) (node (node (node (lf 5033271307) (lf 9371864833728054919240) (lf 5033271307) (lf 5033271307)) (node (lf 4094124077) (lf 16509993078) (lf 4094124077) (lf 4094124077)) (lf 8389369885) (lf 3424565)) (node (node (lf 99516071190675) (lf 1157540562485264398) (lf 99516071190675) (lf 99516071190675)) (node (lf 1613893) (lf 16509747236) (lf 1613893) (lf 1613893)) (lf 66528037642281) (lf 3539321)) (node (node (lf 34636696838159) (lf 1126007669787672644) (lf 34636696838159) (lf 34636696838159)) (lf 130305886822541) (lf 9298276040563618513076) (lf 7822131141761518780444)) (node (node (lf 11879702697) (lf 945837295138390030) (lf 11879702697) (lf 11879702697)) (lf 8117540287063797563540) (lf 17114816735) (lf 9371783745845017919518))) (node (node (node (lf 95118293049483) (lf 9372081016405773746266) (lf 95118293049483) (lf 95118293049483)) (node (lf 16980091037) (lf 91269531746326) (lf 16980091037) (lf 16980091037)) (lf 14967070927) (lf 3342663)) (node (node (lf 1252017190694215686) (lf 141301338243154) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1646665) (lf 111063828348996) (lf 1646665) (lf 1646665)) (lf 139104127590573) (lf 3539327)) (node (node (lf 1319069) (lf 78074452492296) (lf 1319069) (lf 1319069)) (lf 13893198023) (lf 66528440393833) (lf 8043591149838238384156)) (node (node (lf 1482805) (lf 7305658328797149446158) (lf 1482805) (lf 1482805)) (lf 1108007568621060246) (lf 3227907) (lf 9372080983420424912926)))) (node (node (node (node (lf 4630814725) (lf 9372026949020989390894) (lf 4630814725) (lf 4630814725)) (node (lf 16577388711) (lf 909805197034340366) (lf 16577388711) (lf 16577388711)) (lf 67626206978075) (lf 3277079)) (node (node (lf 783713206245908618) (lf 909815644542287880) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 516153) (lf 9224480004834669281302) (lf 516153) (lf 516153)) (lf 2105567) (lf 3391829)) (node (node (lf 32437539397643) (lf 1318948) (lf 32437539397643) (lf 32437539397643)) (node (lf 120410416455883) (lf 134154512400466) (lf 120410416455883) (lf 120410416455883)) (lf 16175177905) (lf 7526983229984559317008)) (node (node (lf 828759099802173576) (lf 137448081276936) (lf 828759099802173576) (lf 828759099802173576)) (lf 16174948557) (lf 1144052860663513306) (lf 9298140883638609985564))) (node (node (node (lf 40134926082057) (lf 8043699252721969889338) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416622745) (lf 1212452) (lf 12416622745) (lf 12416622745)) (lf 1126021967399051474) (lf 3359007)) (node (node (lf 114908697043081) (lf 1157559254048997388) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548449) (lf 1126015363751493658) (lf 1548449) (lf 1548449)) (lf 15906676933) (lf 3457393)) (node (node (lf 121506572181645) (lf 1319016) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912724082885) (lf 909835983359918150) (lf 114912724082885) (lf 114912724082885)) (lf 66528305913909) (lf 8043618169236979400728)) (node (node (lf 12819226791) (lf 115458116829196) (lf 12819226791) (lf 12819226791)) (lf 12544308438262711230546) (lf 139105067245789) (lf 8043591150937750011934))) (node (node (node (lf 9597722763) (lf 9371927886321861476428) (lf 9597722763) (lf 9597722763)) (node (lf 8389107765) (lf 108861584113734) (lf 8389107765) (lf 8389107765)) (lf 14832853149) (lf 3408193)) (node (node (lf 117110136283283) (lf 1157554856136638478) (lf 117110136283283) (lf 117110136283283)) (node (lf 1459212463857246212) (lf 107763280150566) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 68727060930605) (lf 3375485)) (node (node (lf 86441664369572614550798358) (lf 1157540566511796298) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8707854109071898132620) (lf 9298276040562678857908) (lf 9297870667660967264284)) (node (node (lf 16174686381) (lf 1107966881724022798) (lf 16174686381) (lf 16174686381)) (lf 14564352151) (lf 2105473) (lf 9150503881753393463326))) (node (node (node (lf 112711552868493) (lf 88520082333708) (lf 112711552868493) (lf 112711552868493)) (node (lf 8523341883) (lf 10067181590) (lf 8523341883) (lf 8523341883)) (lf 2089183) (lf 3490121)) (node (node (lf 12282175639) (lf 134151224328308) (lf 12282175639) (lf 12282175639)) (node (lf 57729259970569) (lf 135253084520516) (lf 57729259970569) (lf 57729259970569)) (lf 1135039063399366828) (lf 981891931620196380)) (node (node (lf 1315075283132653572) (lf 81372987555848) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 14966972615) (lf 113643749955258445145505848) (lf 7379535384781250838556)) (node (node (lf 12416622741) (lf 9002758783581515202574) (lf 12416622741) (lf 12416622741)) (lf 8120901717) (lf 3350935) (lf 9371783751342576058408))))) (node (node (node (node (node (lf 90117) (lf 9372026945722454507560) (lf 90117) (lf 90117)) (node (lf 1098981675520925844) (lf 9530310670) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 1777877) (lf 3547567)) (node (node (lf 918828892453732493) (lf 141303619682337) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8523341855) (lf 7748515298953851863062) (lf 8523341855) (lf 8523341855)) (lf 778329) (lf 3342667)) (node (node (lf 10330573028833030774806) (lf 17248206870) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 119310502125765) (lf 129755660517446) (lf 119310502125765) (lf 119310502125765)) (lf 16174932143) (lf 927851487487967304)) (node (node (lf 11678318759) (lf 82472499068936) (lf 11678318759) (lf 11678318759)) (lf 5436465169) (lf 2056315) (lf 8855274910680699322396))) (node (node (node (lf 1543626759) (lf 9372080995515052818484) (lf 1543626759) (lf 1543626759)) (node (lf 8120639543) (lf 82473304408086) (lf 8120639543) (lf 8120639543)) (lf 67626072694811) (lf 3490073)) (node (node (lf 1187857) (lf 141297177427980) (lf 1187857) (lf 1187857)) (node (lf 466993) (lf 1098969576328445978) (lf 466993) (lf 466993)) (lf 1810593) (lf 3408225)) (node (node (lf 50031738740763) (lf 134151224066084) (lf 50031738740763) (lf 50031738740763)) (node (lf 981896882577490058) (lf 16778215528) (lf 981896882577490058) (lf 981896882577490058)) (lf 16443662547) (lf 9371765723749927010320)) (node (node (lf 130304007577741) (lf 639588114645499916) (lf 130304007577741) (lf 130304007577741)) (lf 185823505580115) (lf 1144052310303523002) (lf 8043537107742221467678))) (node (node (node (lf 92369178460297) (lf 9150566947541339553850) (lf 92369178460297) (lf 92369178460297)) (node (lf 1531963) (lf 91269398069286) (lf 1531963) (lf 1531963)) (lf 6241869901) (lf 3326245)) (node (node (lf 10134659219) (lf 88520215789582) (lf 10134659219) (lf 10134659219)) (node (lf 2105521) (lf 909818389160312868) (lf 2105521) (lf 2105521)) (lf 860199) (lf 3309941)) (node (node (lf 8117414157133615890572) (lf 17248993398) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 112713566560397) (lf 1126010965705162826) (lf 112713566560397) (lf 112713566560397)) (lf 139104933028053) (lf 6346391615862070296604)) (node (node (lf 3288703017) (lf 891789699013197836) (lf 3288703017) (lf 3288703017)) (lf 134704470319301) (lf 9445872513899808129212) (lf 7527109338470707314718))) (node (node (node (lf 24740957921293) (lf 9372081009808703979598) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685107373) (lf 1098989369685868618) (lf 12685107373) (lf 12685107373)) (lf 16980353181) (lf 3547567)) (node (node (lf 810733705035423890) (lf 10805739546) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1026932878649893058) (lf 129753513033766) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 139104396091621) (lf 3506557)) (node (node (lf 8191210140627843072142) (lf 141303619682408) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 100948774286038799349235726) (lf 17114800375) (lf 6862963500321660567580)) (node (node (lf 16308953269) (lf 1062927584632979470) (lf 16308953269) (lf 16308953269)) (lf 14161600663) (lf 2105599) (lf 8043735266125826129950)))) (node (node (node (node (lf 1597587) (lf 9371864818334892130348) (lf 1597587) (lf 1597587)) (node (lf 12416639143) (lf 137448483930126) (lf 12416639143) (lf 12416639143)) (lf 14564368585) (lf 3408145)) (node (node (lf 43433863553039) (lf 725157614459142152) (lf 43433863553039) (lf 43433863553039)) (node (lf 17114325179) (lf 7748542320551616135190) (lf 17114325179) (lf 17114325179)) (lf 729169) (lf 3457359)) (node (node (lf 101715094462613) (lf 2105370) (lf 101715094462613) (lf 101715094462613)) (node (lf 7969930299079227113608) (lf 115462277578826) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16107815086) (lf 1144052856904466556)) (node (node (lf 22542605918217) (lf 7231871349203642138632) (lf 22542605918217) (lf 22542605918217)) (lf 5436416017) (lf 69827243499579) (lf 8043681221830785957916))) (node (node (node (lf 4764917767) (lf 9371873831031705026614) (lf 4764917767) (lf 4764917767)) (node (lf 8120639529) (lf 82473305047062) (lf 8120639529) (lf 8120639529)) (lf 138003542139083) (lf 3277083)) (node (node (lf 44531361882121) (lf 88520081571852) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564861) (lf 14093533210) (lf 1564861) (lf 1564861)) (lf 2105553) (lf 3514795)) (node (node (lf 33537051025421) (lf 141298385092646) (lf 33537051025421) (lf 33537051025421)) (node (lf 59928551710789) (lf 137455329034356) (lf 59928551710789) (lf 59928551710789)) (lf 2023667) (lf 9372080975723843518480)) (node (node (lf 129754184654988) (lf 9395453964) (lf 129754184654988) (lf 129754184654988)) (lf 14698586323) (lf 68727732084797) (lf 8043555122140730982430))) (node (node (node (lf 1138699) (lf 9372026955618059157562) (lf 1138699) (lf 1138699)) (node (lf 16845889723) (lf 14094073938) (lf 16845889723) (lf 16845889723)) (lf 6241820701) (lf 3522861)) (node (node (lf 14161207443) (lf 891801246435426318) (lf 14161207443) (lf 14161207443)) (node (lf 1630403) (lf 14093533220) (lf 1630403) (lf 1630403)) (lf 8121098345) (lf 3449251)) (node (node (lf 34636696870927) (lf 141300398358596) (lf 34636696870927) (lf 34636696870927)) (lf 114912724033677) (lf 139104664461525) (lf 6862900449926877265948)) (node (node (lf 7583703081) (lf 9933275150) (lf 7583703081) (lf 7583703081)) (lf 121510330671253) (lf 14093889002893577273406) (lf 8855274911780210950174))) (node (node (node (lf 86321394720907) (lf 9372026973210245202010) (lf 86321394720907) (lf 86321394720907)) (node (lf 12685058205) (lf 10066542614) (lf 12685058205) (lf 12685058205)) (lf 6375989279) (lf 3293509)) (node (node (lf 954862087519273109) (lf 2105492) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1468216364308684806) (lf 909818391173873702) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 139104396091565) (lf 3408255)) (node (node (lf 270361) (lf 1126029660020228204) (lf 270361) (lf 270361)) (lf 14027448519) (lf 16577880247) (lf 6862972507520915324956)) (node (node (lf 133053122248850) (lf 1107963581577854990) (lf 133053122248850) (lf 133053122248850)) (lf 16577519767) (lf 3162371) (lf 9371927861033094037534)))) (node (node (node (node (lf 4630585349) (lf 9372062976718496792620) (lf 4630585349) (lf 4630585349)) (node (lf 12819292327) (lf 891790798524825614) (lf 12819292327) (lf 12819292327)) (lf 14564270233) (lf 3522833)) (node (node (lf 96217938927759) (lf 10805641224) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819226783) (lf 9224317875248083648534) (lf 12819226783) (lf 12819226783)) (lf 1827037) (lf 3277139)) (node (node (lf 7969822190145161560200) (lf 17247830042) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1486230763086635018) (lf 135253487173706) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 13577380161131920359472) (lf 9371648630159615164432)) (node (node (lf 97318121824393) (lf 115457848393736) (lf 97318121824393) (lf 97318121824393)) (lf 16174948559) (lf 140204578857179) (lf 8043735265026314502172))) (node (node (node (lf 22541666230281) (lf 9372062982216054931510) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416639129) (lf 107762072191002) (lf 12416639129) (lf 12416639129)) (lf 138003407855819) (lf 3440925)) (node (node (lf 82209907429036952849072136) (lf 141296640262156) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105535) (lf 16509747226) (lf 2105535) (lf 2105535)) (lf 1876163) (lf 3285391)) (node (node (lf 85837127663781805736280076) (lf 13288874054) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59928551661581) (lf 9076707919149887209540) (lf 59928551661581) (lf 59928551661581)) (lf 2007157) (lf 6862900447727854010392)) (node (node (lf 1433647) (lf 91268860657676) (lf 1433647) (lf 1433647)) (lf 64327135158341) (lf 114852675792889672121417788) (lf 8043564129339985739806))) (node (node (node (lf 1812062219) (lf 9372026963314640552008) (lf 1812062219) (lf 1812062219)) (node (lf 4094124061) (lf 909834886801080388) (lf 4094124061) (lf 4094124061)) (lf 14832853205) (lf 3359031)) (node (node (lf 117108257235091) (lf 88520216346638) (lf 117108257235091) (lf 117108257235091)) (node (lf 46734412161093) (lf 1107993268392067108) (lf 46734412161093) (lf 46734412161093)) (lf 66527500509225) (lf 3187075)) (node (node (lf 52228882882575) (lf 909835987185123398) (lf 52228882882575) (lf 52228882882575)) (lf 130306960629901) (lf 9298276040563618382004) (lf 8043492070646436053020)) (node (node (lf 16174686383) (lf 81373390766094) (lf 16174686383) (lf 16174686383)) (lf 9003002018649834406036) (lf 17114816703) (lf 8043681222930297585694))) (node (node (node (lf 112710479093899) (lf 9372063014101892137072) (lf 112710479093899) (lf 112710479093899)) (node (lf 4228341815) (lf 107762206408726) (lf 4228341815) (lf 4228341815)) (lf 17114587355) (lf 3408201)) (node (node (lf 1252030385236402182) (lf 10805739624) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 57729259987013) (lf 115461874925636) (lf 57729259987013) (lf 57729259987013)) (lf 130307497500845) (lf 900827137522073616)) (node (node (lf 1319065) (lf 639585920856735752) (lf 1319065) (lf 1319065)) (lf 113813078204559) (lf 66528440393817) (lf 6863008536317934354460)) (node (node (lf 64325524299813) (lf 7453232281387094294542) (lf 64325524299813) (lf 64325524299813)) (lf 1108004269683425430) (lf 3260675) (lf 9371765736944066543656)))) (node (node (node (node (lf 1006706695) (lf 9371765743541136310324) (lf 1006706695) (lf 1006706695)) (node (lf 16577388695) (lf 9076707889463073259534) (lf 16577388695) (lf 16577388695)) (lf 52232909840411) (lf 3375385)) (node (node (lf 927828394321764490) (lf 88519813693448) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 516145) (lf 294938) (lf 516145) (lf 516145)) (lf 1826977) (lf 3424597)) (node (node (lf 50029725442059) (lf 2105380) (lf 50029725442059) (lf 50029725442059)) (node (lf 113813212455051) (lf 135254024044626) (lf 113813212455051) (lf 113813212455051)) (lf 16174948529) (lf 8043492064049366286352)) (node (node (lf 101166882300040) (lf 909801898499457032) (lf 101166882300040) (lf 101166882300040)) (lf 16174948553) (lf 1144052860663513274) (lf 9371927859933582409756))) (node (node (node (lf 92919001391241) (lf 9371864826031473524794) (lf 92919001391241) (lf 92919001391241)) (node (lf 16711622837) (lf 107762072191012) (lf 16711622837) (lf 16711622837)) (lf 1126021967399051466) (lf 3408159)) (node (node (lf 7674566190327676371080) (lf 88520619311118) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 2105533) (lf 129749620686874) (lf 2105533) (lf 2105533)) (lf 16443547845) (lf 3482023)) (node (node (lf 121508719730837) (lf 2105448) (lf 121508719730837) (lf 121508719730837)) (node (lf 130306155323595) (lf 9076707920249398837318) (lf 130306155323595) (lf 130306155323595)) (lf 1675407239156768852) (lf 9371864807339775852568)) (node (node (lf 11745419407) (lf 9396092940) (lf 11745419407) (lf 11745419407)) (lf 12544308438262711230532) (lf 139105067180253) (lf 6863008537417445982238))) (node (node (node (lf 13624254603) (lf 9372026965513663807564) (lf 13624254603) (lf 13624254603)) (node (lf 4094009373) (lf 1107994369917370438) (lf 4094009373) (lf 4094009373)) (lf 14832804045) (lf 3440961)) (node (node (lf 99516339658901) (lf 1157559254183215118) (lf 99516339658901) (lf 99516339658901)) (node (lf 117111747322053) (lf 108862791794726) (lf 117111747322053) (lf 117111747322053)) (lf 62129722466349) (lf 3391869)) (node (node (lf 86441664369572614550765582) (lf 111061479784522) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8707854109071898083468) (lf 2023543) (lf 9371657643955939688476)) (node (node (lf 11879653521) (lf 82472901722126) (lf 11879653521) (lf 11879653521)) (lf 16577667271) (lf 1056895) (lf 9298077834343338311710))) (node (node (node (lf 112711552966797) (lf 88520216551438) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228309023) (lf 129752439291926) (lf 4228309023) (lf 4228309023)) (lf 1826975) (lf 3539273)) (node (node (lf 10671546515) (lf 141303619944564) (lf 10671546515) (lf 10671546515)) (node (lf 99135164195684672269221896) (lf 137452107808836) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1135039063399170220) (lf 878304192522305566)) (node (node (lf 1315079681179164676) (lf 9933225992) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 13893165199) (lf 113643749955257345633878072) (lf 7527109337371195686940)) (node (node (lf 16443187381) (lf 9076545759876487626766) (lf 16443187381) (lf 16443187381)) (lf 5973385241) (lf 3416479) (lf 9371846801737359360040))))) (node (node (node (node (node (lf 141837671120900) (lf 9372080988917983051816) (lf 141837671120900) (lf 141837671120900)) (node (lf 1499191) (lf 129751902421006) (lf 1499191) (lf 1499191)) (lf 1777865) (lf 3383707)) (node (node (lf 1171471) (lf 137449759055994) (lf 1171471) (lf 1171471)) (node (lf 12819325111) (lf 882787997316579350) (lf 12819325111) (lf 12819325111)) (lf 778321) (lf 3391821)) (node (node (lf 84628054252200188107210760) (lf 141297311350806) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 110514274869385) (lf 134153707094086) (lf 110514274869385) (lf 110514274869385)) (lf 17114456239) (lf 1080973874818842696)) (node (node (lf 12215189671) (lf 9127018504) (lf 12215189671) (lf 12215189671)) (lf 7583965261) (lf 69827377979483) (lf 9150422815860589019164))) (node (node (node (lf 2617368583) (lf 8043618185729653817398) (lf 2617368583) (lf 2617368583)) (node (lf 3825639449) (lf 82473304490006) (lf 3825639449) (lf 3825639449)) (lf 67626072629275) (lf 3522841)) (node (node (lf 9346855575561) (lf 1157507577001721868) (lf 9346855575561) (lf 9346855575561)) (node (lf 1056825) (lf 13153894426) (lf 1056825) (lf 1056825)) (lf 1777873) (lf 3440993)) (node (node (lf 10404369013426366930954) (lf 135250735710244) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 981897982089117834) (lf 135255768875116) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007283) (lf 8043618164838932889616)) (node (node (lf 130304812884109) (lf 9933258764) (lf 130304812884109) (lf 130304812884109)) (lf 22683484243) (lf 2072701) (lf 6862963501421172195358))) (node (node (node (lf 109961364504713) (lf 9298140900131284402234) (lf 109961364504713) (lf 109961364504713)) (node (lf 67624059232283) (lf 13154549828) (lf 67624059232283) (lf 67624059232283)) (lf 8389369947) (lf 3408169)) (node (node (lf 1220755) (lf 1157516373229092878) (lf 1220755) (lf 1220755)) (node (lf 2105505) (lf 13153894436) (lf 2105505) (lf 2105505)) (lf 974919) (lf 3252619)) (node (node (lf 17044242358287) (lf 16778535034) (lf 17044242358287) (lf 17044242358287)) (node (lf 130306960629963) (lf 9224480033421971603530) (lf 130306960629963) (lf 130306960629963)) (lf 139104933028021) (lf 6420178592157042720796)) (node (node (lf 3288702993) (lf 9002956940865608237068) (lf 3288702993) (lf 3288702993)) (lf 117112149942421) (lf 9445872510601273245884) (lf 7600896314765679738910))) (node (node (node (lf 42333143965709) (lf 9372026969911710318676) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685107357) (lf 1107996568940625994) (lf 12685107357) (lf 12685107357)) (lf 6376087631) (lf 3178821)) (node (node (lf 954848893111279762) (lf 17248190490) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1026937276696404162) (lf 134151559610406) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 132507057823949) (lf 3539325)) (node (node (lf 1318945) (lf 135250735710312) (lf 1318945) (lf 1318945)) (lf 12322848423588720590862) (lf 140204444672183) (lf 8043555121041219354652)) (node (node (lf 12550856851) (lf 747675606019506190) (lf 12550856851) (lf 12550856851)) (lf 16577618071) (lf 2105597) (lf 8855419026968287068190)))) (node (node (node (node (lf 13020315786) (lf 9371900847131911159852) (lf 13020315786) (lf 13020315786)) (node (lf 16577405111) (lf 882783599270068238) (lf 16577405111) (lf 16577405111)) (lf 16711885013) (lf 3440913)) (node (node (lf 81605370651179753903570950) (lf 88520619261960) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12819292335) (lf 909809595080851478) (lf 12819292335) (lf 12819292335)) (lf 1056857) (lf 3162451)) (node (node (lf 6789122479188201341064) (lf 141300532297754) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 972891882211819656) (lf 13556842570) (lf 972891882211819656) (lf 972891882211819656)) (lf 17047339182) (lf 5829873768000938803216)) (node (node (lf 57727112241189) (lf 8707610875103090622472) (lf 57727112241189) (lf 57727112241189)) (lf 7583965201) (lf 1702428837122097210) (lf 8043699236229295472668))) (node (node (node (lf 1122313) (lf 9371900852629469298742) (lf 1122313) (lf 1122313)) (node (lf 8120639513) (lf 1062931985364516886) (lf 8120639513) (lf 8120639513)) (lf 122610245066955) (lf 3293467)) (node (node (lf 44533509398537) (lf 10805673996) (lf 44533509398537) (lf 44533509398537)) (node (lf 1564857) (lf 851994) (lf 1564857) (lf 1564857)) (lf 1712289) (lf 3539297)) (node (node (lf 51129237069837) (lf 1107976778603741222) (lf 51129237069837) (lf 51129237069837)) (node (lf 42336231399437) (lf 137455463252086) (lf 42336231399437) (lf 42336231399437)) (lf 16846315731) (lf 5829873772398985314328)) (node (node (lf 1062952877965025420) (lf 945832893064888332) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14295916691) (lf 114852675792889672658419804) (lf 9150359766565317345310))) (node (node (node (lf 1006739467) (lf 9298276008120105762874) (lf 1006739467) (lf 1006739467)) (node (lf 137451705696443) (lf 1212520) (lf 137451705696443) (lf 137451705696443)) (lf 8389369933) (lf 3506479)) (node (node (lf 1728659) (lf 909815644944941070) (lf 1728659) (lf 1728659)) (node (lf 1663171) (lf 852004) (lf 1663171) (lf 1663171)) (lf 7047028777) (lf 3473785)) (node (node (lf 52228882915343) (lf 1157554859760517188) (lf 52228882915343) (lf 52228882915343)) (lf 130306155323533) (lf 139104664461493) (lf 7526983236581629083676)) (node (node (lf 7583703057) (lf 891794099609845774) (lf 7583703057) (lf 7583703057)) (lf 134704470204565) (lf 14093889002893308837950) (lf 9150422816960100646942))) (node (node (node (lf 95117487743115) (lf 9298276025712291807322) (lf 95117487743115) (lf 95117487743115)) (node (lf 16980091061) (lf 945838390623027222) (lf 16980091061) (lf 16980091061)) (lf 8523603999) (lf 3342661)) (node (node (lf 1237015) (lf 141300398719044) (lf 1237015) (lf 1237015)) (node (lf 13893181639) (lf 9076707902657212792870) (lf 13893181639) (lf 13893181639)) (lf 132507057627309) (lf 3473791)) (node (node (lf 270353) (lf 630578717038575624) (lf 270353) (lf 270353)) (lf 114912858267791) (lf 17114783927) (lf 8043564128240474112028)) (node (node (lf 133053390684306) (lf 91268994875406) (lf 133053390684306) (lf 133053390684306)) (lf 1108007568621060294) (lf 3187075) (lf 9298239963929923944478)))) (node (node (node (node (lf 2483134469) (lf 9372080991117006307372) (lf 2483134469) (lf 2483134469)) (node (lf 12819292311) (lf 9002902898769591320590) (lf 12819292311) (lf 12819292311)) (lf 16711884953) (lf 3211543)) (node (node (lf 113811198713999) (lf 1157532865501102088) (lf 113811198713999) (lf 113811198713999)) (node (lf 17114325167) (lf 1107967979624923158) (lf 17114325167) (lf 17114325167)) (lf 1827033) (lf 3293523)) (node (node (lf 32437673631771) (lf 141303619682330) (lf 32437673631771) (lf 32437673631771)) (node (lf 1486237360156401674) (lf 14093713490) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 111225898279994892218925104) (lf 6346391609265000529936)) (node (node (lf 101716168335497) (lf 9127657480) (lf 101716168335497) (lf 101716168335497)) (lf 14027448465) (lf 140204578660539) (lf 8855419025868775440412))) (node (node (node (lf 40133852274697) (lf 9372080996614564446262) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622839) (lf 9932963866) (lf 16711622839) (lf 16711622839)) (lf 9224371956933029675210) (lf 3473693)) (node (node (lf 82209907429036952849055752) (lf 1157554856002420748) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548473) (lf 16778215450) (lf 1548473) (lf 1548473)) (lf 16242213058) (lf 3408241)) (node (node (lf 10478164998020239958028) (lf 17248600134) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 100344827939109294114947084) (lf 1126007667170279492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727597867093) (lf 8043492068447412797464)) (node (node (lf 11142112670088899641358) (lf 8707610877302113878028) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 64327672045637) (lf 114852675792886373586534460) (lf 9297942726354516951070))) (node (node (node (lf 5033287691) (lf 9372081006510169096264) (lf 5033287691) (lf 5033287691)) (node (lf 8389107771) (lf 909835986312708166) (lf 8389107771) (lf 8389107771)) (lf 14832853197) (lf 3350935)) (node (node (lf 99516339626131) (lf 141296774479886) (lf 99516339626131) (lf 99516339626131)) (node (lf 1459208065542299652) (lf 111057654333476) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1941613) (lf 3219847)) (node (node (lf 52231030431767) (lf 141300532576326) (lf 52231030431767) (lf 52231030431767)) (lf 8707854109071898132676) (lf 9150688575524852891828) (lf 8855148809891132719132)) (node (node (lf 11879686313) (lf 1062930885450235918) (lf 11879686313) (lf 11879686313)) (lf 9003002018649834291348) (lf 17114783935) (lf 7822338308443889827870))) (node (node (node (lf 112711552835723) (lf 9372081028500401651824) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228341807) (lf 108861718052886) (lf 4228341807) (lf 4228341807)) (lf 14967070879) (lf 3424585)) (node (node (lf 10268893331) (lf 17248190568) (lf 10268893331) (lf 10268893331)) (node (lf 40136939708425) (lf 13154189380) (lf 40136939708425) (lf 40136939708425)) (lf 139104127393965) (lf 878288799225069596)) (node (node (lf 1319057) (lf 675621317093015560) (lf 1319057) (lf 1319057)) (lf 14966972619) (lf 66528440393785) (lf 8043600157037493141532)) (node (node (lf 1387172460931514421) (lf 7748380186566983991310) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 1108007568620961942) (lf 3285391) (lf 8043618178033072422952)))) (node (node (node (node (lf 1543577607) (lf 8043618184630142189620) (lf 1543577607) (lf 1543577607)) (node (lf 105015642742935) (lf 945833994053369870) (lf 105015642742935) (lf 105015642742935)) (lf 67626341195803) (lf 3408153)) (node (node (lf 927837190414786698) (lf 141296371826696) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1056831) (lf 11140382746) (lf 1056831) (lf 1056831)) (lf 1810649) (lf 3539285)) (node (node (lf 50031738724379) (lf 111061479538724) (lf 50031738724379) (lf 50031738724379)) (node (lf 120410282221707) (lf 15838576744) (lf 120410282221707) (lf 120410282221707)) (lf 1153054011597390000) (lf 9297870661063897497616)) (node (node (lf 1417261) (lf 9076707886164538376200) (lf 1417261) (lf 1417261)) (lf 14027399313) (lf 9372081034555501002938) (lf 9372026939125384740892))) (node (node (node (lf 110511187435657) (lf 8043708259921224646714) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416524441) (lf 9932963876) (lf 12416524441) (lf 12416524441)) (lf 1126020867820241098) (lf 3490079)) (node (node (lf 7674638256168252850316) (lf 141297177444366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515681) (lf 134148204068890) (lf 1515681) (lf 1515681)) (lf 134156258156740) (lf 3506545)) (node (node (lf 990879889489035404) (lf 17248911468) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 114912724082829) (lf 945864780378947654) (lf 114912724082829) (lf 114912724082829)) (lf 1675407238955171892) (lf 9372026936926361485336)) (node (node (lf 12819226767) (lf 135249326424076) (lf 12819226767) (lf 12819226767)) (lf 119311307530437) (lf 139104664527037) (lf 8043600158137004769310))) (node (node (node (lf 13624270987) (lf 9372062994310682837068) (lf 13624270987) (lf 13624270987)) (node (lf 8389107757) (lf 1126008768426885190) (lf 8389107757) (lf 8389107757)) (lf 14832803997) (lf 3473729)) (node (node (lf 117108525703317) (lf 1157560353694859278) (lf 117108525703317) (lf 117108525703317)) (node (lf 125907840344261) (lf 111061815083046) (lf 125907840344261) (lf 125907840344261)) (lf 68726792233005) (lf 3416479)) (node (node (lf 999887088878010510) (lf 141300801011786) (lf 999887088878010510) (lf 999887088878010510)) (lf 1695823) (lf 8523817079) (lf 6862945485923151052828)) (node (node (lf 16174686377) (lf 747675606019424270) (lf 16174686377) (lf 16174686377)) (lf 14564253847) (lf 1056893) (lf 9371864810638310735902))) (node (node (node (lf 774704907479523466) (lf 10805739649) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8523341879) (lf 134150485868566) (lf 8523341879) (lf 8523341879)) (lf 14966972575) (lf 3162443)) (node (node (lf 12282224791) (lf 141303754162294) (lf 12282224791) (lf 12282224791)) (node (lf 99135754527527676485877768) (lf 111063962566726) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1135037413527748780) (lf 900827138461597726)) (node (node (lf 1315079681447600132) (lf 882786899952435208) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 8191291231262545068174) (lf 9445854497302812229816) (lf 7600896313666168111132)) (node (node (lf 12685058197) (lf 107761669537806) (lf 12685058197) (lf 12685058197)) (lf 8120901705) (lf 3449251) (lf 9371864816135868874792))))) (node (node (node (node (node (lf 1204363) (lf 9371765739143089799212) (lf 1204363) (lf 1204363)) (node (lf 65424633159703) (lf 134149948997646) (lf 65424633159703) (lf 65424633159703)) (lf 2040025) (lf 3244303)) (node (node (lf 25840603766799) (lf 725156514947497992) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325103) (lf 9076680872263355498518) (lf 12819325103) (lf 12819325103)) (lf 761945) (lf 3490125)) (node (node (lf 10330573028833030774792) (lf 1157559254720086038) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 114912455614601) (lf 135253218738246) (lf 114912455614601) (lf 114912455614601)) (lf 17047617742) (lf 1144026468625399884)) (node (node (lf 12215238823) (lf 747672307484622856) (lf 12215238823) (lf 12215238823)) (lf 5436448785) (lf 69827377979451) (lf 9297996768450533867548))) (node (node (node (lf 4764852231) (lf 9371846809433940754486) (lf 4764852231) (lf 4764852231)) (node (lf 8120639541) (lf 10067542038) (lf 8120639541) (lf 8120639541)) (lf 121510733439179) (lf 3195163)) (node (node (lf 26939175854093) (lf 88520081489932) (lf 26939175854093) (lf 26939175854093)) (node (lf 1056817) (lf 13288128538) (lf 1056817) (lf 1056817)) (lf 2105561) (lf 3473761)) (node (node (lf 10404369013426501148682) (lf 11141390374) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1679437) (lf 137454792163436) (lf 1679437) (lf 1679437)) (lf 16846348531) (lf 9371864802941729341456)) (node (node (lf 103365905588364) (lf 891794099475628044) (lf 103365905588364) (lf 103365905588364)) (lf 185823505580115) (lf 68727732084845) (lf 7527046288075924013086))) (node (node (node (lf 109962438246537) (lf 9371927876426256826426) (lf 109962438246537) (lf 109962438246537)) (node (lf 67624193450011) (lf 13288767558) (lf 67624193450011) (lf 67624193450011)) (lf 6241869853) (lf 3391789)) (node (node (lf 14161191059) (lf 10805690382) (lf 14161191059) (lf 14161191059)) (node (lf 9445588753034933305504) (lf 13288128548) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 974887) (lf 3408249)) (node (node (lf 34636696870935) (lf 17249026170) (lf 34636696870935) (lf 34636696870935)) (node (lf 121509793849485) (lf 1108000964973756498) (lf 121509793849485) (lf 121509793849485)) (lf 136905641205941) (lf 6641539521041959993372)) (node (node (lf 7583703085) (lf 1107962482066784268) (lf 7583703085) (lf 7583703085)) (lf 134704470319253) (lf 14093889002893577470014) (lf 7822257243650597011486))) (node (node (node (lf 42334217707533) (lf 9372081013107238862932) (lf 42334217707533) (lf 42334217707533)) (node (lf 16980091067) (lf 115458653880402) (lf 16980091067) (lf 16980091067)) (lf 8523604059) (lf 3227973)) (node (node (lf 954862087250813074) (lf 10805739556) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1026937276964839618) (lf 135251071254566) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132507057823917) (lf 3359103)) (node (node (lf 270367) (lf 141303753916520) (lf 270367) (lf 270367)) (lf 114912858300615) (lf 16712130743) (lf 9297933718055750565916)) (node (node (lf 102266796671122) (lf 9529753614) (lf 102266796671122) (lf 102266796671122)) (lf 16577716423) (lf 2105593) (lf 9150566932148176764958)))) (node (node (node (node (lf 872488965) (lf 9298140892434703007788) (lf 872488965) (lf 872488965)) (node (lf 101717107859607) (lf 9076680867865308987406) (lf 101717107859607) (lf 101717107859607)) (lf 14564368537) (lf 3457297)) (node (node (lf 81605370723245044522893318) (lf 88519813054472) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12819292319) (lf 9076707893861119770646) (lf 12819292319) (lf 12819292319)) (lf 1056849) (lf 3195219)) (node (node (lf 7969822190145161576596) (lf 141300800765978) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 972891882211803272) (lf 129755928952906) (lf 972891882211803272) (lf 972891882211803272)) (lf 1974385) (lf 6862891436130552741904)) (node (node (lf 57727112224777) (lf 107761266884616) (lf 57727112224777) (lf 57727112224777)) (lf 14027448525) (lf 140204713140467) (lf 9371864809538799108124))) (node (node (node (lf 13745036271623) (lf 9371927874227233570870) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416639157) (lf 1098960782383546390) (lf 12416639157) (lf 12416639157)) (lf 138003676356819) (lf 3375389)) (node (node (lf 82209907356971112272592904) (lf 17248124940) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1564849) (lf 15838576666) (lf 1564849) (lf 1564849)) (lf 9445732885817342951584) (lf 3178861)) (node (node (lf 10478164982626875817996) (lf 1157562554328760358) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 59928551710733) (lf 891820485338775620) (lf 59928551710733) (lf 59928551710733)) (lf 2056435) (lf 6862891440528599253016)) (node (node (lf 129754989961356) (lf 9395535884) (lf 129754989961356) (lf 129754989961356)) (lf 8929206032956583854226) (lf 114852675792889672658419772) (lf 9297933719155262193694))) (node (node (node (lf 1812045835) (lf 9372062984415078187066) (lf 1812045835) (lf 1812045835)) (node (lf 4094124085) (lf 16375775348) (lf 4094124085) (lf 4094124085)) (lf 6241755165) (lf 3391797)) (node (node (lf 86321931657363) (lf 945844441963970574) (lf 86321931657363) (lf 86321931657363)) (node (lf 1728707) (lf 15838576676) (lf 1728707) (lf 1728707)) (lf 66528037642313) (lf 3506553)) (node (node (lf 52231030431771) (lf 1157559257807093828) (lf 52231030431771) (lf 52231030431771)) (lf 121509793800333) (lf 9298276040563618513108) (lf 7600770212876601507868)) (node (node (lf 11879702701) (lf 909808498119360526) (lf 11879702701) (lf 11879702701)) (lf 9003002018649834406084) (lf 17114816759) (lf 9297996769550045495326))) (node (node (node (lf 112709673787531) (lf 9372063002007264231514) (lf 112709673787531) (lf 112709673787531)) (node (lf 12684992669) (lf 1107967979624366102) (lf 12684992669) (lf 12684992669)) (lf 1827035) (lf 3162439)) (node (node (lf 30238650343447) (lf 111061480144970) (lf 30238650343447) (lf 30238650343447)) (node (lf 113263121064130) (lf 108864805060676) (lf 113263121064130) (lf 113263121064130)) (lf 139104127590605) (lf 3506559)) (node (node (lf 1319071) (lf 630578721601978376) (lf 1319071) (lf 1319071)) (lf 122609439695047) (lf 1144050661371822262) (lf 6862999529118679597084)) (node (node (lf 133053390700690) (lf 7231871352502177021966) (lf 133053390700690) (lf 133053390700690)) (lf 999917878626533526) (lf 3195139) (lf 9372026940224896368670)))) (node (node (node (node (lf 4630618117) (lf 8043618181331607306286) (lf 4630618117) (lf 4630618117)) (node (lf 12282290327) (lf 9076689875064563744782) (lf 12282290327) (lf 12282290327)) (lf 1794139) (lf 3227927)) (node (node (lf 113811198697611) (lf 1157533965012746248) (lf 113811198697611) (lf 113811198697611)) (node (lf 516157) (lf 1125982378402840598) (lf 516157) (lf 516157)) (lf 1827025) (lf 3342675)) (node (node (lf 50029859676187) (lf 141303753916442) (lf 50029859676187) (lf 50029859676187)) (node (lf 1486237360290619402) (lf 129756465823826) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16175177937) (lf 6862900443329807499280)) (node (node (lf 101166882300070) (lf 135249057988616) (lf 101166882300070) (lf 101166882300070)) (lf 14027432137) (lf 138005018534075) (lf 9150566931048665137180))) (node (node (node (lf 40134926016521) (lf 8043681238323460374586) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416622761) (lf 134150351650842) (lf 12416622761) (lf 12416622761)) (lf 999920078253867210) (lf 3490077)) (node (node (lf 79724190736521) (lf 1098966829160628236) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548465) (lf 1098993765584617498) (lf 1548465) (lf 1548465)) (lf 16443613413) (lf 3441009)) (node (node (lf 103914386137229) (lf 13557309514) (lf 103914386137229) (lf 103914386137229)) (node (lf 100344827939109294114897932) (lf 9224480030123436720196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727597867061) (lf 9371765728147973521432)) (node (node (lf 11879702695) (lf 107761535320076) (lf 11879702695) (lf 11879702695)) (lf 12544200349672429731908) (lf 139105067245805) (lf 6862999530218191224862))) (node (node (node (lf 5033385995) (lf 9371900864724097204300) (lf 5033385995) (lf 5033385995)) (node (lf 4094074909) (lf 945864783331737670) (lf 4094074909) (lf 4094074909)) (lf 16980353243) (lf 3375425)) (node (node (lf 117108525670547) (lf 1062938032275816462) (lf 117108525670547) (lf 117108525670547)) (node (lf 1459212463588810756) (lf 1107996566926999588) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 68727060930637) (lf 3309947)) (node (node (lf 52231030431759) (lf 1157562556476244038) (lf 52231030431759) (lf 52231030431759)) (lf 8117504253868195217548) (lf 9298262528114529304756) (lf 9150296715071022415900)) (node (node (lf 11879686289) (lf 1098959682469265422) (lf 11879686289) (lf 11879686289)) (lf 14564352199) (lf 9445881521099733975230) (lf 8043699237328807100446))) (node (node (node (lf 112710479126669) (lf 9372081032898448162936) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228341791) (lf 115458787917846) (lf 4228341791) (lf 4228341791)) (lf 1827023) (lf 3457353)) (node (node (lf 10671562903) (lf 141303083073644) (lf 10671562903) (lf 10671562903)) (node (lf 57729259986953) (lf 134153572876356) (lf 57729259986953) (lf 57729259986953)) (lf 1135039063399366860) (lf 878304192388087836)) (node (node (lf 29140078370853) (lf 81372987473928) (lf 29140078370853) (lf 29140078370853)) (lf 13893197967) (lf 113643749955258445950812216) (lf 9371765730346996776988)) (node (node (lf 11363716799950966136868) (lf 747675610448707598) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1108007568218308758) (lf 3326211) (lf 9297996775047603634216)))) (node (node (node (node (lf 2617319431) (lf 9371864822732938641460) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651826838) (lf 1098956382189453326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 67626072694859) (lf 3424537)) (node (node (lf 927837191354318991) (lf 725157614727577612) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 499769) (lf 891803990382395418) (lf 499769) (lf 499769)) (lf 1810641) (lf 3318163)) (node (node (lf 32437673615371) (lf 10805379108) (lf 32437673615371) (lf 32437673615371)) (node (lf 981897982156300482) (lf 16375513192) (lf 981897982156300482) (lf 981897982156300482)) (lf 16577896691) (lf 9297933711458680799248)) (node (node (lf 59926403915789) (lf 1107960283043528712) (lf 59926403915789) (lf 59926403915789)) (lf 8855378520966094717072) (lf 1144052860663316666) (lf 9372062967922403770396))) (node (node (node (lf 110512261177481) (lf 8043735281518988918842) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622825) (lf 11141283878) (lf 16711622825) (lf 16711622825)) (lf 1126021967331868874) (lf 3178789)) (node (node (lf 7674638256168252850312) (lf 88520215707662) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2105529) (lf 11140382756) (lf 2105529) (lf 2105529)) (lf 974953) (lf 3539313)) (node (node (lf 990895282853224596) (lf 16375881844) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 121509793849541) (lf 1107994367903989830) (lf 121509793849541) (lf 121509793849541)) (lf 139104664576213) (lf 9372080980121890029592)) (node (node (lf 855780697969049742) (lf 137448349712396) (lf 855780697969049742) (lf 855780697969049742)) (lf 121510330785989) (lf 9445872513900345131196) (lf 9371765731446508404766))) (node (node (node (lf 111060205011083) (lf 9372081008709192351820) (lf 111060205011083) (lf 111060205011083)) (node (lf 8389107741) (lf 111060607369290) (lf 8389107741) (lf 8389107741)) (lf 16980353229) (lf 3506497)) (node (node (lf 117110136316053) (lf 1157562552718147598) (lf 117110136316053) (lf 117110136316053)) (node (lf 125908377247941) (lf 115459861659686) (lf 125908377247941) (lf 125908377247941)) (lf 1639371844329504812) (lf 3441021)) (node (node (lf 999903581619609750) (lf 1157559258209747018) (lf 999903581619609750) (lf 999903581619609750)) (lf 43435743043599) (lf 140204444672243) (lf 8043537106642709839900)) (node (node (lf 12550856885) (lf 9529671694) (lf 12550856885) (lf 12550856885)) (lf 14967005383) (lf 1056889) (lf 8043708244528061857822))) (node (node (node (lf 918820095555379338) (lf 17247830049) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4228243487) (lf 135249997512726) (lf 4228243487) (lf 4228243487)) (lf 17114587295) (lf 3244363)) (node (node (lf 819742003801809042) (lf 137449759211642) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 99135754527527676485861384) (lf 115462009143366) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 17114734799) (lf 1144021519950659638)) (node (node (lf 1368103) (lf 909808497716707336) (lf 1368103) (lf 1368103)) (lf 5436465225) (lf 1153058410315055288) (lf 7822257242551085383708)) (node (node (lf 16443220149) (lf 108861181181966) (lf 16443220149) (lf 16443220149)) (lf 5973286937) (lf 3482023) (lf 9298140890235679752232))))))
set_option maxRecDepth 524288 in
private def p21158 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x178c2f388330bd220c416182bf12b213443f98bcd03352f4630086bd0a212f1e2f185e91062179441a84d70072128416282bb116a01945e34bcd8bc617a441885e71066256426887f3007e1c8c020873717a22f3425082c505762f8c5f28be7100e018c5e34be780720b0c15d81b097cb17942f18835007217a441882c3057622d426c81b1100d2f8e2f185e910620e342f38833080205ac0308bdf816a2e0e30685fd0c3e041a0aac0ed0bca178c41a85d909320b14159845104be1244154815502be1efa4acc0390bc617a441885e5106a12ac2508bdb09b2135c403882917062f7c4ac835b00c201e403d87230eee05b40e6845104be050c30585fb0c6204d25c1c5e30bd220c42f2883509ae20a426c88070072179c41986ff094e0b1416182bf057608b45e8873702262dcc0d880c317052f7e44e85e30bce20cc41683f90bca20d429a85d90af61b242fe860d0bd220c45ed84d710521364403803905860aec5e681b10287018403c872302da050a5edc03912c12f46115822d0fe6010439b4bcd839607343f9803f0e45256601c85e30bd220c42f2883505b615d641484d712c1050e1c680b48073178c2f388330bca20d42ec84a709420aec15984d5179a050c25884b9096e15bc43f896712c615d429a85370ae620b440d83d501b2038406f877703de1cdc228825f0072041c30e85fb0db616cc417c583049900e62f185e5106a179c4198143179a12dc4b18535105a14dc40d84b9094e12841ea80df0e6e12ac16182bf005a00e20a1cbcd09aa178c2f388330bd220c42f288350bb2129c250849909f213dc5e88143090e122c1fc83fd080220b4413873705b60f3c1e8853301ba037c3bb855104be147c2da83f10db604242fd8bd30d6a1c8c0e6851482872f442f485e509ee2f3426a85e30bce20cc41a85d9094e128424c814317b614cc29a8537105a206c1e780df01c20d0439b877702d6114412f8bdf0bf618c436d81310b6610dc4178423084a25625efc5e30bce20cc116816b0bb2129c24c861d0d8e040c2bc80ed0ab60fc25edcbcd09aa178c2f388330bd220c42f288350bb212ac16282c317b61ddc0b4845104be2f642da82a3045608b436d86e30fe61cdc2fd86010d6a18dc28a813507120e3403088270e4601040604bdb828617a42f284f709f22f3426a85e30bce20cc41885d917b615ec36386c90d9e17ec2fe86010db61adc3118bdf0e6e05ac083802d17a61c8c5f0c1cd071a14525efc5e50bc620d42ec80dd01b620b440d844917bb09642da4bdb845a089c39b80db1035050e5e885e90bca13dc27c85e309420b1415d8bdb17ba1ddc03d814297bb2f3426a85e30bce20cc2f488310bca20d42ec84a7058a0afc228825f0b6a2f6436d82a3045608b42fd87f30e6e1ad4089851500820e244134bdb8bc6179c41985e5106a129c25085330a6a0f4c4164bd984be11442bd85b517af1b1c5eac6dd0db52f4e25582c5058601e4060469f8c8219ae34f866a97a3178c37f853109692f3e3018624979b178c2f388330bd2132c41848fd91fa15c447a4bcb905611ac3df4039861e066c41380390fe52f2625082c5057605025e3c1410eed2f1602a8312978717a42f284f697830ea4349c0050d261acc2f94bbf88b205023b3cbbf04aa09443b34bbf8ec609743c34bad872e2eb25cacb9502692ef62f1850897770acc24c8160977306040df4bb783a206040cc4bb584ca2ece0b8813e9763148425a4baf85da0df25d6c2db06152e76164839108e22e9c5ce84af0632102c1734b898bd22e225d5c49909360b1a5d4c2db08b60d5a28ec5e90a392e9e229845505cd2e9623b83ee974719641544b9d87222e742574ba183a2066a5cfc2c905c91b9e37382a882bb05bc0ae4b9d86060df25cdc52b03d92e6630186ac972f17f43644b95892218c436e86a28c8f1b743234b938dba1a62354c6010d5212425c8c49506f91a1e35586868dcf195c36ac6e90dcd189e31386158daa1852327c6dd0c9d2e3e208857e8c531b143144b8d87f20eea5c5c24b0a5e084c0f44b89873614725c3c24b042614bc0f741d583aa09a40d3465182e62dcc25382c683ef04d40fb86330d9619425c2c52709692e0e03a800c970312dc25a410d82e604325bfc40916e52df616d830e96f711d421b4b7988be17125bbc5d30a1124a64938929058d1abe16486ae8cff19fc30a4ad595ae12fc56a440f881e2dca475c8e911d60b1a5bac4b909692dce0b981108daf0c54316c6430d21163600181270b1a18b434f86d696e3097c5b44b6f8d8a181a5b6c52f09692dae2e785068b9b176c2e64b698bba114415481350cb22d9e36e863096cb178428982a90d721aec32e44e189c219f2357c3c5075d17d600181270c5617d434083168d1314ac25a45ed8dd21a22270c5ed0d5e138230cc6b30c312d8e2508499019a10e204bc17f0bd217942f184a109320b0c159852f0b32141c28481bf012e0ddc21b8b61859e1a3e066800c8be317c4002467f8daa1a3a321c6c50cfd17e62fc864296bf199434646958d3e1a525aec6b30d2518fe369863e878f179c2f283c70a9d2d6e18a80050cfe2d6636285f096af00640bc4b5396a60b525aac32b06292d4e33e86658da6199204ec059016e02725a8c0cd03dd2d3e0bd80050c7e1b4c2f54b4d80b200325a5c181032d) (ReplayFast.packedGroup 6 0x1ca43ce87ef0112045c460483189aa0d6a416c6ab0c4520ae2f485e30a0d20a607c8b728d3f097c09a42f78a6e2f720aac69f02aa252417b894a8ff717a42f284b709f1134e2f485e30ff6133c26947fb8bd2178c3fd88528d33134434c48278282039240fc4910c1f187c36586a48bff17fc307481b894e126406380c307dd1cde16484b905cd1c9e08386ff0269135e39b851509ae24f234fc15505f21a7a06bc5e90bca178c06b872710e9202e2f385e50a4a08042a8480781821ca226bc5e50bc6201c26b84db0ab22052403c5e90bca178c43a855901ad134e26988028ff713443fd47fd8bce179406e80db02851e3e2f285e30bce21dc2f488750956129c1878855099e00d444e472789b6205206bc5e90bc6035a34fc2f512a9035e26b84dd102103562f385e501ae03540a146138d3e05ea301c6030c251c8e0c5892a8d3300cc44e4685828a235228ac6990ab21a642f185e710ba179442f85e910b6128416282c3057e0aec40584d912c2133c26888510ffa066c016803f0e4e14543c781410bd2178c42d8727071a1a642f2885f10161364440825d038e176403080810e4602d402d860b0d0a17ec36d85ae8fe7134449d47dd8bce179425384a10aa2050c29183d083ef05a40fb47bf89560b14161803f01811a6634c87778bca17a439dc57509f51c1e16a81798d3e05e234cc5e90bc6179c42e885b00c21a6401687230e0e207c113873712c6220c26784d110a21ff401f80410e4e1cec0e6838d08022f7a383c7070e6f12dc5e1470780c217942f484fb0d3200b439185e30e0e179c42e885f10b60b1415f82bb12c6220c10184cf09a2031442887fd007e010400687270e76016403881cd045a2eec48a88db0f1e2dc40a587dc8e47179c2f1885d0bca217c15f82bb0a6614dc29a881f10ae080c07080df0f1e1cec0b4845104be04d4200822d020e1bfe31886dd0c391a662f385e310ba179442f86ff0a6e1a6440f46ff8bca17a42f385e310ba216c16182bf03361ff42688963096e13da35bc5ff0d711a662f285e909f601842f187070bce217442f82bf057614cc29a820310ae036407080df0f1e1cec0b4845104be04d4200822d0c6217ec30e8107179a1ff4019872700da0032342c5830bc6179442f84a109320aec159824d087620ec2c488588aeb0b0c15d81a68ab30b0c15d81a88a2b04a40ce84d900c6020c45a43378bce178c2b74155912e2254179889c828715642588552812714ac2b740398bc617a44188093104e0e242f38833099e179441a8143100e13642ec81c70a2a1ae42ff86a70cba1adc2fe861f0d0a00e44b4853710361a6439b822d02d60cdc1fe82bf0576080c070810302aa1dda0a1c5e30bd220c42f388330126209c26780390bca20d42ba85e30bce20cc34c8737045a05ac049882707fa17a441883890dfe2f9c03d80790eee1c8c0e681430c1a183c2fe85ff0c3e1974353815502091bfe2f186990e6e024c413802d006a2f4c3914699866e178c2f3883300720b0c15d86990f7e1fcc06f80dd10361ddc11386ff03611fce34288fb0f7f1a1419b85e30bce20cc2f28835057e0aec29b881b01be080a34cc5e30bd220c42f388330126209c26780390bca1a6441a46ff80c2178c2f488310bce20cc0498827099e0ff42f288350bb22f645f284d70e4601e441446858a660cdc2f185e91062179c4198093104e133c1fe80390bca20d425584a112c2136426b880710521a141ad806100f201ec391877717ca08b411387371036037c47a4685866e0f342f185e91062179c4198093104e133c47a43378bc617a441885e71066024c41384cf0bca20d437f882d0a6a1a1419b4699900e13644b0468585ca12ec4b143378bc620b425084ab0072178c2f288350bd220c40498827066e20a41ad806106aa016c2f38833099e1bfc25382c5057e258426c880700f201ec391877717d208b411387371036003406880c9021d0cde26b82d31299024e01c85e30bce20cc2f488310bca20d437f84ab094e256401686991052135c049882d0a6a25a418784bb05cd024e2558959005a129c1868be305a200e42f185e91062179441a86991052135c4408385089a256401685e71066176416182bf12c213443f98199030e20ac03087bf066e2fac34285fb0d461ad424880930e46073428840938bc612ac16282c3017e02540498bca9057178c34c882912b200b425582c5058603045e387228f7f178c2f488310bca20d434c882909ae2564016803909560b141618059177602fc46c87bf0e460224176882a97c7256401684a709560c3a34cc959005a12ac2538b7d0d312f6e063800c8d33178c2f488310bce20cc5f187f309a208ac4ac802d0072179441a86ff0bb212ac25384a1058a0afc416853507f211242bd86c70bf61a645ed84d9100e2f4c39180330e6e044c5b980c307760b441aa8bed06b52f6e2f185e7106617a44188be30fe613445ed4bef80260b525f6c05b00192fae4ac802d0bc6179c41986ff094e0b1415f84010e6e044c069800c97cb17942f1883504be11442f48831071a07340b685e7106617641628be497d317942f1883504be11442f48831071a07340b685e710661764162853507f22f962bd86c70d9217ec2fe86310c1a1a9409980b1092205340428bbb0f7d2f8e4ac802d179b0b0c15f819a92b3)) (q (ReplayFast.packedGroup 6 0x1ca405380a8827f01ac2f485e30e12129c16282bf021e241c26b83cd027d07de25382c5057e03d4069810e814f17a42f184a7057e0a6c0e480a71006056c02087ef01ee2dca054c5e30bd2179c43980af07fa214c241861d00da1cf411386590c76179443a825f02d201ac2ec88a501ee03e43f7803904f60aa40ad81c90152200c020888882af069c40840d5807600f426940af8bc6179c2f48873044e179443a85370bb21b1c2bb857b0c3a01b439e81f1094e0b1415f80af01aa043c47d80f50bca179c0a182c5057e129c089802d0ab619cc2f185e90e1221cc24c800d02ae0b4425d83c303ee0b6c42984d300761ca41c582fb05d20fb20fbc5e30bd21c2428a82e300ca00f4394415780d61f7441984b70a2a156406b88f681ab02bc2f285e30bd221d42f388730a6e07c4035870901aa241c0a184d7079a034c09fc833001903562f185e70bd221cc0f8812900d612ac16282c3057e042406180c10e52019428a80d50336134a06ac4ab094e0c3c16d80e8815f178c2f385e910e6089c2f288750a6e097c228806b05860afc45188a503ee0424444819b031e200a036c22702d21004081406b8bca178c2f488750bce21cc03080af0e7a05ac200822d00da154425082c5057604fc03685e50bc617a443a85e710e601ac41085370e12055c00680c301aa241a0abc5e50bc617a443a85e710e601ac410853700e201cc40884fb0a2a135c0ab406d8bd2178c05786050fde03b42f288750bce21cc03588210a6e01b438484a70942126416282bb01260fc40668531001a016402d860d0f3a01c409f8073102213ec06781570a29183609480e311ca051445e406b8bc617a403685e710e602bc39e822d080201842f288750e12128416282bb00d6024c306800d00b21ba409f879d08a2097c364460d8192033432940e191fa23ea049c5e70bc60864049406b8bc6179c2f48873015e1cf4116840102d601842f288750e120314070800d00b21ba4083861d0c3e17ec2fe86310c1a1a7c3ce807100d601cc40887290a2a07141c380b48dd317a42f184ab058a0b0c15f802d033602fc40180330e511b260b5872681c317942f185e910ea1144224879d01c2219232dc02d0335194e253849907e119462f385e50786148c2a746458552041432d86398d96187a302c3ad0bc617a438480fb81f600322a8c79d08a21a7c37f8102878f196c15440fb89320b1415980fb02bd0eb616280591775078625082c5057604fa036c5e30bd20784384806d01920032036c5e90bca178c16282c30566016430281bf177620643f780870e5201bc036851509f6035c49e41e18bc617a4057873d12060f1c3028709001a03142f288750bce21cc0f088210a6e23ec05789030bc617a439e83c70c0a1c2400680c503c2179c2f284a70942050c31c855109760eb41e84639894e126428f852307e107862f485e309320b1415981e10072057c07787ee8c5f0afc15d80c5040518162f285e30bd221d4250849905760acc02c805b118a025c126843b11be212c2c4886a878f240c2f185e909320b14159808502c61fbc0a2890a866f17a45de41c382d62f7a099c61f0d96183206ec16b0d921b3c2fe86010c1a196c31180b10552054408140cf8956128426b83c7096e12ec1aa40af80c202bc07a80ed0bd2178c38482c5001a037402c805b019e2eec3ce87ef026605662f285e30bd221d42f388730a6a14dc43280df1041037605780ed00c217a42f18709058a003402c805b019e2eec3ce87ef01ba04ce41d85e50bc617a443a825f08a205a42ec84a1093209ec0e181330c5e18dc30286010c721b8c0ac85b108d2160c21d886a838709ec2f185e70bd221cc11185e510ea097c22885d90942126408b886b0876160c04b85b104121b640c8c6e90ca503762f185e90bca21d42f38873094e1284299853510ca0f4c2f185e9058a2eec3f784ab09320eac1f1886b06fa045c43088c1121e0d7c48640af85860afc15d82b3015e1942067c5e50bc617a443a85e710e6128416282bb00e601c409f851509f6135c40880dd09ba219429a8968815f01842f485e30e1202bc00682c5057e129c08785e50bc617a443a85e710e6176425084990566031c06980d1019e057c432882102861e743f784490a6a0964441869f122a18dc08b860110d61b8c0bbc4390b0616c2057c2c5057e129c08785e50bc617a443a85e710e61264159805902c61fbc057879d01ba1ff4039807110ca145427d88110a6a055e26e8968815f059c02c802d00c217942f185e910ea179c43985d905860acc228825f0d3e18c42fd86450cb202bc4088157100608ac0e182a904fe09ec13b88190072212c0df817f03be06440bb882082af178c2f385e910e6010401d88530e5207140ab40af8bca178c2f4887508a2059c030869f0c6e180437186310bf619cc305825f00b6016401685e710e61764255849905860aec159806d00ea1ca428a8387016a02bc0e081c9011220644018861037e01041be818110a60ba40d483fd05fa13545e18b950b6a12c40a68571066e245a0abc5e90bc6179443a8451071617641fe81690d46124432c860b04be129c15f80b5016200b401a81570e7a0aa45b98223107703e401c48358336182c01680b4906717a42f184ab09420b1416182bb06ae0c7402e831b10d602f40a08bbb10c2) (q (ReplayFast.packedGroup 6 0x1d4030812e82631aac35e8512825f00e41c681cd02da17942f185e710ee1c2c16284a109320b0c15f82b3001a031c061843702be21c43f88447022e04bc489863109a21b7441a880480d7135c035806105be016c039806f026224ec2f285e30bce21dc26b80390956128416182bf09a2133c402885503360c143fd8354826314cc01c85e70bc6176416182bf05f61e7c3b48713038e097426c816d071a04c436d85fb0c161ad405a8be1005a13440cd876085f7135c29980390bce178c2ec84ab094205a4228825f026a05dc31984d509b217f41aa88130d360b441e68b8d10190b7e1658223818a00320bbc4510d3e05dc2da406d8bd21794036851483ef0b2c18282e283cb12ec32841778dc60566355863682af147c25a40cf860a0122035c2bb056601ac12682cb0a42135c067813f895612843fd84b509760d6a067c5210596033c25a40fb897612d206ac0d50f361e24091875a81ab03543e88117108d033e16182bb096e06c2035c0cf00d60b2c2f285e30a4a166c5b1800c819f128415d82c5028201ac16585e3027e242c06788470f12045c07d87d0819f0aec25082c5028201ac16585e3019e1e6c07d80d4819f17942f1811d019e1e8209fc5e50bc614842ce40d785b60d6a067c589128d01ae16182bb034e01aa060c5e50bc6128424c843b086e14b42cd406b8182017425082bb058a050425587fb06b201ac048882a8183128415d82c5028212ac16180bd019e017c060806b8bd2179428a84fb01ae01aa098c5e50bc61e842ec84a1093216d42d784450b0610ec3cd40f78072179c2f1884f09a21fe206ac11d022a1faa067c5e90bca0b0c15d805f035a12dc27b80c1863620aa035c5e305860aec45a81ad00d61c4c034872080d701940338768807317a42f184a1058a0aec035803902821e72054c305008901b627d80d7116900e62f185e901522194485803900da03b403585e90bc612ac25384a109320b1415f82b302be1fbc08a8117109621ac21d84370b2e035439e810f02b2033c1e288b9129e257c1ab832d0a2902a601c806d01da17942f185e910ea097c22885e710e617642508499058a0acc29a83f90152057c3f7811710d610ec21b8583074216c436f85fd018102a62f185e70bd221cc1fc85e510ea14d401c825f08a205a403585d90956128409886330c6e17f4300869b0dc60eec2da82d106ae145426b83331171029e04488d8807301b4076806b0bd2178c24c82c50566057c3f7803910d6045c23488a9014e1cf42f185e70bd221cc11684010bca21d412f845102d201ac2ec84ab058a0b0c09886310bf618743518107092200b40558806814f178c2f482b3093201b407682c502be1fbc08b85e510ea097c228816900d6176425584a709420afc08781590262245431b84d70c021b8c2da84d506b612ec405403980da03b42f285e30bd221d412f845102d201ac2ec84ab094e128416282bf014e00e439e810f02b204c448a863709ae180437185b5015220c201cc0a70bc617a4159849900da03b4162815f0fde179443a85e710e6129c25080ef007204fc07b8865075610e41f8856b0b3503de2f385e5076203da09fc5e30bd2179c43980a70bca21d406a886501ef14d448a88e50402050a060c69b0771029e2f485e3014e2194159849900da03b4162815f0fde04544258149057620bc06040a78bc617a4159849900da03b4162815f0fde045442584a7057e035439e810f0bc617a4159849900da03b4162815f0fde045442580d50e7a05140ac80a700ba0c7426b88da814f029c2f185e90e12003206ac5e30bd20acc24c806d01da0b140af87ef0bca21d42f388730bb2129c2508401045a03bc01c83ab07e210e42ad858301aa14dc0ef882081ab097c22885b117ae15da053c5e30bd20acc24c806d01da0b140af87ef022a029c42540c18bca178c2f4887504be11440b4806b0bce21cc2ec84ab058a0b0c29a83f90b621b6c36f86e30bf617f4300861d0d461a6c31b849107761a7c1988515063221841c1837f0e52214c06087bf007a00b4401873d0456041a053c0ed0bd2178c25382c5057e07940628039021e029a054c25f08a2176425084990a6612ec3288176814f03bc39e406d8bc617a403582c30576055c2f285e30bd221d4228816900da17ec31885d90bce21cc36d80d509aa0bdc410825f0b6a14cc34f853510ca18bc054806b0e1212ac16282c3033a018c39480bd001a029c16f883281ab01ac457893d0bc617a403582bb058606c4408819f123502a603585e90bc60b0c15d8515015206c440880d700d222d2054c5e50bd201ac39d40a78bca17a403584ab0942017427c835880db178c2f4816900d6179c43984ab058a0b0c30e806d0e7a10041168105005a03043948033015101b62f185e900da208425382c5057e029c08781590402241a057c10911e9029e2f185e90cb2179443a825f02d201ac2f388730bb212ac16282c301ee03e43f78039044609ec15480a70212030439481c901532f3440140a78bc617a403688210bce21cc25382c5057e044c053872901aa23d2053c06b0bd2178c0e481c510060754408406d8cb218ec30e85e50bc617a443a825f02d201ac2f388730bb212ac16282c30a6e089c036873d015e120c1fc83fd10ca214c0fb813f01ee03e43f7803904f60aa40ad8085017a) (ReplayFast.packedGroup 6 0x164385806b001900f625084ab007a01b41ab803700ba17942f1870b001a031403540798a4e166a035c5e50bc601ac253803d09420f5443388fb11da0ecc06688f080db17942f182c509420b0c15d885f0eee06b440a806d00d201e201ec037010a17942f185e710ee00e425584a7007a02fc43383f9015e133c2688855100a0c3401f8041005a072c395873f02da0e34059822d170502be057803d0bca178c38580dd11e902fe01e80bf01a202bc2f285e30e160032068c81b11e902fe01e8037010a17942f185e710ee00e425584a7099e134442a8805061a0b6c01f802d0396010442f872b0e7e0e14053c16d014d02be01e8037010a17942f185e710ee00e416284ab094e128415d805902821e840b4893b099e134442a8805061a00fc01681cb00821cac39f838d014f08b42008b83016501ee17082e509720d6201ec03d007217942f185e701b221da01ec3050bca178c2f3887700720b0c15f819b0fe6201201bc5e50bc6179c43b803905860afc0538037007a235426784d110aa2014182819a807b00dc053806b0bca178c2f38877007a0f840f0407782f20b5a01ec037119201ac46d85e50bc6129c250815511a100de2f285e30bce21dc01c82c3057e00dc47a84d1100a01dc0cb4037806e17942f185e710ee00e403d84d1100a00e416182bf0336029c18285e30bca00fc39581cb007a00b42f3887700821cfc200822d038602bc2ec816d020e2f44311407b806e17942f182c5094e0b0c15f8921017e1cfc068889d0222066c03d8723100902fe2f285e30bce21dc20080be80f701ac4b185e50bc6179c43b82c3057e024c10b8967030a15cc0cd80bf00f503462f285e3058a1264159810902c6241416f87f0817f02fc016803d01a102fe2f285e30bce21dc01c82c509560b0c15f80bf033604fa068c5e50bc6179c43b822d10fe00e42ec889d020e072c0988622806f029c17485e50bc6179c43b803910aa0e2426783fd006e0bf433b86bb0c4221fc068873f045a041a068c5e30bca034441180390bce21dc42a84cf006e23d443f889d07120ff405382e905fa19d436586a50bb20b1424c82b30212037c06d8163120a219c3d087f102a6112c24840d1806e00e42f285e30bce21dc42a84cf113a23d443f806b12c624841c483fd014e0ba417e86770d76188433c86ab0cbe1c2c2ec82c50956126416182b3044e14e40f9810710ce1cfc0698109001a058c482812f0fe2054405e82a9039a1caa01bc5e50bc6215416284ab05860afc01680bf0e5600dc06841e191b623542b888dc82ab0f3c1d98866815f01842f285e30956128426a8bc906b61e84032885e814f12ac05784a7061a029c2f185e509560b0c16280af017e1cac2f388770072215426788d5113a029445940a7814e12ac16182c5015e02fc2f285e3094e08ac0f0830b02aa2152115c5e3095617a424c837d0a0d07861a180e180b601fa053c5e50bc61c2c07081e10fe2029c00641e1858a2eea070c0e103c200e42f285e30bce21dc42a84cf01860bea053c5e30bca12ac16182c5015e02fc39580390bd2126402d807100e60df440a84fb10be218c26d80a681c312ac05784a7061902be2f285e30bce21dc01c802d015e133c2688855100a072c020803f0e7e1cac1168401071a070c03080390bc617942f38877015e133c42a84d1100a00fc39580410956129c184806b058a128416182bf0576065c03b80e1045618bc413422b979203aa070c0610bca178c16284a105760b6c42f806500f305043d0407780d617942f185e710ee024c070403d805a17942f185e710ee00e416284ab0586122c244838d070a1cac42f80bd007e00f403c807700c2201439f88150f4208ac12d86c8815f0bfc0e580390bca178c2ec82c50956129c24c82c3061202bc289838d07020e14395886310be02f41a1837c815f00b42f285e30d721aec18c873f015e0bea18cc6210d9a21fc2f285e30bce21dc2ec84a7093208b42008579020a156c07683f4839700e42f285e303960734402803f0e550bfe2f285e305f60bfc057873e85ff17942f185e710ee1764116885507fa00b417d80ed02d6041401c83890c4a198c35682c509320acc17f8491063205843f8431991aa053448942ff807217942f18855071200b42f3887707fa03b40b5822d020a1894331867b05fe0b442ec86230d561b3c2bd810100d61c2c16284ab094e128416183b510ce0f540618045001a02f4037805b10be0ca44ae42fb8bca178c24c82b3058a058c3f888d5120a0b7e0a2891284bb1af40f2c6ab0c21071e0e6838d016104fe3958699100904be2f285e3075a01643f88685122503460cd880480f7010439f406b8bce179403585e310ee00e426588f480d717942f1870b0956128426b807b00d6034425884bb096e04fc1aa805b01bb206c00640d18bca178c03d80d100d6179c43b80390956129c18480d990aa133c49d40d180f601ac2f285e7094e12640f283cd0a9e147c1f6407b8aea135c29985e50bc6179c43b870b00720b1424c82b300c201d403c807b0e561e840e6838d025e0d0c00680c70186057c3f886530a3e0364433855307f2034439f822d0f1e00b40e140d98186031c329855b00720e340e685e50bc6179c43b85d901b2034c411873f044e095c20080dd0aed04be2f185e509ae01e4395807b0f42)))) (q (q (ReplayFast.packedGroup 6 0x8aa376c3a50dd32d7c16b46e780ba0dcc17f439397120e4c28e46dd86ee0bfa10ec21d030d1b6e119818485e70bcc16a46d387661ac22cac4730b2a0782366c59f0b46148416246cb8a0e1b1628686c183a6147235dc2ef01a711bc069447b88f6058235cc6570a29044e0dd8186807700ec08946518ade101c115462d847e066a2b0c41f0ac1034e20280d28ac30c5c31683a8846b08d4328822b0ac22e02108c211058d1ad63218bc48d670cfc18184ae8b6705bc0b985b28d630b645af83a68d5f19941fe46ad82e205cc06280e48d5711ec0ae46a788660b7a352c52f03d901de00c80768d4714bc0f5426f80b202dc0a8807f04de2eca04ac507012a1422306c5670c191a8620382268d3f08fc11546478c8e0682148c47905211a6e04f80fd88f603f4147815e85230a442b681e08d33105412081128d17105411545418a8212d2342c4330a5a0b7c00382fc8cf7115422d82fc8cf3127409c83c101d2039411c8b728c7b016c1a382fe806f00dc31e45fd806e17f230fc0370c3d10be01b842e81a700dc0694677806e2e72257c037095d0b1e01b82c681eb03d401e46758bf22d5a339c5e50fd1198e08b87868c27006430982d68cc30a0c29f465f8daa14fa32cc78d0fae045441c46278e861eac08e87a48bd302dc02245e78a5e025a2f2c845022a1e622f1c0c70d5d16ce10b80fe89bf10841d344ab8c86126602b831687fb006416a433787fa137a161c1450046014c093862701e50afe2c287d08577014c2fb42b380b60d0c17f4131835201f2060c0570b65025e16584b48127156c2a5407980320b6201bc037127500e600c8706806f197c15d82b3006e093416182bf05760acc0498097125100de32f8037012600e201bc82b0cbe01e406080370cb20cdc255849905860afc1be812f8376065a060c093125e00e409840378cb2030401b40f780322d4a01bc12f006d00e619b85e90bc60b0c15981bf06f6141a01bc0f7006e00e2097c5e90bce179409780370b0a212442684d10fed04be2f2812f0cc213443ff85870fe919862f385e510da161c421465f897e250a32ec66505ad195632a84d28cb3196449a84c1127519662f485e306e2141a1d1c3b30745195e5ea83888cab1adc376465380b60d2417f4651846a089a09ec13d028209ac073416185260582020c041047a044a325cbd5174518f613481cf058d18ee0dc8b768c6f0e6428e463188120fb21c9c39305dd18be373853e8b6b0be42da462b8c860c52312c013130d0c4e2f885f70c860c4a311c979002628ea30fc52d05fa0f5c217461186d61722307c26d0589183611a81f28c0f03340f645eb8bd60bba29dc5a50a75181603f81cf04de06a22e2c5c505b1180606383c105f917f629680c7078a0bf417083d7060210ba2bfc2d5062715fc189442f885210bc25745fb8cca0b522fbc5c505a917ce18b85ef8c5a0e9a2f5c37907e116c621085b08bb31a4c1d24207840e00a407945d7860a2e7a2e5c22d02c5172618082ee8943128415445c7803200444c545c58cca00122e1c58f096917062e885068b7f0d3c17345b586562fba2d9c42105de0d742d8c3170c5a15ca2d7c201097916b618282e08b3b1a441ae8643062d165e0dd81828b030dec17741b38366061a2bfc2f10afb0d74177457b842e061a2bcc52f0192085c0f740fb8592148407d457787660e922bac10901c915ce21083a88ad7134c2acc6b7075d05ae22a843882d305a45ca40dd8716037203dc2c900f501ae0b5806a82ef05a40bb455382d22da206fc3fb01bd02be2ee80ae85ef177c17b45518bbe15ea09ac1690269152e2ed85c88a7f176c2e545398bb6171a29bc5df0aed05b62ee85ae816b05b405a40b182da02c2083c16b020d040e0b58102820b05ac08245158bba16c2289c5dd0b6914462ee85ac89af17742d944d38bc21442253c6630c951286355863c86ff19541bf44918d761a2a245c6b30c550ff636286b087f31b4c36043b58d5a12421d7c6a709210eb6352849087131a8c24843858d421242154c65f05510e0632e82a8800b17ac002437f8bee00121acc5ef0009059e1648b4c816705b4059415b82ce056a198c5e7171d00f60b9803c838f05b40e343298bc22f82192c2c9174d0c8e2058bac864305c45df431f872e2ea218cc5e516f102ee0ba80ba85c70b2417140bd82ea02f209ec171027905060b8814085ff0b34190415f82de057a170c2c905c10b9e16482e685df0b2c17742fd859e0eba17dc2cd063d0b961668324822705cc089410f82e6043a16fc2cd06450b162f285c48457179c2c042278bce15fa0f9c5e70af905860b7816083c3178c2eb41cb8bca170a0d6c5e50b8105e62f285be82c70aa42488b990cc1055632b82a882a70aa4331866082a3016405b8080811f014c047413f8be60012098c4c912ad01e62f285e300f100e62f385e3007221bc2688800825f17a42f2803910d2161c42040378b16162401b41118112022c3d9408f828a008c047800516b2181a06fc1690452041a06ec035038a018c0e140db8a7e152c25a40d988f20fb2069c39708aa12ba068c5e10a2502fe2f2823b0a8a15f2057c25f0b6502160b68065089e04d2036c16904b6018c09a406b845a1004248860f020500f6204810e806f00f4035803700b217942f1870b044501ae2f285e3006e) (ReplayFast.packedGroup 6 0x5c437f8537022a094c38d809f0906123424383fb08021f8c3f381190362035425086f1076e054a378c4a902de08a411287a30f72152434f44a189520af40b786f10dca152c2ad81f30a66150c3cb41b189520af42b18226823305bc0b8827304f21ef42b280d4813f05bc29b811502ea1c6c12986ff02e204643d18033039208a43ad80d5013e1f941c681c302de05c415c82c100c2018c0d88626813f05d40b7871b02ca13fc28087df013e1ecc1c1811104ea21ec250475b8dfe08a40ba816f022a1c6c12981650bb609e43ad411982de14dc08a86ff0232088411687bd0fce204e2b3880c90231514162480d89520af4113456589520af42b28226823314dc08a816f023209d413987b30f7a202e0c082bd0582065a08cc537022a05d40b7871b02320ede0e683b68f2f14543f4411982ca14dc08a879704a60f1c31c86ff0232041a401c107010a0eec01780310bed136626c81a90c4d1e6601a81068f2f05bc2f083b78cc61f9208cc16f0a6e045425682c10232178428e87e4823314dc0b781150dfe05d438d802f023200c41bf8697006a1f4c0168253095205940b884ad02a60aa434e8159010a19641db8b7d0fc50ede25684a3089604d4030835b05a20ea41db45378dfe0af40ba816f02ca05c415c84a3058205cc3a9871104ee14dc3cc82c50f2e15142a1877101d61e4c127822507f621f43ad875f0cc61e540e683c70c72196e32d81068eb700cc0e4875b020d1e5e25182b902e214dc3cc81cb058a14840b7875304ee1be437f84ad05821e5c28e87951006093c3b8854d0969200e0b881750e220734200822d0bbe14cc0b281530da2132c2a845cd805a0c3229cc55d0a9514de0b781710ea609dc37f82550a6e1e5c116817102ea1c440b284ad058214743ca81cd071a2d940b882c1095a147426587948a6f09542ee816f02e21d4c13b81750e221bfc14e84a9057a059425682c10a6e035428e822704561e542ad8533039a14e437586f117aa054c28a822508921dc42d5c5490f2514de2d284a909360af4158856303c207cc29085a0853b126c15885830b9a07842b1829c883b05bc0b8841c853b173425182b90b06072c0b7817110060a7420ec123023a16243ac429d8b06126c15881e10ab605d40b88785053a107439981170e1e0e341c1878309fe1df220ec72f080208b425182b90b06072c11f85dd083a10640ba816502e212b416086a90d9e147429b85ab02c6201408b870f039a1e0a402c17502de1c5c0e687ca853b128c15c8583039608fc397849b056207842ad880505391e160b781710f9a045c3c2423f82de05c411f480582ea05c4399811704fe1c3c3b5838d0a021e0a399c17502de1c5c1c683830f9613fc3e2472f82de05c40b9872f022e1cca14ec29b05320a7420e841902de05940b884ad0582100435486cf0d7a147429b85a709a61f2c08b87829007160c24d82b10b9a07842ad84a30572072c0ba816f02ca12b416081730a3a201c40287c90e4a211439c88431082177412f822d080207341c68803179e054c0a38102900b05d40b78165048a091c37f81150fce1fa438d88050fc9201e0ba816502e205cc3c087990f2e1c443988795048a091c402c5dd045a10040e6838d02a6200e36886bf0a6e169c26947ff8f2e04543f34735822a11443f446ff82de05c40b98735022a1cc22e6c4a30572160c0e5817502de05c425682c101aa18b413687250b9a073440045cd82e21e0425182b90b06072c422845104be05bc3e4846d0506176c0b284ad05821bfc0a986f10b9a156c3ff88018a3a21023ffc16502e61ce40ba872509520af41c681630802089c42146ff82e61ce425482bd044208b441288430ace089a331c4ad05821472250c0b30bfe0e020adc0ef044212840ad462d82de05c42c585870ce509b60b781710b0a08fe33187ce81eb086429585cf0ade09b420386ff171607ac00580cd018a03240c38185096a06dc11f82c7175603d43ff817507de12dc3168393008a0bb428346ff8a5608642e7826d0ade08ec40086ff0b32092c23787ff0a8e12d416682cf086e061c25181b7058d20062e782190a5615bc2a287ff84321ca629585cf0ca11bfe10c852b0ade101c0f48b510b36168c2bc85450dfe1fca136c2490e5209b40f447fd86860acc16f86e70cee0b8a3fdc22f043d1fe622d8403095d04c616082b902e205d409847f785de1bb617886ec851f0314064847d02be0aac156828f0512080c0f444ab89561a423f9c46f07dd1fc611d854904551fbe029837e8b63015c2d847dd8a3e2e023e8c5270b45197632e82ea8f7f14842db85a0862f1a0c18b47ab876203a23d2c92d098625923d0c4c111611e7e0ba817300890e8e1d986e907451e7600186d28f3705d40b7809a8f1f05d40b7837301351e260c480428eef062c01c476992660bd4449476182061d6e31c83c68e7f0af415c82c1056223aa39ec2b90562093239dc25f0a291cae15e82c1033519be29281ea8cbb197433747298a5e09242cd4237846e08bc0c24727896209a413684fc835f108c1d441ab83560adc0d746b5804e0d7c35a85f0873b01240218405073a12ba1fbc1cd071a0342099c22d0802041409980b287e70fdc24a83f28e4712b425483088e4308c45db4713845a14da385c423074d1c2621e870787be10ea37fc56f07b6)) (q (ReplayFast.packedGroup 6 0x13ac29f438989360ac40ab81e0865313a413641cb871a156419440ab92121504397809f0f7e14cc26a817502de05940b881730dee1c3c3a5851508d203542ed85110a861514075877f0ede11041fd822511fe109421188ef0772072c34e8b9311422f3c1c480ab020d14460b781710e960a0c234823f04da11142a985108a83027c3df8533121213540b78171023a048c37a851501aa162c23382790a821d6412a816d0aa7197c36c454182e605c42a1854501d623fa0fac16f02e2242404f87bf0df2145406a875304ee1bfc2998165048a18b42a28771044a2e8c32781f48a7f05bc0b88795022a1f9229bc1571019145624d82b10fba078226cc90909b2210a277c90902de05c433944d982de05c43ff44d1921205bc0b888250f76045c3b944cf8b9e168a1fbc4ef0b850afe0e684d2853b07341c6856a84fb10042e54259859e12d20e5c05b06920b7a04fc09f121106d644782f91221035e06b85890b0e1faa06bc2bf0f91034602c879a813f12a415e817502de05940b882b9094605cc14e809f01a2048c08e872d0e1a198c3aa85e1071a035c0da80d50d7209e40e5853f0eb21bac36a844504aa2f541c28515080214cc1158756836b035c0b8809f01a2048c0ba816f023a1c343318755071a178437a81650572128c0da825907ee1af4354844508821d64330875084b3027c0688123023a06d406b817102ea05bc38686630eaa0e340e685e102e61cb414e84a9057a059415c84a3058209642e781cb0eb2111412a83890d522f5428a853304561d5c11684d105521d0413987490432065a12cc17102de12a415e822709961d5a0dac17102de05cc396840103621d5a06bc171013e034408e812302de1bd415c84a301ae095412787590e8e0b142a6854081af034404f8123023a05bc0b8846701aa11943a785050e8a09d40b9872d03621d5c11681750e1a198c3aa838d039a05942658b6481a305d40b784ad058206d438b86cd0cc6027c39780d70f0a10040b2816f02e206d43a5844704b2034406a84670d521af40ba87170f960fdc0b781b5013e035c3c284cb0f95034625682c10a3a05bc0da8259013e1cbc06b8785080205c43a5844702ca09f435486bd0f96201426580d087ff2f3c083427d813e035c3c2816f02e206d437d829d0572128c160841b08ca1f1427f87cb07da09f40e5896b09b208fa13ec5cf04f90fb60b782ed06e21f04267895a84fb12a424d82b909460fb41fa852d0196168433082fc81af09640b781b5013e05c437780d70a6e119c0d880d484b305bc0da84ad058217842f240d782de06d40b8874b013e1cbc25482bd07f60ffc3e387c103620354331880501ae089c11587f10ace150c3db87bb047e0964112827d0aa5035e0b781750e2e05c43a584ad0946018403280d70f851bbe0b781750e2e12b416086cd871a179229bc09f02de05c40da874b088e05943548389076a1b8c5b38b93179e14da2f2c51d0f9514de04f816f02e206d43a5811b088e1cbc14e84a9057a14dc299822a8a6f05bc0ba871702e21d2c15c84a30e761f3c16285430a8a1f1c3db822504ae1e6440141b582ea05c404f81170e1e198c3c1838d02de06d406a85db0a6e11a4397829d09520af40b282b9094614fc37786b9039608fc22286a908021e142f2822a8d730ae425186cc8bcb14cc3758bd50dde05940b884450a2a1aa412c83fb0ede15243bf41b582e2027c08b84ad058206d428e8782836b14dc04f85e5036a1d82326c5cf044d06d60ba8171022e1c3c3b58087071a07342f084690e5e059420086b90d52193435e81b5098603422f2c09f02ea05c408b870f08d21cbc282877d01121ae42f2876183621e122f2c4010bc91ae60b886f70572128c22284410f0e1dfc330c0db058917960ba81710e1e0e340e685e10952059425686a9070a0ed435e85ed0c0603441b280b3099e0ba4016830d0ef114de0ba8171013e045c387872f02de0a6c141814b028e09fc13d80d50ed61dcc28085650f061e141c681330066202c3ae40df850609fc06a8501102d027e04f84ad0582037c40043b7907a140c40b41c788da198206fc173013e1ce406f8843080208b41db81710f0205d4392816f0f92059415c82c1039a0e340e3812d04b606a440441c782e61ce40ba872502de1f240a5814704fe09ec0998817104a053e01680330e421fd2096c14f071a07340b182a9025a079441681c7028a040a0a7c1cd029d08a60e68401045a097c114814f829e05243b0422984be11441c681cd080208b40b1814700d5037e1db809f02e61ce40b881750e4a05bc3e4829d09521ee406f8229044208943fa8825103a198c2b2884101aa0e34236869f02e61ce40b8878102de1f240b285330a92151441f85e508960fec35c43b7813e12b416085e11001037e04f87e70f720edc0b9873902e21e040ba872502de1f2414e84a9057a05941548ba3105a2f543cb87f50066037c41f853704551e5e04f87e70f720edc0ba8725053a198c3cb838d10811f9e0b787c902e20a0c13d80d50aca20923dcc171013e1e040b787c90572128c12b825f103a20442f2479782e61ce40b8878102de1f24254816505522e8c4168bd50d3e14dc41f844b07f6058c0a481028eb720b41ff87988a6f14cc2a185e508a214521dbc1750e4a07343318840813f0a740ba816f02ca) (q (ReplayFast.packedGroup 6 0x46436a8092825b05cc0b8873102ea1c4401a8031005e1e2c2fb812b85b6254208cc103020e05c4036878109de09542ee816f0ea609dc0b98731013e135425482bd02ca182c0f28bd5055205b4116853303e6136208ac06d02e205bc3a981750e2202243c880870eda242408880d50206041c06b8781013e135428181c70caa14fa088c17102de01b43a981750e2204443c88115010e14143b6411580da05c4088879109de040c224879302de2424226865909021e0412a85dd01ae1d4c13b81730e6205d4388816502b61dd42b284d9045a0e042ff80b3005a00d43c582ed064504460b8806d09de040c224879302de2424226865909021e0412a85dd01ae1d4c13b81730e6205d438881650112056c3ba856509b208b41c085ff092202cc058802d006a01843c5831f06460c441748362820f13bc0b7817100da1e0437c8909013e126c15885830b0e16a406a81e10fba24fa081c17100da1e0427782550bba035c0b7875304ee05cc39881750e2224240b281030b0e035405a8791011211ac0ad827d0eea159426c40b58b06126c158816f02e22424277806d0f02161c06a81e10ab61be404f84a9057a02d43ee822b100d040e0b8806d0f0209542ee80d702de1d4c13b81730e62242404f84d509520af40b284d70db21b8c37286d502a6088411682250eea13643b8856501aa11b42a586a90ab60fec2d581f281af05c4036878102de1d4c13b81730e6205d438886f91212027c26a84a902ca123c2448387071a0e0c32c853f0f2213b427484ef0ece02d426b86e502a608841168775046a136205ac90902de05c42c3808589fe0352036c909013e13540b780850dfe045406b810300da0a64123811909b2100405a84ef0e6a02bc36f8639020e2424042811502de05d438d86ff01ae040c03682750f6609cc08887bc816b242404286ff022a035c081806d02321364200816f02e209e406a82750f6609cc3de81750e36094c04f84d502ca140429f838d016a189c27a87d700ca113c09586bd03ca1a1c35480b1066a0d8428287de825705d40b7871b071a0afa05ac38d00c6068432481e5016a044601680330e421e8a081c17502de242404281150e36027c0b885e10bba14fc3f484e909d61f5c041806510f1035e0ba816f1212021408a871b038207343d9853f0a0205d40b78909010a045438d81cd0a7e027c0b881c50c4e13ac277859f01ae2512036c16f1212021408a82530dfe05940b882b9094601b4241848707f610043f184d903621bc406a81530942160c3168543035901b60b78909010a045437f806d044208b43de881309b1037e25482b9094602fc2a287d1035901b60ba816f1212021408a871b04a61bfc254816502e212b41c0815317460aa435b86e516ce20b43ad87d301be040c0368163089e112c32c810702d21f8a036c909010a04540b781750e36094c04f84d50902134c29f806d09de135c06b84ff0a0204443ef406d82ea05bc4848085022a1c6c04f817109d601b4313410382ca02141298ba301be0e0435b85ff02ea05bc48481150e36027c26a81710162018c03286270cb213b415f853e81bf05d40b78909010a045438d8253013e13540b88387071a196429f84ed0c4e018c3234085813e1c0404280dd896e149425a408582e61ce409a84d90802177c081812b02ea1c940b787c9121205940428841039a0e34096814b028e09fc13d8133102e053c268408582de1f24484817101be04d426c85df0206037409581750e4a027c26a816502e205640a980850dca202403188b7010613a427784510a2505660b98739026a136420085df01ba04ac0ba872502de1f24484809f09aa05940b881c50382202440b825f09da1404277883901aa1144289838708da195a09ac4a9057a08ac04f84b70e0214da081c0dd025605d439281730e7205bc3e48909013e13540b28171054a0884116822509a2136440e856501aa11b408185450a9213bc41f845107f6144c0bb86e300c6019435488090cb20e342768840820705cc39c822d09b2088426884a90c1903760b98739095214cc06e8221045a134430684d881bb05d439281351012071409581730e7224240b280dd091a121c200806d09b205643f382a881bb05d439281351012018c0e281730e722424254816f02e212b406e883702061224227844b0386196441f8169805a2df2081c1750e4a05cc39c81351012018c0e28533025605bc3e489090952059403686c90c66056401986390fea040c34f814709b2177c15441358a6604ac0ba872502e61ce40b787c91212027c25482bd04be13bc2ee8451010a0a8c0e68841045613b426c883908020e1c032813502d218cc0a486390205021612f84ef02ea1c940b787c9013e08a442084ed10720e1c03280850bfe02c40438089076d02160ba8725013e097c2778229108213b441c812b0c6a0212114c5dd02ea1c940b9873902de1f2448484a9057a0594114822b09b1097e09581750e4a027c27584f5108220e4032844f04be18d409a425f82ea1c941c681cd013e135412bc6b709a504ae484809f053e0a8412d812b04ae097c404881d108a13ac420854102ea1c941c681730e7212a40e183fb080220fc3f884d88a8305d439281730e720af4160802d0066066c3fa45118a260e1c32b43b982e205d438887811212027c0e281cd0eca) (ReplayFast.packedGroup 6 0x17dc095877e806701b4484816f02e21d2c0ba870f0e5e027c03584b70f7e1bdc1c480d5050611a42998087045a10042ef81650066029c36786d10d52054c1c3838d0ef61e0c27684e90ecd029e20080938aba1c4a019c17102ea1c3c484806d0e5e0214019875d02de1d2c04f806b096e1efc37b838901aa0a0c23480870802177c0b281c1015a1dac1c28191016502160b781711212027c03584b70f7e1bdc1c480d500da1d2c23481750e1e14cc043872f045a10042ef84d502ca0214053878301260a840e2876309da13ac3bd8511047d024e0b881650e5e05d4387816f0e9611a40538783050602bc1c3809306521dea053c1cd071a02ba042c909013e01ac3df806d08322512035c17100da242403581170e5e02fc22184410efe035c04f890900da01ac08b817102ea1c3c0428783071a0734043872f045a100426a80a7028a041412b862081af05c406b877a814f05d40b8870f071a073405340d782ea05c438784a9095a00b401a8b7d0ef102fe0ba817100da242403581170e1e02143c18469010e1cbc20085df013e13540b284cb039502ce0368909010e1cbc11682bd058200b40cc872102fe13440778208810b05c4036890900d6045c23480870e5e10042ef809f02ca02fc042875d01660ed45e7872f045a100415e82c10cb502ce036890900d6045c0b881750e1e021c397822d0bbe027c0b7838707061dec3be84ed0ec613fc0e280d50506035c0494085813e24240368117017e05d40b8870f08d2021c397822d0802177c0b7816501660e1c1c1877b0efa13a411f80df0b0a021206fc11702e205d438781650e5e11a405f80b3070e1dec274823f09da1d9c01981c909aa024c26b81470dbe18e408240bf82e21114221823f09d21dea059c033039202be05f83b50c0602ca049c17502e21c3c26a816509120e1c3bd84ed09d21d9c11f81530dca135a035c16f02ea1c5c484809f02e2024c40281c50382189c3d884ed0f860e1c280806a812701b40b781710e96111c0ba8717010e2424397822d0bbe027c26a81650126035406b806b070e0e341c187c30f961f1427684e90a06189c11f87b104b6135c140864a80d72424036816f02e2035406b84670e96111c043872f0802177c04f84d50952126c0b282b909461aa437180af047e06b43e885a30a5a01ac07683f081af0ae42518583035a09b205ac035071602ae1ff83b4812701b40b781710e96111c04389090e5e08b420085df013e024c0b781750e2e12a40b284ad01561f2c27f87330a021f141c283b50f6217b45e783ff01160d943cc802d05d20c343e040ab89aa059414e409382de2424036872f010e027c26a8485083611943e284ff0f9605bc0ba8717045a100425484ad07da0afc35e86bf0eb60ffc2e687c0810f01b448484a9057a05bc0438117023a1f341158087121201b408e811702de1f3404f84b702de1bec29b408780da242425482bd010e02ac115408782de05c43c281230ead01b6484809f09520af40ba817100da1be43c08711010e07140e687650a7e139c04984d90456055c1134093813e01b4043890902e21e040ba8711039a14fc04983b909de07143b284ed0f1a11341c384e705460a9c0b7875302e61cc437c84d502ca100405a810501de05243ba86a90dc60bdc3b881e3096902d60368087077213bc0b881750e2207143b2809f12121e040e6853f09da1e34226838705420a9c0b7875309aa059430e863917aa0eb426b846b016a1e4205fc145029a207c082409382e205d438881c9020d021e0b7817100da1d4c0b9873102ea1c443c08909057a0b0404980bf028a021c044876d0f221414081829f049e1dc406f84d90802035c08a810481af05c403680bf02de1d4c0ba8711010e1db404487910a0a1e0448480d501ae053413b865f0c35040e0b78171121201b404980bf0ea605d438880870eda02243c8850501aa176c06b814d028a1e0413b81730e6212a415e81650222046426c810302aa0f1c36a86390a9604142ad83fb03e6150c3c94119880208b4322411182e201b40ba871102e604443984115805a00cc0cd875e81af05c4036816f0ea62424049878104ee05cc39886f9013e059415c84a301ad02fe049817100da1e04484816f0ea609dc0b987310df2027c0b282b9094602fc06bc583048a06b429984b7071203542ed81f509b2100411683c7172e035a05fc17302e201b439881750e2202fc088c033020f1d7c016872a81af1c4c25f8550817f024c06b817100da1e040b7875304ee05d4388809f09520af40b280b303ca041c08884d903e6040c05f87bf0ee2221412782a8822305c40ba806d0e22035c05981e501261e040b7875304ee05cc398809f0952126c0b285df045a04cc15480ed01de094412787750eca1dc41f884f103c60962083c17102ea01b438880d70166182436a81e50f0205bc3a9827702e61cc4484855b020e136409980ef02921dd42a5856d01a9041e049817100da1e040b7875304ee1be404f81650206041c1548251049e1d943b884f101be157c25a410782e201b43c086f91212027c0b785e10bb6221429f80d50b1e138c25a410382e605c40368731044208943ba87710aca037a049c0d702e201b43c0890902de1d4c08f827702ea1c4427781030902113422486590f26041c08880d50b3e045409680b30c12))))) (q (q (q (ReplayFast.packedGroup 6 0x341ef870900e601c4257836b0a2e141c2c884fa839b094c50341398242274c1f084bf13b103560a48147076212c412781cf01d2039c09c813701aa09540e682fd08de03e4204843b095e08441fa4255839e070c0e6424f839e031c0e6c24f039a094e1d98a0084a30cac0a6424f942a0ecc5084135867a04d2090c12113a1042e142824e81f3042408580f9030a2e840c342118962145c2e7863b0a1215bc0db8210849f0a1c0c342478b9e1662122c1950309057623a815c847f08cc0874235818e0f0409c80e8845b0dac28b850a834b05cc0b880e28127024c0d2822987c2088650181c9897e28220d2c09302ca12c408d81a3142e12fc50941a3898a13045104191834a068c163411b819a0722049c165041228044f38019023612c406281cb01261bb40c8411b823608844f34225803201e416b832705e20bbc11282278d1a0e92112c63f07f205ec0be853d031206742d281830a0613ea110c2210cd22d741d389cf08422722110c01905ae0bc4177835d139e16c44e4419185de11dc1f884030321046e4f38019023508260f189fe83eb173c2b741e588420c520f1c4c11405073e4e684c113a507362608a1e839703140e4c21903d5024e10b8092838f1a5c1d241c5860e0bba0e1c05b09662f6a0e0c0cd03d506c60d081ad8d2e15ca0d0c05706fd06662618a20828f0ec40a341918812039a0bbc05b06d20cf417f416d896600320b4c4c713d505964f681638986280a0adc42113c105664f989f100320e94346866505ae0bc406089dc82ab27cc0a9c4c31431053e4f284c313d10536210805716b5052e349870a82930b4425e414782e605c407588ba820f13240834135868e12ba099c3710ca504b632984bc82570ecc50f412381c6103c07441218766275a08fc37105fe047635d82e482370dc43fb4119864e0bc42fb4117899204562618a1282231a4c1d34107898227da082c0550d69040e02d87fc81df0c0435940a7871e029a043c1cd010d037e25d83cd173d036e06485b280d7032403540d780ba1e3a06ac2410d1502fe14585948083104c02040b58a622d42059c5310c0d02c600982f905ad02be11e810e815b0e5405e40ab842e02ac11b80928157085c064809303de098410140a7893e12941c882e305c2027e25d83d2812703240f54087871a02c412e82be810b10fc249843c80db06dc0c3406b8a56086c0f540358a4a1552019c2b5056e2d2a018c1cf037d00be0e8828d177100b60b78171013e1354484806d005a0474091803101aa00d40178481090a11943a780330eb2095426b86e10d6e05c40ba816f0e1a13fc15f8754806705bc0b8890900620354036802d0246047404f81750e1a1bd4019858f07ee12d43a684f10c4e020c03388ac80670ae42518032806b05bc0b8811d02461bd415c84a30b061074019c515035900be0b78171121200c406a808700da00b408e817302461cb420081750e1a177c04f84d502ca00cc14b82750e8a00d4017875909ae1b8c354838d0a021d52017c09f010e177c484806d005a0474091816f02e605c4396840100660a5c01880d5006a0214253829b02ea1c3426a8165005e0ebc35b80930e9a029c0358626814f019c0d04093805e13540b78171012500d60b781710dea0ae42518445088611043ac874d0ea20fdc06d81ac806705bc0b88909010e01b4016811d02e6048c396840102ea1c342ef809f09aa00cc35f80350c4e09440e280850912111422187590e9a024e27484d30ea9021637284d502de05940b883b509ae00bc3ac403582e205d40b7870d02ca00d41da8387071a1d342768754806b05bc0b880848067021c484806d005a04740b7817302e2048c396822d02ea1c342ef809f02ca00d43138033010b1114221875909ea1d32019c90902e205bc036802d0246059404385df023a05d438681730e5a08b401a86270802027c26a80330eb201ae275829d0ea900d612881c502a500ce043890900da00b408e816f02e605c4091872d045a10040ba870d0bbe027c26a816504aa135c0a986e3039a071435487550c4e0e1c276874c8063021c484806d005a04740b7817302e2048c396822d080205d438685df013e13540b2858b08ce09e40188759088a095426b86e30dca1aa40a98387071a07143a6875509da189a018c02d04f201b4233858b010e242408e816f02e605c4091872d045a05d438685df013e059401884430e9a13a427a87550c4e0734128862e8063027c484806d005a0474091802f04f2119c2c5808702de05cc0b8872d0802177c0b283850daa14e2017c17102ea05bc3868387071a1d342748754805b021c2ef806d1212027c0ba816f02ca05c43978401045a01ac25b87bf0066045c22387170df60e2406a8467016a01b40b781711212027c03584b70f7e00cc08b86fb0712035423381750e2e111c29980870e5e10042ef8165005a0e1c35486cf012500b603689090066045c0b78171013e01ac25b87bf0df60e2406a846702ea1c5c08d84470a66021c397822d0802177c3e1802d005e13b4313825b00c61b22017c16f02ea1c5c0b287cb071a02aa016c16f0f861f040ba8717080212a4256802d006200bc2fb80a7061e1b1c16d8b9307761f1a019c09f00d61efc484806d0e5e05d40b781710e1e1d2c0908085006a00c401787790066110c22084190ef6) (ReplayFast.packedGroup 6 0x12dc57241318042027425b812b827204ac55140a1814204860108acd09862afa050c11d00aa008c00c837f01420ecc0e340a18046047402a801906fe1a5c010809d096e15cc14b8abc80430084150407188ae10da010c09d096e0474108802100ae0154028807101422a9a010c1310266006408e80210fee0d7409080c5026600840a4802301422722010c11d026604c40a480230032084413a82550d1a199416c832d018a00844d3414980321762098c09d096e04740e782270262027425b8148844f04cc00c80230bb104ce04e84b7023a0ecc09981cf80ae2ac2099c2bf0766027425b813302930284503413387660064011837f0d2e027425b811d0ae62ac2098c09d096e09ea087c10f05b1027604e801902722b3a04ec2d104a20272090c4210956095204ec131023a04e409082bb035a068400e802905060c9c1968a0506f602844da809d131904c615d81210272278c11384c301422a82095c4c3044d048608e805500460dfc34b857302722aba08ec29d023a0064564801700320b440908533097a001c09988ab023d04860038130823b0a74095811d027203144e782930766096a08ec14902720314090811d096e2752095c1cf025609e4554412b82720ecc0954131826212dc13b41cf853a052414e80ed018a0e840e783b3000e09ca0a4c37102910afe10883b3057612dc58242bb8272084458142a9953a0a9e2618aac80e301c44d142a589862ce2151c54d0b3509e613c81c68243001c13e411d8742001c1d9812111f2047209cc1390543031451c429f86560a0a09cc1390656006414e828304d50a76108807c8273031414e4135827210c42158134853b0e8414e84d505a212f452480ed039d0a761088a4682630b44098429b80e2268214cc02305750a5e2618aa285270dec3fb409586f606ec0898597007e025434d403f86f606ec08985970d3600fc177428f8916049a141c1e5018219f417885fa85030794060867d05e21aba07ec0fd161904e6172813905bd09fe14681be84fb035c08e427b84222c1207ec4c315b9028600381bb02260dec07e80a084f3008c3f741cf800e0dc408f84ad093612a40b281cf07e109de491811e8263001c1b8811f05fe128c256813106b509d61088aa684e723e408f411d8dce0dcc08e426f80ae10845aa41e580ae0792127c0cd049d09b61958256825b015c1af812d062d08a6066822884d70314518425f96d6073428d8b888257097c587408f86be023a04ec12b0139097e25b8b1084bb10845e0425b94c612dc530425780ae108436b82558766137a129c4c11619094629984bc849f032453b4229819229b2113cabd096e2aea112c4c1018a299a108c0c502a108261d9810c83d3032453541c3819229e20dec04f06fd0666571819f136505ee1d98a4e82bf11cc21c40a38146011a0a8c4c1149904be0628a24812b076c04a412d804e1fba086c0c5019228ba05bc4c1155902be0f8817a812b060c0c3823103350206022804305e2062401c4021804201f60628a468043020406280c904120254010807d019203140cc80af0422054400881bd005606c2057c0c502bd01f60e18493092e1254137807d05ba0c2203ec0b700f900860108081819a00ce2608b1480430d7404a80c9018a12c40968021096e12e41478033015e04ba010c12d06ba025406480c5021a12ec040812f002207a401084c1150904be4ba897712fa25fc00c812e821b04b41ae809501920314258828f021a05440f48211898228aa088c42100ae04420f4c01102be04bc0dec4c11469057e2608a5e82a313044c0412f805604ba010c021145228b41288a22815f00440578a530b6228ca097c0570842068418b40af80420bd432e82eb076619c453181a1146d020600380b7015e026423e815f05560abc0d48080815f02dc095838f06aa127418480ae825b1304566410d800e02dc04c812b097a0b74057c5e9008e08f40e8812e80fb17a40578046806703240628007096202dc04c812d09e60d4c040807d056a09ac5da81e900660432096c0b702a209bc24e849f09460c240de85e9008e08f40c8412b816e001c3028150821b0434021409b866e199a04ac12b025a12dc066800706ee0b9417f8347067a08442c1843908ea11cc050809b0d820252108c00705fe0cf4062821114ba12fc0e78a5a8423031452c41f5802225f20e1c0070385073e25b81cd8b9e1b145b5412b818a132426284c1148604ac534412d86ee0acc09641c3816e027404d829302bd066606284c11479052600382e505fe105c19386b082570864089410f8c56199a086c10d021e104c023408180fa02042308bb280e301c4104812b045205220adc353095d053e02b89de829307340a489e703e2053c500415988f603fa0a7c227003218fc332817b044a0b5c2668a1e828f131c0cc412b841204ac0a384c709860f84510414793ee12fc1f089fa825708240a78147098604ac50e414f829e070c17481590986287450c815b00321fdc1ae83a70d22190c24c89e082b305644fa41c38266052209ac05b026a12bc1b382fe82d70cac189416585ca0bfc237816a828f27e41d989f482730dbc09a4115847608aa083c23916fd03560b8817500f9024e25881f480e7041c08a89f080e312cc258816501260ec40a3814901aa04e40e680c7046a070c1eb82fd01d2)) (q (ReplayFast.packedGroup 6 0x19c386407791d21ab403b8247037a19b402783b1015e01e41968936815f1714196891c810712dc1b2407781b600a449380db003a224c03b817502e6011401f872280ef036c011801d005600b40ba81731196222c46688c30446010c022818905e2093c46b838b00ee227c19683fd117619b404185f9015d01de0038076849f036c011801d111605cc0ba80430312230c01588cb119a093c123422381b6008c01588cb0596088c45d424f833e19d412742f5803a008c4454075803222aa016c931005a126c25188ad00ea106c01c424782ea05c404488ac805b00b4123428f884a09e2016c02d033b017436e402d921224c400b819d01b60ae4158824d118e0e0c016406582ea05bc0b887a70e86019438a419d84860674016828f0936128c20d80b5040a036c21d893100ba242445688c7002e0472147c24316c20676016849b051d063e1648b7481d7031c17a4083895205c42518173010603aa06dc07f1201020e1e780c7034901fe06480db031e0674493403982ea05c406a803900fd01de0ba8171010601fc02d80768113022404142f582e205cc1e280e48353006c5e0418f82de05cc0c7419d898e1e920c7c21b01fd05f64a084bf127102c6261897281130ae416081a9034e063c0588077059212e404440b182ea05c4003807e80ef063c16082b9034e05d40b8807700fe0024044c435096901de16082b9035224c40ce82bd02e20ac40b9817d123201dc07288ea80ef24e40ba81730762022403b8641008a19ac058889280ef12a40ba84ad02e60bc4187878900ed05f616082b9035212dc49884a902ea05c425684a302e6004c00c8891123e239c02280e506120f3c1f084bf1249022625484a3096e05f404483d4848f126c251843b00e9063e04082b9058206a40d3835112610266477805711c502260f881a4810f149c123408185720b0401c81a680eb1cf4016403980ea020419382b9058206a41a4803881030b440ce8327095a128c188835506ae135427984ed00ea0bd448c818f00c205d40b784450102021c0dd8098810f12b416884a906160c4424d817502de0df43b486fd0de61c143818089010d111625a8311086b126c15c84a3056214bc298843505f3093401642f5864e24640ce82bd05720b0415882f51252224c3bb82f912710bd60ce80808073067448e8081123a00e40c7c2cb063e003201cc89912a60bd401c818f12b502060ba817301010f261e483cb095d110e29581ea85170a2c1264441847a00f201ac3cd097600d21fac3f9080611dc1fa443f843201b221ec1b703060774285426784ce093220ec4070229072e29581ca845708ac3ee851c8837016c21d441984921a920ebc1d7034d104e23182c4881f12dc27e43ff84660ffa10ec20d03f207aa0dcc1b90439038e07180e708ba0502200c52503d90ffe2048828824f014c09343fb896207b21fcc531019a0bf21fbc0b50ff602ca192c32508710fb61f983f1080a0bba0e0c53103810f4e14681d3058d0de61bc85c0878f114c201846f095d0e561838047072a0bba1dcc3b9173d0eee1cd84f687730b9c06982fc876f2e7c3fc82e286470c8c56d43b586860b8a1d7c3b314950eb61668b6c874f031c33c411b8a52046a1c6c4c915c108261658b4c80e3173c1f387d100e2166a01fc2090b2e00fc0ee8392852f0a5c586438b8a4212dc04b438995ce12fc570438795da130c5a043858b6e16621c1c41704f10e061af85b086e7016c08f436f805206c21b4c2cb001909f602e827c86cb16dc27e436381922a221b0c4c516250d4e26284c1138d0d3626284c116410d1e583833d897e2c0219bc0c514c90cd62628b208653131c583432389822b820dec01703790c7e0058021018a12d4295831794a212fc526427b897e2862116c3b304f500fe1bd81bb007e0bbc202822d061d0c4e2638ad0861b004c4c442f78046095602a825485b32b4425f8acc857f16dc2ab42bb898e130c590429f897e2baa14dc4c715b90a5e25f8b128527073c56f428f894610e2093c145024d079621085ef03c90a0e261899a829f01540a7427b84f61fda12ac41f1781028605083b30dd2095213dc41f06ba17ca127c66d0d06093a08ec0530046047213cc05300460514147813e84ef0314524427589862c32139c4c71625093e19580570afd00de11b803684230314525420986f606ec28541e984761a82097c01b0fdd043625f8ab2818712fc53f40218422043401080c3148d00860868021042229d2086c02103d2031401080c911c2001c13980c500420324127812f0032015c2108275145a12dc08682090fee167412a42758042093c0978019053d04be01080c9025d09ce08f8a2884b72c6c122c4bf1629083e107824484a32d7c16a4227802e26c20e7c4c31629056e2618a588293031452b413980260be400e85f682670d340ad413189862872010c0c5019a0084525412b864e0a62090c4c3160104760a280f3827e186407940a185e20302010c021024102762618acc80430284010811d003204ac1d9809d00ae0a9c098409d82560ecc00c80a10042027425b811d04220314099825502221a34014866500f20cb414d8293148104ce09583b300320284010813100521762098c21113ba0a4c54f412b813a12dc010811d0262015c095413180320474098813300520972099c021013a) (q (ReplayFast.packedGroup 6 0x1274326408386120e5c1dd40478a4216dc15f84b70a9e08ec04182cf05960b341348047051201740ec84f70732101c06c40478a4216dc15f84b70a9e020c1e8823b07aa0754005826903be075c023869901fe0f4a1eac24b01310f4610082be87330e1422a8b7a8107148425b85b70a9e020c27c839907a20b2c167840702360e1406cc56301b10f4e16782cb07e6101c3f9856307090c26208830887a312dc5d8411b88aa11bc03040b58236086405a428b8b9e0a2a0fdc1fb03fe017218cc43305f5093e34a857680b30cb402c416f892e05ba094c3a5140100ae00384bb0055037e09487aa805b037c170802d08be183c127831886eb10e417d416f86ea1b2a09cc16f02722c62065c0cb0a62085c1e4c0b503d50ce619c80608127024c5c242bf8a4212dc15f43c78b7a153c3938142870b14841c243c381aa0bea0e0c1c1016b042c05a43af86ce1722085c261021601b41d743bd83fa106217ec2fd07730f7c1df8060862b265c25f899481ef0cac07b8314876f0f6c03043af846e01721cec4e106290e0e00384b107be0bf41eb831b084e0c04030437d840a04721bbc4c313290b0616082ee86e70f2c073427f840219ba0e9cb6b0a1a074c13f436b87ae01821b2c2cd17d90966296825886af12fc5864355898a2c6a1a8c4a517210d2623a816086370b8418d82ee861714ac0e5c21d0396086421f81ef0312061a068c05b01a10be6238838f00c10bd623b80e085e70aac15b81be858311dc16042eb8b9e2dac365851b0c6d0b8e177830307d20182163c34115050b061718b9f071e036a15ec46101c90ae628582230a0d0ac626084c514d10a8e1518a8f07c62cea151c3e107ca2a2209ec13d01c90a5608380e4813f027c1e8428788660bf2118c4b103be0a8a049c6a30a8e024a027c04f001e04fa0eec1dd04620172127c27101d1091e2e7850884830c141774223852a07820dec2af03c106d625882fc834b0dc42e48175877e0ef40ba400986e20b9417d8009068a0cec27282ef06f21014030419d88b606561cb80608327105412081f28323158c350418984c20a1c02e417d8e6e1b2a009c013002e25b20bdc4790a0d05d61ef806082e711dc23c850c82e311dc1b5806082df0ebc522413982f62bda09aca9b1356067c557413385221432004c009096904ae0c9819500b9047e29384ce823311dc171838f01c100ae29183c30055043e02a835f0ac1040e1c8839b16d503be215806081d707bc0f5810b04c20172015c02b077100de015803681c300ac1db40db80560f2206bc02b07a5035601583c681a700ac09940d1805604d2059c02b06e502be015811e813300ac0c8408980561aea040c02b020501fe015839c80ef00ac0694075805603ba039c02b0bf901a6015861e80cf00ac2174065805619da030c02b095d017601582c680b31e741d9810e809b1324563404386821cda01cc37f0ce20baa015c02b02f900b625c8b9e805700b401580eb0e7d00b601c802b059201fc254849b095a010c5c285cf097200b436540438072126c251843700560b2415c84a3170a021c25d84b9058900e601582c90d120ae415882f9005612ec24d82bd0572128c158843901d6080c12680b2805b0dc41f7402b80b200e4016804d069200ac06b893100ba22c4469801700860184178879e80c3036c498812b0059010e021893101b6016401c802b01ae01744698023005a01341a488b1002e17c45b78145095212b4187889b014a018202ec0db005a010c498832702720194178879f111a00e401580d700ca0bc43cf805d01b624c40168327008604e401c804d0692221c00b85c507621ab2032c0390056035c06d80650046231a032c039005a01341a4804312620c9c2fb8019002e22aa02cc17502e601644478045126200e4016804d0692229c00b80db0056035c45f802300860462030c57d0119016649880db005a0c9c0218139122101360168039126212b4251806706b500ae01c802d1262020425684a300560d6c02d80d4805724cc0218039005a0d24498802b002e1e82015c0db005600b4498832706fe19b417989388087242402988c70072013402788ac807300e404c802d007224c4021832701b6223409c88f2807324c402180390032004c44840398086128c256802d06ae24c401c805900ba05cc0b8800701ca0ec402583270b89017617a80da808712b40ba84a3005a0d5c0b989310072011417880590096010c498802d064e036c47380190bee008c45d4043895a05d4251802d06ae05cc4988039008a001c021818905e205c40d280e503e20ec43098918809b0ddc068402d926200b400c8017009a22ac0ba817101110136016801702ea05c40708074805b036c15c82c100ee018402e802d028a069c032402d80ba01dc016806900e61a141d8804d01b6008c1bf866d02ea05cc16b82f1008a06d2039c07700c205c40b9831f033a0394471405d921201dc030802d00d205c40b980af000e0174039816f033b12a415c84a302e60f441e7820101c505be07288ba80e701fc21982fb00e610cc1b880f507e901ce1b88072815f00b403486a7015e067446740af80d20bfc1b8806905be105c03b804f01b624cc0158bc080ef22b4034806780b600e2032c06700c901a603b890880cf05d40b7817100ce1d34031871880cf05d40b7817100d2) (ReplayFast.packedGroup 6 0x20c287850700ee0a442b485d503de027c126408381162b2c58b89b901120ccc0414097812e003401880af00b60024237843908ae114c22c849f06e20bbc202831d05a20c3c04d80a580120c241b8827d014a0fac2ba80770a32069c27e84b1043601041568215040607aa052c2ef080a0fb405d8291014a141a05dc52b03de07ac14581150add029610680d70661026e00480af006211bc21c837105de101422b831d061209f404d84fd0962027c148850d05e60b0410d83f0813f07bc13081ea813700c4004846f06e20bbc202830904fa09a413182b705562e6c0f383f1042e010204bc009015e00c4237843908ae114c24f837105de101418e805b059a025c25b84f709fa14640d3822b0511025e018800908de10e424f830906e21b2c14885250cde07bc0ff828b017d022e00c82268113067c4dc408381360b5203bc00906e2142c28380d9044501060f081bf0a190036006803180820dc401882ef092e00241b8839b0a16141c1f08222806300c41fc4067885a04e2018c42d084e0daa006c00906e2003417d846f06ea114c0418371001a0bec004846f06ea114c24f803107d62bcc1b882fb08de0bbc004817d0446078428582af171100c60188a76801b00341b88066801b00c41b884d5068a00341ee809e806300c403b808906822bca044c03100ee00241b882fb08de0dd4229808380862bca03bc00906e20bbc20283e107be01d417d842700ee018203ac34506760182020c37105de0f7c1d5819d05f500c60208031034a0dc417780af0706018c173403180120dc403a82ff05f6016c216842705de10141f0803100ef0e6c15c4047808e1b2a03ac37105de0f7c03b819d07f101061b8804100cf0bbc579806380ea11e40b740478446078428582af0c6d010658b8af306e20bec00482ff08de0dd422b845308b2127c07683ed04fa057402d8241064a05f405d84bb0ac6264c50081ab0082051455c89ad156e04d405285a70e3d010602380410e321f543a687db0fb2018c29a89c4808f1ea43d687af0e2a14d405289c48083136c26e87e10e3a1fb404586c10f6900361638a9080130c24006837105de00241c5825f062d00c6030835b08de0bea004c37105de10141d68009075e0b7425c86cb05f617440774013897e2bd2004c3ad09620dc41778405015e012c17880b30612003425e8009082e10cc218842b00c20c1c0238012801b0dc413e82cd001a010417d843108560bbc202806107360c0428585070ba616442c984b5006213ec2d74037802e0e8a018c037006101061b28083008200341b88067020e0af409e408380820dc417783e907ba0e5c03a830e808300341b880b305de02242028397060a019c11d804100c20d1423082eb01ca04241f8404189260de40b98479027a0d6c28c84e90b3e08e40c4400d86e2010415582b7056a025c07380e908120994138813b001a0bbc04483970106167a04fc2ef07d20652006c371081209f417d843105de01841cd83070206142c2838b7307fe06fc2c9800d0309025e1b883b10806034417780af05e2012c033831905f60f0c20b8301060e004e13e801280cf0bbc16d8066808301041b882ef012e0ebc16d83c2812f01041b8840301a202bc02582ef05e2038c1d8827d00ce0c6417d83c3082e02f4009c09700260b5c336866916ba04a41d28aab074a04bc4c9409795e626dc4fe898f001e06a2033c2ef08060e5c044819d08b60f7c23c835b070a0f3a020c37101ce03a420480d102820c8423082fa80770804200400d8b22010401d800d0322050a020c097037603240c0845307560d2407f840301f2027a01dc505030203240dd84730076019c02082ef07a1019e0dd818101920f4a01dc1bb019206040e883d2801b025c28081bb08e60324282818107b208ec0b0806701fe03e4259804100760e7c006805f01a60d2c25e41d183a204240cd43d3869203fa04bc1bb08e603240c084b5012e0b3c1e8c3490c6203fa0b0c47f037605821e3c5bb0b7212f214ec0eb04320a72169c023038d0a764dd84bf137908be0f681ef07ee08bc1558202838f0ecc2ec41a183f6068201cc03905a6071a10dc21701d501ae25984b100d6086c14e42f986960b820c1c2f903d504ae0958182846700842588233047207aa160c21901d701b401084b101d608dc0f542bf850e0b0214ec5cf170a0afc2b741a188321a8c105805c81030204010c2a1053a09ac0668211018a03240108007144e02bc52480c1035a0c140d0897a877b0c142c0423d847a1b6a0e6c37b03990eee18280c087330d3c17041a1802200740d0438d84e2104a086c10d15590cc628681730ada0fb2010c0c500410c2e2c0837b04bd01c625880708043008452241e5864e0792184c007015d0a5614a80e88273109c03040478762011c09c42f9821607ba115c2b5056e08ac19842f588ee2eba160c305014e0bd417740a7814e172215fc547083902f624b80bc851312dc1e34287860a0b0211dc52d050d0876062830a8027006400941df859a1a220ecc0c5043900d6100803483af03141de41d588aa0be20cec40b033905ee260838c80ff01fc02240d988ee05ea05ec4a502120c1c1f7407f80c2102405e80bb03b601fa041c5d100c1011e29084b7096a0afc29084b70b6e153c11d82cd05960b241678083008e16842cd8473086e)))) (q (q (ReplayFast.packedGroup 6 0x2b41b78048815b006405c8209165d024e0488b0c8113132404440478986011a044c2bb09862c041f58a78810f00444bf401d81220074024401f8986293200ec01d010e1324044801f0022006400e80210986284c0588a0c8113007401080890bce0522044c4c30122007404481c3028a024c103867f0ae5007e048801d011202b40988021063e130c5098a0d01b2007c058c0ab12e502b600e8021015a130c2f38b3c815b007404880d30111024e00e802100162e142f38b3e811313240498019002202242638336811300840628a5514a602244bf409382a60084005802500a60d6430a8093028a179c5c282071675024e01085e706c5021e010825880e70f14039834b00d100de08e8a78803b132400e4035806a00da00ec121003a130c038c3e1098e2c82023c4c7152900de1eb83df00f500d62968036803b0074098801d01b600d400880b0806b036c00e80910032011c0bf81550776045a00ec1cf09920072017c5cf0a4e047c2cd84570589007604880db017a00bc01a801d00220dda01ac2c900d614bc01a85cf02fe056c0ec865103a60d445d2402f817a036c048802f0b9e00640bf80ad0596179c03884bd01260f6c0e9823102e20f1c043845308b203a4522407188420e2c1f585e7148a29cc1ed81d700e202ec1218205058502b600c80ac805f036c0088019012203441528283003b0b245c2806b006a0f6c182807105de092c124801d017600bc0ee824681a3024406840bd81b6038c00880bd098e0ca41dd84c3133d02f600c80bc81c7024413940e1884204b206dc0db039d035e0fb80d70bad036e0b18053004a024412e827481b304441d882e7064e0532069c05301a5035e1d881e481ab149c0c74089850e0222069c02504b903462618b30819f024413a406580ca0ed2035c06b170902fe00c81f48123132404840bd898e2be205cc019002a270205bc5cf03a502b62618b2e8123130c0048b0080c308f40cd405b804205b2024caa901222a6c024810d016e0aa4535805b156a0f6c056841f07ce02543088061029e277c0118bc1002a00444d58a31130a0d3c06d85ac815b0f845554091821a03d415440638192022a025c2290115012608683eb00b50116182806305dd003e066808307ae0b2400783050d1e08fc17780450092076c048804b015902de55282a9021a02ce18f808a80ef006c033c0551781016e05b8aa680830324297821700ee15e201ec0cd03fa04dc11a807b024500de2148600806b0b2425d8156805b12ec06283cd006a080401d806704ce155a00ec02107b60c1406783950466007401e83cb05c200b40ea8086801f016c1e280c7006e003c1eb83df0236010403040af819a14c402d85e30cf61c1a055c30502320bba053c0eb16d90296164809681372e1c0d0409785821a22045c52b0432060a044c305014e0f9c070402b859e00ac34740838a620f2203dc06102e2071203bc10b03d5019e15680c500ee0a14221866f00cd01de06282ad173600ec033c19303e61034073406386ba158202dc3c505c20c141eb83c5018e0f7c1f182e105ce0c0425882fd00c2116414a404f8606100c170400d809e0f7c1eb800d06ce0bb41dc82e0809f17241ef83d7001a019c17d400f860a00dc2eb800f05c201ec258867a80830efc0da804080970f5c1f183df060a010c03082f901720f1422080a880870efc1cc4041877e16fa01bc30105c20e3c2e4401d87ce0eda007c021173d003619f833880130dc4004800f05de0fac1f48077073600341c981bd0d9500361b8800f07ba0fa417783eb00ee0e6c03083450786010c006801380262be2006c00f07d60c241b883dd07d20bbc03b839b00c20d1417d84590786010c18785750166003400b89a4801b0c241b8800f07ba0fa417783eb00ee0e6c030834505f611641e18043061e15d422b84170a3202cc178800d059a0e8c00e8a4f073612dc0a184fd0456069a00ec371001e0f741f482ef07d601dc1cd8061068a0bec22b83c30a3202cc0f4801d081e0a240d3401d86120dc400783dd07d20bbc1f58077073601841a282fb08b20f0c021830f0aea115c28c80b3001a0e84004827d014a0aac39380ab0081003e059800f001a0e84004837104fa0b340b2804b05de0bc400e803705f60c9c027805b0046282c4ef8251035d016e1b88009001a003c1d0816505de0bc400e82cd04fa012c01b82fb064e013c2fb403785de0bc41d0841708de0fb401b8bc1009f006400b89ae806f00040118029074627b450382c102ad00761b88009001a0e8400782ef05e20b3453589a91502108c0d78017006e1a3453e866505aa0c9c19982fb14f611bc3ee83ec801f00341d0800906120dc413e805b075e0acc031841708de059406a843900960c6c22c8305052a0ea45ae800f14d626a44c189db0036013a007c00f004600744b8400f9782003c4d2405b801a0e84004837114e6020c32981770c7a016c365815f05c9020e552827d13fa014c011800d00122bec21189b7178200545624075966e12fc59a406386e20bbc17d834100c5003e00a800f12f1011e2618a0c8063131c507400d86e2020c17282ef05e20bec193805b001a00c413e8a0113722aac00b8047053229da023c37101060bbc20282fb072e00241f583e900ea011a041c009015e0034018837105de0bc402d8309012e) (ReplayFast.packedGroup 6 0x3a002c00f00aa0034003831f0032001400a808b063e00640188a7f160e085c0dc806d007e08b4015401580320c7c045800505ee2cb2002c055063e2e1c07a804114fe2c1c01182cb012604fc002820b16ba19942bb8b291642026c06e82b7164a02ec2da8996801f0034003831f0026022c589400d898a001c009800d001e0c7c00c801714ea2c2410b81b900da061c01f8b05076600540244017800e004c006800f0066012402a82cb063e006421080350036005c01b852501ba060c10b80c100e629ea00bc421076608b4136824f0da6005c4df8a8113322c8c59386c3064e086c0dc820f0ae2026429d84fc806f12fc58f40358842019a019c01306ad003e00c800f00462bf412a8b08801f0b2c011801906ae015417b81c7165603740b58b26801b003c020800c801f01040038013001e00640498205015900c65408063165900ae53e80631651004e009800709820c7c04583348027004c0034015810e056400d80891321004e18f808b00120d1a007c019154e29d4029814500460b4c0798b05040a020c5234007800e00540074007800e01740074007801e001c009802b044a022a015c00f000e0d54009c013034608744e540138026005610e8150802701241c08360800f003c00980150592001c14e868906a5004e0098033001d004e00780130056078c07a803904a500ae00781a3001e004c0468360802700c41a6400f801e0d1c03e808a801f003c01580130a5602440014013802600ae052802b006a003a015c2bf043600aa01ac0a500220c52018c21901d6077a007c00f006227f2015c02b060a0afc02d85eb009e102403780a880630294110400f801e00c40528aee8063003c1a3402580460a3c5a780d9048607c41fd400f80b2096c00780370026184417b802514fe15ec0648217043606dc0c280ab03360f7411e823700ca0dcc528402585ee107c03b84bf14f2265410d82be801f003c01a8075006200942bd80c9042e086c0db81850156010a018c00900aa008c0184035801200d2007c09501ea0104007825b01ea008c14b80550061025600480f5068d009e02a8026807313040878b22804f0d7c013837f00720412046c0e10091001e003836481130424523408780a6052a032c17105c5001e010800705660d0c03282de80ff000419e407b80be00041a6834680e70bc407b406989822d1a02fc09500be044c10c834680bf017c062811304320ac2030c0151349017e04a808b0226085c1f9405d898a2be202cc2cb012d011e212812c808701840ac403f83f619ba01ec0c5071a05e40fe812280630dfc0d6804880570c1400082ef08ee17ac2528409093a01fa012c0311531005e00b805880030f8400082bb0711003e53f800d897e29e2000c00d00020dec0898069037604ca006c03f0003002401e8009001a0f840008272801b00ac000800d001e010c561400f8056003400082e9004a0f8457680cb001e0a8c4ce8011014e0122012c02500020a7a012c02b00d200ac065800f000200940578049010e029a015c009005500c625f8a9680570004018802b07c22b5a015c02b008702d456a4031806200f6000803c80630004018804307c20e1a021c03100020a6a018c00107c6033429880b5030608140188a8f166600640564031800214c40668183040a0f8c0188019015a009201ec3e114360024000827a806f002414b4035968a12fc5a14031897e2cc2015c4c71585009625f8a8c80030004188805f16c100060668531000200ac188802507c601a41f08037006200d201bc001062203342988183052218441eb82fd02ea046c170808902f900c601b8030806b0334298822e806307ac04f8203055a0932012c073015d00060008025017e0f8401a80250002011c01e8019006100f60128001018500d600083e3074e03342988311030602c41eb83df0426082c044803d087a0172018c4c70171000602180250002000e0678a4480030094188803507c603341f08531009202f41eb83df00f618041e08459046a105c07281f90202000453884c7150e0064537400187c2009401880cd0a620f84000814501e2185c5b78629024e090c0f783f705220abc14680030002065c286835d05da028c04640bd87c60334298831103060f5c1ef8213041602f405d4073818e01ca068c35d0be902fe05f8622819f006451c40c3931e004456240478b8e011a018c0c302d2006401840c393ca00644f740b9861a2b4a023c6251581010e18283d705de010c0b84037850a087c15a824c804b009401b800b07c20c4a012c3e1018600dc189803701720f8c02383110a62012402a8025019a02b410281eb03de07c41218b4f051e06345a440c3828e00da05cc4c7006f0c4405c83e307c200dc02481c9014e030a05ec0cd06d200f402f40bb80ba06dc09540b987c20e22058c2ef07ae05c2034c2590c2200840ba8068815b047402440a786fa0702016c0fb0059024e16580a6812303140e5408987220bd2041c0c504fd00ee062803a80e314ac0ec403795c2033418880cb010608140248037140500761b685c880171324261800b00e22c02005c4c3162a007426384c30042002c5c28b20803b022404984c3003a13241648b4d002200544e183bd12dd02260498089019e00a4261801d0122059c4dd804900a20972049c08909861324049801d0122)) (q (ReplayFast.packedGroup 4 0x3340098029018a000c5528af3004a00240d88af080570e2456e832d005a0b2c28f8b8107420b44015402d95ca002456e8257153900ae0168ae300562b6456f832b153a015c13784210cfa1a04332848b147e00ec1008243003a049406f8078805b2b8c56c8adf15ca00b456e826d153900b600483228047008c01489ec80570c7c56c401d802a2afa008c01112f5004e18f8a72801f02dc13c814501a1002e009800b001e0134189801d01aa0732009c013004f00040124013802612e416486890575004e012809d0026073c00684c300362c745918b1f1376014420f85a7065e067c1ce4013818a082417484c3098e006c50180131641009626481208037130c0048b0c802f018451c400580f6001200ac05f0009004e007805516462c5458083eb14f2004c02289948027031402a818b00220094153400f813a001455f400d8a4a00b2003c1450b1a09e2002c005014a001a002c005000e02cc562400785b2001600280b5069a001400380b500022c1a003c07f000b001450080050026001c007800d002e0054034806315162a4c0258019008d005e00780050026001c00c8b0b002e086402481b3011d005e0028355001d0056006800f000a03d4034400f800a2bfc002800d00b22c6a006c245000b001c18f808b0442001c00c8005004e) (q (ReplayFast.packedGroup 3 0x2b840358071005e1304538872904862b6c185800f13d9001e000800b003a012456e8421001a2b940428ae907122b84038852b0982063c56d8ae307d6169c5388007000616040cc81ab060a00f440740078a562ba44f686ab028a001c3f4824302f207f40084017803e28fa009c001002900160008a4b00162b7a000c001016a0012000c17b004e000456d400380060822008c1ed0007000c06680148007000c0628a3e8007033410882a7018a000c00b80128007000c02480110027032401284c300360dbc53c40038026000a008c003002209dc009c0810049004615080c504d60044001802101ae0092001c31f0192) (ReplayFast.packedGroup 2 0x200540038009002603f40008293000a000c003c0250645000e02482cb0006130c5668af500320a04050832b163e037458e40038002012456c838900560fac4d98a710006008c0d88019003900160098049000a005c0058add0842001c006800b059214bc0c781d70712))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21158 : (runProg 6 (evenMask 217) (s21158,get4 s21158 0) p21158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h66 h67 h77 h82 h85 h89 h107 h116 h117 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u43 := (R u107 Z2189 107)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s21158 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5411,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u89 Z1343 89),(R (R Z7111 u21 21) u85 85),(R u89 Z1343 89),(R u89 Z1343 89)⟩,(R u48 Z2261 48),Z3337⟩,⟨⟨(R Z296 u66 66),Z5934,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1581 32),(R (R Z7342 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2456 48),Z3666⟩,⟨⟨Z565,(R (R Z6246 u21 21) u85 85),Z565,Z565⟩,⟨Z1845,(R (R (R Z7654 u21 21) u85 85) u116 116),Z1845,Z1845⟩,(R u119 Z2822 119),Z4536⟩,⟨⟨Z967,(R (R Z6758 u10 10) u116 116),Z967,Z967⟩,(R u48 Z2038 48),(R Z3104 u116 116),Z5143⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1419 32),(R Z7161 u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2313,Z3436⟩,⟨⟨(R Z352 u67 67),(R Z6034 u10 10),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1633 32),(R Z7418 u77 77),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2479 112),Z3758⟩,⟨⟨Z633,(R (R Z6380 u82 82) u116 116),Z633,Z633⟩,⟨(R Z1920 u117 117),(R (R (R Z7676 u21 21) u85 85) u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u113 Z2924 113),Z4812⟩,⟨⟨(R Z1119 u21 21),(R Z6884 u10 10),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2083,(R Z3156 u117 117),Z5192⟩⟩,⟨⟨⟨Z187,Z5743,Z187,Z187⟩,⟨(R u96 Z1458 96),(R Z7218 u10 10),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2349 48),Z3495⟩,⟨⟨Z405,(R Z6112 u77 77),Z405,Z405⟩,⟨(R u96 Z1655 96),(R Z7491 u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u51 (R u49 Z2578 49) 51),Z3842⟩,⟨⟨(R Z721 u77 77),(R (R Z6486 u21 21) u85 85),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1956,(R Z7806 u116 116),Z1956,Z1956⟩,Z2979,Z5057⟩,⟨⟨(R u32 Z1209 32),(R Z6995 u116 116),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2169,Z3207,Z5258⟩⟩,⟨⟨⟨Z247,Z5834,Z247,Z247⟩,⟨(R u96 Z1546 96),(R Z7267 u10 10),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2389 112),Z3619⟩,⟨⟨Z504,(R Z6170 u10 10),Z504,Z504⟩,⟨(R Z1760 u66 66),(R (R (R Z7572 u21 21) u85 85) u116 116),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R (R Z2759 u50 50) u53 53),Z3877⟩,⟨⟨(R Z774 u77 77),(R Z6656 u116 116),(R Z774 u77 77),(R Z774 u77 77)⟩,Z1992,Z3029,Z5087⟩,⟨⟨(R u89 Z1283 89),(R (R Z7076 u77 77) u116 116),(R u89 Z1283 89),(R u89 Z1283 89)⟩,(R u107 Z2229 107),(R u48 (R u32 Z3284 32) 48),Z5290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5459,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1381 u25 25),(R (R Z7116 u21 21) u85 85),(R Z1381 u25 25),(R Z1381 u25 25)⟩,(R u112 (R u107 Z2275 107) 112),Z3392⟩,⟨⟨Z309,Z5956,Z309,Z309⟩,⟨(R u96 Z1601 96),Z7362,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2462 48),Z3680⟩,⟨⟨Z593,(R (R (R Z6302 u21 21) u77 77) u85 85),Z593,Z593⟩,⟨(R Z1865 u116 116),(R (R Z7659 u21 21) u85 85),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z4720⟩,⟨⟨Z989,(R Z6804 u82 82),Z989,Z989⟩,(R u48 Z2047 48),Z3115,Z5147⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5679,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1430 32),(R Z7180 u10 10),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2327,Z3445⟩,⟨⟨Z359,(R Z6044 u77 77),Z359,Z359⟩,⟨(R u32 Z1642 32),(R (R (R Z7426 u21 21) u77 77) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2483 112),Z3762⟩,⟨⟨Z671,(R (R Z6404 u21 21) u85 85),Z671,Z671⟩,⟨Z1929,(R (R Z7685 u21 21) u85 85),Z1929,Z1929⟩,(R u113 Z2933 113),Z4900⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z6920 u21 21) u85 85),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),Z3164,Z5215⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5748,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u89 Z1499 89),(R (R (R Z7230 u10 10) u21 21) u85 85),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u48 Z2360 48),Z3533⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z6132,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7504 u21 21) u82 82) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u51 (R u49 Z2591 49) 51),Z3860⟩,⟨⟨Z737,Z6536,Z737,Z737⟩,⟨Z1960,(R Z7842 u116 116),Z1960,Z1960⟩,Z2988,Z5061⟩,⟨⟨(R u32 Z1218 32),(R (R Z7038 u10 10) u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2177,Z3234,Z5263⟩⟩,⟨⟨⟨Z267,Z5864,Z267,Z267⟩,⟨(R u96 Z1556 96),(R (R Z7281 u10 10) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2405 48),Z3637⟩,⟨⟨(R Z510 u66 66),(R (R (R Z6186 u10 10) u21 21) u85 85),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1765,(R (R Z7577 u21 21) u85 85),Z1765,Z1765⟩,Z2774,Z3881⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6680,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u119 Z2006 119),(R u107 Z3037 107),Z5101⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),(R (R Z7089 u82 82) u116 116),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,(R u107 Z2233 107),(R u112 (R u96 Z3310 96) 112),Z5305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5505,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1395,Z7138,Z1395,Z1395⟩,(R u112 Z2285 112),Z3397⟩,⟨⟨Z330,(R Z5974 u82 82),Z330,Z330⟩,⟨(R u96 Z1605 96),Z7378,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2471 48),Z3701⟩,⟨⟨Z616,(R (R Z6326 u77 77) u116 116),Z616,Z616⟩,⟨Z1871,(R (R Z7664 u21 21) u85 85),Z1871,Z1871⟩,(R Z2864 u55 55),Z4763⟩,⟨⟨Z1010,(R (R Z6820 u21 21) u85 85),Z1010,Z1010⟩,(R u112 Z2061 112),Z3134,Z5167⟩⟩,⟨⟨⟨Z152,Z5704,Z152,Z152⟩,⟨(R u96 Z1444 96),(R (R (R (R Z7190 u10 10) u21 21) u77 77) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2335,Z3452⟩,⟨⟨Z377,(R Z6078 u116 116),Z377,Z377⟩,⟨(R u96 Z1646 96),(R (R (R Z7431 u21 21) u77 77) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2508 113),Z3813⟩,⟨⟨(R Z694 u10 10),(R (R Z6454 u21 21) u85 85),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1937,(R Z7742 u116 116),Z1937,Z1937⟩,(R u113 (R u89 Z2939 89) 113),Z4916⟩,⟨⟨(R Z1147 u82 82),(R Z6952 u82 82),(R Z1147 u82 82),(R Z1147 u82 82)⟩,Z2136,Z3181,Z5224⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5760,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1521 32),(R (R (R Z7236 u10 10) u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2364 48),Z3566⟩,⟨⟨Z488,Z6144,Z488,Z488⟩,⟨Z1712,(R (R (R Z7510 u21 21) u82 82) u85 85),Z1712,Z1712⟩,Z2646,Z3864⟩,⟨⟨Z741,Z6566,Z741,Z741⟩,Z1969,Z2994,Z5066⟩,⟨⟨(R u96 Z1232 96),(R Z7046 u10 10),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2184,(R u119 Z3251 119),Z5267⟩⟩,⟨⟨⟨Z281,Z5868,Z281,Z281⟩,⟨(R u96 Z1561 96),(R (R Z7320 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2429 112),Z3651⟩,⟨⟨(R (R Z534 u9 9) u43 43),(R Z6208 u10 10),(R (R Z534 u9 9) u43 43),(R (R Z534 u9 9) u43 43)⟩,⟨Z1818,(R (R Z7644 u21 21) u85 85),Z1818,Z1818⟩,Z2778,Z3886⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6736 u21 21) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u119 Z2015 119),Z3054,Z5122⟩,⟨⟨Z1307,Z7098,Z1307,Z1307⟩,(R u107 Z2238 107),Z3321,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5583,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u89 Z1401 89),(R Z7146 u116 116),(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2305,Z3427⟩,⟨⟨(R Z347 u67 67),Z5998,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1628 32),Z7397,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2475 112),Z3708⟩,⟨⟨Z626,(R (R (R Z6354 u21 21) u82 82) u85 85),Z626,Z626⟩,⟨Z1899,(R (R Z7670 u21 21) u85 85),Z1899,Z1899⟩,(R u119 Z2870 119),Z4775⟩,⟨⟨(R Z1040 u116 116),(R (R Z6828 u21 21) u85 85),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u112 Z2070 112),(R Z3152 u117 117),Z5185⟩⟩,⟨⟨⟨Z161,Z5720,Z161,Z161⟩,⟨(R u96 Z1451 96),(R (R (R (R Z7203 u10 10) u21 21) u82 82) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R Z2344 u77 77),Z3460⟩,⟨⟨Z392,Z6092,Z392,Z392⟩,⟨(R u96 Z1650 96),(R Z7473 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2554 113),Z3829⟩,⟨⟨Z715,(R (R (R Z6470 u21 21) u85 85) u116 116),Z715,Z715⟩,⟨Z1951,(R Z7770 u116 116),Z1951,Z1951⟩,Z2962,Z5007⟩,⟨⟨(R u119 Z1192 119),(R (R Z6975 u21 21) u85 85),(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R Z2159 u10 10),Z3190,Z5242⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5810,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1532 32),(R (R Z7259 u10 10) u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2378 112),Z3615⟩,⟨⟨Z495,Z6152,Z495,Z495⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7568 u21 21) u85 85),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2749,Z3873⟩,⟨⟨Z747,Z6604,Z747,Z747⟩,Z1974,Z2998,Z5071⟩,⟨⟨(R u96 Z1242 96),(R Z7051 u10 10),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u107 Z2219 107),Z3264,Z5282⟩⟩,⟨⟨⟨Z289,Z5879,Z289,Z289⟩,⟨(R u32 Z1576 32),(R (R (R Z7337 u21 21) u85 85) u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 (R u107 Z2433 107) 112),Z3658⟩,⟨⟨(R u107 Z548 107),(R Z6222 u10 10),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1834,(R (R Z7650 u21 21) u85 85),Z1834,Z1834⟩,(R Z2782 u117 117),Z4172⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z6750 u10 10) u82 82),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R u119 Z2020 119),Z3077,Z5138⟩,⟨⟨(R u89 Z1336 89),Z7104,(R u89 Z1336 89),(R u89 Z1336 89)⟩,(R u48 Z2254 48),Z3328,Z5372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5414,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1359 u82 82),(R (R (R Z7112 u21 21) u85 85) u116 116),(R Z1359 u82 82),(R Z1359 u82 82)⟩,(R u112 (R u107 Z2269 107) 112),Z3339⟩,⟨⟨(R Z299 u66 66),Z5942,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1582 32),Z7355,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2457 48),Z3670⟩,⟨⟨(R Z588 u10 10),(R (R Z6248 u21 21) u85 85),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1846,(R (R Z7655 u21 21) u85 85),Z1846,Z1846⟩,(R u119 Z2823 119),Z4560⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6767 u21 21) u85 85),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u48 Z2039 48),Z3105,Z5144⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5652,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1420 32),(R (R Z7173 u10 10) u77 77),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2314,Z3437⟩,⟨⟨Z353,(R Z6036 u10 10),Z353,Z353⟩,⟨(R u32 Z1636 32),(R Z7420 u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2480 112),Z3759⟩,⟨⟨Z634,(R Z6390 u82 82),Z634,Z634⟩,⟨(R Z1922 u117 117),(R (R (R Z7677 u21 21) u85 85) u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u113 Z2927 113),Z4848⟩,⟨⟨Z1137,(R Z6886 u77 77),Z1137,Z1137⟩,(R (R (R Z2105 u9 9) u33 33) u43 43),(R Z3157 u117 117),Z5203⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5744,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1466,(R (R Z7221 u10 10) u116 116),Z1466,Z1466⟩,(R u48 Z2350 48),Z3496⟩,⟨⟨(R u65 Z434 65),(R Z6114 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1656 96),(R Z7493 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u51 (R u49 Z2579 49) 51),Z3848⟩,⟨⟨Z723,(R (R Z6488 u21 21) u85 85),Z723,Z723⟩,⟨Z1957,(R Z7807 u116 116),Z1957,Z1957⟩,Z2984,Z5058⟩,⟨⟨(R u32 Z1212 32),(R Z7003 u116 116),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2170,Z3208,Z5259⟩⟩,⟨⟨⟨Z261,Z5837,Z261,Z261⟩,⟨(R u96 Z1547 96),(R Z7269 u10 10),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2390 112),Z3620⟩,⟨⟨(R Z506 u66 66),(R (R Z6174 u10 10) u77 77),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R Z1761 u66 66),(R (R Z7573 u21 21) u85 85),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2771,Z3878⟩,⟨⟨Z775,(R Z6664 u116 116),Z775,Z775⟩,Z1999,(R u107 Z3031 107),Z5091⟩,⟨⟨(R u89 Z1284 89),(R Z7077 u77 77),(R u89 Z1284 89),(R u89 Z1284 89)⟩,(R u107 Z2230 107),(R u112 (R u96 Z3300 96) 112),Z5293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5480,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u89 Z1388 89),(R (R Z7117 u21 21) u85 85),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2279 112),Z3393⟩,⟨⟨Z310,Z5958,Z310,Z310⟩,⟨(R u96 Z1602 96),Z7370,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2465 48),Z3684⟩,⟨⟨Z594,(R (R (R Z6304 u21 21) u77 77) u85 85),Z594,Z594⟩,⟨Z1866,(R (R Z7660 u21 21) u85 85),Z1866,Z1866⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z4732⟩,⟨⟨Z992,Z6808,Z992,Z992⟩,(R u48 Z2048 48),Z3121,Z5152⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5686,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1431 32),(R (R Z7182 u10 10) u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2329,Z3446⟩,⟨⟨Z366,(R Z6046 u82 82),Z366,Z366⟩,⟨(R u96 Z1643 96),(R (R (R Z7427 u21 21) u77 77) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2484 112),Z3763⟩,⟨⟨Z679,(R Z6428 u116 116),Z679,Z679⟩,⟨Z1930,(R (R Z7686 u21 21) u85 85),Z1930,Z1930⟩,(R u113 (R u89 Z2934 89) 113),Z4903⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z6934 u21 21) u77 77) u85 85),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u107 Z2110 107),Z3165,Z5217⟩⟩,⟨⟨⟨Z194,Z5749,Z194,Z194⟩,⟨(R u89 Z1505 89),(R (R (R Z7231 u10 10) u21 21) u85 85),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u48 Z2361 48),Z3534⟩,⟨⟨(R u65 Z447 65),Z6134,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u51 Z2633 51),Z3861⟩,⟨⟨Z738,(R Z6548 u116 116),Z738,Z738⟩,Z1963,Z2989,Z5062⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7041 u10 10) u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2180,(R Z3235 u55 55),Z5264⟩⟩,⟨⟨⟨Z275,Z5865,Z275,Z275⟩,⟨(R u96 Z1557 96),(R (R (R Z7295 u21 21) u77 77) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2410 48),Z3639⟩,⟨⟨(R Z511 u66 66),(R (R (R Z6188 u10 10) u21 21) u85 85),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R (R Z1787 u33 33) u43 43),(R Z7606 u116 116),(R (R Z1787 u33 33) u43 43),(R (R Z1787 u33 33) u43 43)⟩,Z2775,Z3882⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6686,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u119 Z2009 119),(R u107 Z3041 107),Z5104⟩,⟨⟨(R u89 (R Z1304 u81 81) 89),(R Z7093 u82 82),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,(R u107 Z2235 107),Z3317,Z5306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5507,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u89 Z1397 89),(R Z7139 u116 116),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2286 112),Z3399⟩,⟨⟨Z334,(R (R Z5982 u21 21) u85 85),Z334,Z334⟩,⟨(R u96 Z1606 96),Z7382,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2472 112),Z3703⟩,⟨⟨Z617,(R (R Z6328 u77 77) u116 116),Z617,Z617⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7665 u21 21) u85 85),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R Z2865 u55 55),Z4767⟩,⟨⟨Z1021,(R (R Z6822 u21 21) u85 85),Z1021,Z1021⟩,(R u112 Z2064 112),Z3143,Z5173⟩⟩,⟨⟨⟨Z158,Z5706,Z158,Z158⟩,⟨(R u96 Z1445 96),(R (R Z7192 u10 10) u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2338,Z3454⟩,⟨⟨Z378,(R Z6080 u116 116),Z378,Z378⟩,⟨(R u96 Z1647 96),(R (R (R Z7432 u21 21) u77 77) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2509 113),Z3823⟩,⟨⟨Z695,(R (R Z6458 u21 21) u85 85),Z695,Z695⟩,⟨Z1943,Z7746,Z1943,Z1943⟩,Z2946,Z4926⟩,⟨⟨Z1148,(R (R Z6959 u21 21) u85 85),Z1148,Z1148⟩,Z2144,Z3182,Z5230⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5785,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1522 32),(R Z7249 u10 10),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2375 112),Z3572⟩,⟨⟨Z489,(R Z6146 u116 116),Z489,Z489⟩,⟨Z1723,(R Z7529 u82 82),Z1723,Z1723⟩,Z2648,Z3866⟩,⟨⟨Z742,Z6570,Z742,Z742⟩,Z1970,Z2995,Z5068⟩,⟨⟨(R u96 Z1236 96),(R (R Z7047 u10 10) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2185,(R u119 Z3252 119),Z5272⟩⟩,⟨⟨⟨Z282,Z5870,Z282,Z282⟩,⟨(R u32 Z1573 32),(R (R Z7333 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2430 112),Z3653⟩,⟨⟨(R (R Z538 u9 9) u43 43),(R (R Z6210 u10 10) u116 116),(R (R Z538 u9 9) u43 43),(R (R Z538 u9 9) u43 43)⟩,⟨Z1821,(R (R Z7645 u21 21) u85 85),Z1821,Z1821⟩,Z2779,Z4012⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6742 u116 116),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2016,Z3055,Z5127⟩,⟨⟨Z1325,Z7099,Z1325,Z1325⟩,(R u107 Z2239 107),Z3323,Z5362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5597,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u89 Z1402 89),Z7150,(R u89 Z1402 89),(R u89 Z1402 89)⟩,Z2310,Z3432⟩,⟨⟨(R Z348 u67 67),(R Z6006 u116 116),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1629 32),(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2476 112),Z3710⟩,⟨⟨Z627,(R (R (R Z6356 u21 21) u82 82) u85 85),Z627,Z627⟩,⟨Z1901,(R (R Z7671 u21 21) u85 85),Z1901,Z1901⟩,(R u119 Z2876 119),Z4779⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z6857 u116 116),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u112 Z2073 112),(R Z3153 u117 117),Z5186⟩⟩,⟨⟨⟨Z184,Z5724,Z184,Z184⟩,⟨(R u96 Z1452 96),(R (R Z7205 u10 10) u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z2345 u77 77),Z3462⟩,⟨⟨Z401,(R Z6102 u10 10),Z401,Z401⟩,⟨(R u96 Z1651 96),(R (R Z7474 u77 77) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2556 113),Z3830⟩,⟨⟨Z716,(R (R (R Z6472 u21 21) u85 85) u116 116),Z716,Z716⟩,⟨Z1953,Z7774,Z1953,Z1953⟩,(R (R Z2967 u50 50) u57 57),Z5028⟩,⟨⟨(R u119 Z1193 119),(R (R (R Z6976 u21 21) u85 85) u116 116),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R Z2162 u10 10),Z3192,Z5247⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1533 32),(R Z7263 u10 10),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2385 112),Z3616⟩,⟨⟨Z497,Z6160,Z497,Z497⟩,⟨Z1749,(R (R Z7569 u21 21) u85 85),Z1749,Z1749⟩,Z2750,Z3874⟩,⟨⟨Z749,(R Z6606 u116 116),Z749,Z749⟩,Z1976,Z2999,Z5072⟩,⟨⟨(R u96 Z1244 96),(R (R Z7056 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u107 Z2223 107),(R u48 (R u32 Z3274 32) 48),Z5283⟩⟩,⟨⟨⟨Z293,Z5883,Z293,Z293⟩,⟨(R u32 Z1578 32),(R (R Z7338 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 (R u107 Z2434 107) 112),Z3660⟩,⟨⟨(R u107 Z551 107),(R Z6224 u10 10),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1840,(R (R Z7651 u21 21) u85 85),Z1840,Z1840⟩,(R Z2784 u117 117),Z4212⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R (R Z6752 u10 10) u21 21) u85 85),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R u119 Z2022 119),Z3078,Z5139⟩,⟨⟨(R u89 Z1337 89),Z7105,(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u48 Z2255 48),Z3331,Z5381⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5417,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1360,(R (R Z7113 u21 21) u85 85),Z1360,Z1360⟩,(R u112 (R u107 Z2273 107) 112),Z3341⟩,⟨⟨Z300,Z5951,Z300,Z300⟩,⟨(R u96 Z1599 96),(R Z7356 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2458 48),Z3672⟩,⟨⟨Z590,(R Z6272 u116 116),Z590,Z590⟩,⟨Z1848,(R (R Z7657 u21 21) u85 85),Z1848,Z1848⟩,(R u119 Z2833 119),Z4576⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z6781 u21 21) u77 77) u85 85),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u48 Z2044 48),Z3108,Z5145⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5658,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1425 32),(R (R Z7174 u10 10) u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2315,Z3439⟩,⟨⟨Z354,Z6040,Z354,Z354⟩,⟨(R u32 Z1638 32),(R (R (R Z7424 u21 21) u77 77) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2481 112),Z3760⟩,⟨⟨(R Z643 u9 9),(R Z6394 u82 82),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R Z1923 u117 117),(R (R Z7680 u21 21) u85 85),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u113 (R u89 Z2928 89) 113),Z4854⟩,⟨⟨Z1141,(R (R (R Z6905 u10 10) u21 21) u85 85),Z1141,Z1141⟩,(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),Z3158,Z5211⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5745,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1476,(R (R (R Z7228 u10 10) u21 21) u85 85),Z1476,Z1476⟩,(R u48 Z2351 48),Z3509⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z6120,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u96 Z1657 96),(R (R (R Z7502 u21 21) u82 82) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u51 (R u49 Z2589 49) 51),Z3854⟩,⟨⟨Z735,(R (R Z6490 u21 21) u85 85),Z735,Z735⟩,⟨Z1958,Z7817,Z1958,Z1958⟩,Z2985,Z5059⟩,⟨⟨(R u32 Z1215 32),Z7019,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2171,Z3210,Z5260⟩⟩,⟨⟨⟨Z262,Z5849,Z262,Z262⟩,⟨(R u96 Z1548 96),(R Z7270 u10 10),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2403 48),Z3632⟩,⟨⟨(R Z507 u66 66),(R (R Z6176 u10 10) u77 77),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1762 u66 66),(R (R Z7575 u21 21) u85 85),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2772,Z3879⟩,⟨⟨Z777,(R Z6666 u116 116),Z777,Z777⟩,(R Z2002 u55 55),Z3032,Z5097⟩,⟨⟨(R u89 Z1292 89),(R Z7082 u82 82),(R u89 Z1292 89),(R u89 Z1292 89)⟩,(R u107 Z2231 107),(R u112 (R u96 Z3306 96) 112),Z5303⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z5493,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u89 Z1390 89),(R Z7131 u116 116),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u112 Z2280 112),Z3394⟩,⟨⟨Z322,(R Z5962 u10 10),Z322,Z322⟩,⟨(R u96 Z1603 96),(R Z7371 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2466 48),Z3697⟩,⟨⟨Z612,(R Z6316 u77 77),Z612,Z612⟩,⟨(R Z1869 u116 116),(R (R (R Z7661 u21 21) u85 85) u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z4751⟩,⟨⟨Z993,Z6813,Z993,Z993⟩,(R u48 Z2050 48),(R (R Z3130 u53 53) u57 57),Z5160⟩⟩,⟨⟨⟨Z141,Z5692,Z141,Z141⟩,⟨(R u32 Z1432 32),(R Z7183 u10 10),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2332,Z3447⟩,⟨⟨Z372,(R (R Z6054 u21 21) u85 85),Z372,Z372⟩,⟨(R u96 Z1644 96),(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2485 112),Z3764⟩,⟨⟨Z680,Z6442,Z680,Z680⟩,⟨Z1931,(R (R Z7687 u21 21) u85 85),Z1931,Z1931⟩,(R u113 Z2936 113),Z4904⟩,⟨⟨(R Z1145 u85 85),(R Z6939 u77 77),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u107 Z2113 107),Z3179,Z5219⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5750,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R (R (R Z7232 u10 10) u21 21) u85 85) u116 116),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u48 Z2362 48),Z3542⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z6138,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u51 Z2638 51),Z3862⟩,⟨⟨Z739,Z6552,Z739,Z739⟩,Z1966,Z2990,Z5064⟩,⟨⟨(R u32 Z1221 32),(R Z7044 u10 10),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2182,(R Z3236 u55 55),Z5265⟩⟩,⟨⟨⟨Z276,Z5866,Z276,Z276⟩,⟨(R u96 Z1558 96),(R Z7300 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2411 48),Z3641⟩,⟨⟨Z512,(R Z6196 u10 10),Z512,Z512⟩,⟨(R u107 Z1796 107),Z7610,(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2776,Z3884⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6717 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2010,(R u107 Z3044 107),Z5110⟩,⟨⟨(R u89 (R Z1305 u81 81) 89),(R (R Z7095 u21 21) u85 85),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,(R u107 Z2236 107),Z3318,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5508,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u89 Z1398 89),Z7142,(R u89 Z1398 89),(R u89 Z1398 89)⟩,(R u112 Z2287 112),Z3424⟩,⟨⟨Z336,Z5992,Z336,Z336⟩,⟨(R u96 Z1607 96),(R Z7386 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2473 112),Z3704⟩,⟨⟨Z621,(R Z6340 u77 77),Z621,Z621⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R (R Z7667 u21 21) u85 85) u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2866,Z4769⟩,⟨⟨Z1023,(R (R (R Z6823 u21 21) u85 85) u116 116),Z1023,Z1023⟩,(R u112 Z2065 112),Z3147,Z5183⟩⟩,⟨⟨⟨Z159,Z5707,Z159,Z159⟩,⟨(R u96 Z1446 96),(R (R (R Z7196 u10 10) u77 77) u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2342,Z3455⟩,⟨⟨Z379,Z6084,Z379,Z379⟩,⟨(R u96 Z1648 96),(R (R (R Z7433 u21 21) u77 77) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z3827⟩,⟨⟨(R Z697 u10 10),(R (R Z6460 u21 21) u85 85),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1948,(R Z7758 u116 116),Z1948,Z1948⟩,Z2958,Z4932⟩,⟨⟨(R Z1173 u55 55),Z6966,(R Z1173 u55 55),(R Z1173 u55 55)⟩,Z2153,Z3184,Z5233⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5788,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1523 32),(R Z7257 u10 10),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2376 112),Z3613⟩,⟨⟨Z491,(R Z6148 u116 116),Z491,Z491⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7540 u82 82) u116 116),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2734,Z3868⟩,⟨⟨Z743,(R Z6580 u116 116),Z743,Z743⟩,Z1971,Z2996,Z5069⟩,⟨⟨(R u96 Z1238 96),(R Z7048 u10 10),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2188,(R u119 Z3255 119),Z5278⟩⟩,⟨⟨⟨Z283,Z5871,Z283,Z283⟩,⟨(R u32 Z1574 32),(R (R Z7334 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2431 112),Z3654⟩,⟨⟨(R u107 Z542 107),(R (R Z6212 u10 10) u116 116),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1822,(R (R (R Z7646 u21 21) u85 85) u116 116),Z1822,Z1822⟩,Z2780,Z4124⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6748 u10 10),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u119 Z2017 119),Z3056,Z5133⟩,⟨⟨(R (R Z1330 u10 10) u25 25),Z7100,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R u107 Z2240 107),Z3324,Z5368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5603,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1403,(R Z7152 u116 116),Z1403,Z1403⟩,Z2311,Z3433⟩,⟨⟨(R Z349 u67 67),(R Z6008 u116 116),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1631 32),(R (R (R Z7411 u21 21) u77 77) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u112 Z2477 112),Z3715⟩,⟨⟨Z628,(R Z6370 u82 82),Z628,Z628⟩,⟨Z1906,(R (R (R Z7673 u21 21) u85 85) u116 116),Z1906,Z1906⟩,(R Z2892 u116 116),Z4782⟩,⟨⟨Z1095,Z6861,Z1095,Z1095⟩,(R u112 Z2074 112),Z3154,Z5189⟩⟩,⟨⟨⟨Z185,Z5727,Z185,Z185⟩,⟨(R u96 Z1456 96),(R (R (R Z7209 u10 10) u82 82) u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R Z2346 u77 77),Z3465⟩,⟨⟨Z403,(R Z6104 u10 10),Z403,Z403⟩,⟨(R u96 Z1653 96),(R (R Z7476 u77 77) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2574 u82 82) u116 116),Z3831⟩,⟨⟨(R Z719 u77 77),(R (R Z6476 u21 21) u85 85),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1954,(R Z7776 u116 116),Z1954,Z1954⟩,(R (R Z2971 u50 50) u57 57),Z5053⟩,⟨⟨(R u119 Z1194 119),(R (R Z6980 u21 21) u85 85),(R u119 Z1194 119),(R u119 Z1194 119)⟩,Z2164,Z3202,Z5253⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5815,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1534 32),(R Z7264 u10 10),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2387 112),Z3617⟩,⟨⟨Z498,Z6164,Z498,Z498⟩,⟨Z1750,(R (R Z7570 u21 21) u85 85),Z1750,Z1750⟩,Z2754,Z3875⟩,⟨⟨(R Z772 u77 77),(R Z6608 u116 116),(R Z772 u77 77),(R Z772 u77 77)⟩,Z1977,(R u51 Z3004 51),Z5077⟩,⟨⟨(R u96 Z1245 96),(R Z7069 u77 77),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u107 Z2224 107),(R u48 (R u32 Z3280 32) 48),Z5284⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z5887 u10 10),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1579 32),(R (R Z7340 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2436 112),Z3661⟩,⟨⟨(R u107 Z557 107),(R Z6228 u10 10),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1843,(R (R Z7652 u21 21) u85 85),Z1843,Z1843⟩,(R Z2785 u117 117),Z4216⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6754 u10 10),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z2025,Z3101,Z5140⟩,⟨⟨(R u89 Z1339 89),(R (R Z7108 u21 21) u85 85),(R u89 Z1339 89),(R u89 Z1339 89)⟩,(R u48 Z2259 48),Z3333,Z5389⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5453,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1380,(R (R Z7115 u21 21) u85 85),Z1380,Z1380⟩,(R u112 (R u107 Z2274 107) 112),Z3385⟩,⟨⟨Z308,Z5954,Z308,Z308⟩,⟨(R u96 Z1600 96),Z7360,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2461 48),Z3677⟩,⟨⟨(R Z591 u10 10),Z6284,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1851,(R (R Z7658 u21 21) u85 85),Z1851,Z1851⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z4620⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6793 u82 82),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u48 Z2045 48),Z3109,Z5146⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5671,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1426 32),(R (R (R Z7176 u10 10) u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2326,Z3443⟩,⟨⟨Z356,(R Z6042 u77 77),Z356,Z356⟩,⟨(R u32 Z1640 32),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2482 112),Z3761⟩,⟨⟨(R Z644 u9 9),(R (R Z6402 u21 21) u85 85),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1924,(R (R Z7681 u21 21) u85 85),Z1924,Z1924⟩,(R u113 Z2930 113),Z4875⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6908 u10 10),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3163,Z5213⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5746,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1482,(R (R (R Z7229 u10 10) u21 21) u85 85),Z1482,Z1482⟩,(R u48 Z2352 48),Z3528⟩,⟨⟨(R u65 Z441 65),(R (R Z6122 u21 21) u85 85),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1658 96),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u51 (R u49 Z2590 49) 51),Z3859⟩,⟨⟨Z736,(R (R Z6492 u21 21) u85 85),Z736,Z736⟩,⟨Z1959,(R Z7821 u116 116),Z1959,Z1959⟩,Z2987,Z5060⟩,⟨⟨(R u32 Z1216 32),(R Z7025 u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2172,(R Z3233 u55 55),Z5261⟩⟩,⟨⟨⟨Z263,Z5852,Z263,Z263⟩,⟨(R u96 Z1549 96),(R (R Z7272 u10 10) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2404 48),Z3635⟩,⟨⟨(R Z509 u66 66),(R (R Z6178 u10 10) u82 82),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R Z1763 u66 66),(R (R Z7576 u21 21) u85 85),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2773,Z3880⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6668 u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2004,(R u107 Z3035 107),Z5100⟩,⟨⟨(R u89 (R Z1301 u81 81) 89),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,(R u107 Z2232 107),(R u112 (R u96 Z3309 96) 112),Z5304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5501,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1394,Z7135,Z1394,Z1394⟩,(R u112 Z2281 112),Z3395⟩,⟨⟨Z326,(R Z5970 u77 77),Z326,Z326⟩,⟨(R u96 Z1604 96),Z7375,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2468 48),Z3699⟩,⟨⟨Z614,(R Z6320 u77 77),Z614,Z614⟩,⟨(R Z1870 u116 116),(R (R Z7662 u21 21) u85 85),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2840,Z4757⟩,⟨⟨Z1005,(R (R Z6819 u21 21) u85 85),Z1005,Z1005⟩,(R u112 Z2058 112),Z3132,Z5164⟩⟩,⟨⟨⟨Z146,Z5701,Z146,Z146⟩,⟨(R u96 Z1440 96),(R Z7185 u10 10),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2333,Z3451⟩,⟨⟨Z375,(R (R Z6056 u21 21) u85 85),Z375,Z375⟩,⟨(R u96 Z1645 96),(R (R (R Z7429 u21 21) u77 77) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2487 112),Z3810⟩,⟨⟨(R Z693 u10 10),Z6448,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1934,(R Z7735 u116 116),Z1934,Z1934⟩,(R u113 (R u89 Z2937 89) 113),Z4910⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R (R Z6947 u21 21) u82 82) u85 85),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,Z2134,Z3180,Z5220⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5751,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1520 32),(R (R (R Z7235 u10 10) u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2363 48),Z3564⟩,⟨⟨Z486,Z6142,Z486,Z486⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7507 u21 21) u82 82) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2645,Z3863⟩,⟨⟨Z740,Z6560,Z740,Z740⟩,Z1968,Z2993,Z5065⟩,⟨⟨(R u96 Z1229 96),(R Z7045 u10 10),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2183,(R u119 Z3248 119),Z5266⟩⟩,⟨⟨⟨Z277,Z5867,Z277,Z277⟩,⟨(R u96 Z1559 96),(R Z7318 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 (R u107 Z2428 107) 112),Z3642⟩,⟨⟨Z518,(R Z6202 u10 10),Z518,Z518⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7643 u21 21) u85 85),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2777,Z3885⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6725 u116 116),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2014,(R Z3047 u115 115),Z5116⟩,⟨⟨(R u89 (R Z1306 u81 81) 89),Z7097,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,(R u107 Z2237 107),Z3319,Z5309⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5537,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u89 Z1400 89),Z7143,(R u89 Z1400 89),(R u89 Z1400 89)⟩,Z2295,Z3425⟩,⟨⟨Z342,Z5996,Z342,Z342⟩,⟨(R u32 Z1627 32),(R Z7387 u116 116),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2474 112),Z3706⟩,⟨⟨Z622,(R Z6344 u77 77),Z622,Z622⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7668 u21 21) u85 85),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u119 Z2869 119),Z4773⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z6827 u21 21) u85 85),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R u112 Z2067 112),Z3150,Z5184⟩⟩,⟨⟨⟨Z160,Z5712,Z160,Z160⟩,⟨(R u96 Z1450 96),(R (R Z7199 u10 10) u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R Z2343 u77 77),Z3456⟩,⟨⟨Z380,Z6090,Z380,Z380⟩,⟨(R u96 Z1649 96),(R Z7471 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2553 113),Z3828⟩,⟨⟨Z714,(R (R Z6462 u21 21) u85 85),Z714,Z714⟩,⟨Z1950,Z7768,Z1950,Z1950⟩,Z2959,Z5001⟩,⟨⟨(R u119 Z1181 119),(R (R Z6972 u21 21) u85 85),(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R Z2158 u10 10),Z3189,Z5236⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5801,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1531 32),(R Z7258 u10 10),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2377 112),Z3614⟩,⟨⟨Z492,Z6150,Z492,Z492⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7544 u82 82),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z2748,Z3871⟩,⟨⟨Z744,Z6600,Z744,Z744⟩,Z1972,Z2997,Z5070⟩,⟨⟨(R u96 Z1241 96),(R Z7050 u10 10),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u107 Z2217 107),Z3260,Z5280⟩⟩,⟨⟨⟨Z288,Z5872,Z288,Z288⟩,⟨(R u32 Z1575 32),(R (R Z7336 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 (R u107 Z2432 107) 112),Z3656⟩,⟨⟨(R u107 Z545 107),(R Z6216 u10 10),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1828,(R (R Z7649 u21 21) u85 85),Z1828,Z1828⟩,(R Z2781 u117 117),Z4148⟩,⟨⟨Z894,(R (R Z6749 u10 10) u77 77),Z894,Z894⟩,(R u119 Z2019 119),Z3075,Z5137⟩,⟨⟨(R Z1333 u10 10),(R Z7101 u116 116),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u107 Z2241 107),Z3327,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5624,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1411,(R Z7160 u116 116),Z1411,Z1411⟩,Z2312,Z3434⟩,⟨⟨(R Z351 u67 67),Z6030,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1632 32),(R Z7414 u77 77),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2478 112),Z3756⟩,⟨⟨Z632,(R (R Z6378 u82 82) u116 116),Z632,Z632⟩,⟨(R Z1918 u117 117),(R (R (R Z7675 u21 21) u85 85) u116 116),(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R u113 Z2921 113),Z4811⟩,⟨⟨Z1114,(R Z6872 u116 116),Z1114,Z1114⟩,Z2079,(R Z3155 u117 117),Z5191⟩⟩,⟨⟨⟨Z186,Z5733,Z186,Z186⟩,⟨(R u96 Z1457 96),(R (R (R Z7215 u10 10) u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R Z2347 u77 77),Z3488⟩,⟨⟨Z404,(R Z6110 u77 77),Z404,Z404⟩,⟨(R u96 Z1654 96),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u51 (R u49 Z2577 49) 51),Z3832⟩,⟨⟨(R Z720 u77 77),(R (R Z6482 u21 21) u85 85),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1955,(R Z7785 u116 116),Z1955,Z1955⟩,Z2978,Z5056⟩,⟨⟨(R Z1195 u85 85),(R (R Z6981 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2167,Z3206,Z5257⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z5816,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1535 32),(R (R Z7266 u10 10) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2388 112),Z3618⟩,⟨⟨Z501,Z6168,Z501,Z501⟩,⟨Z1755,(R (R Z7571 u21 21) u85 85),Z1755,Z1755⟩,(R (R Z2757 u50 50) u53 53),Z3876⟩,⟨⟨(R Z773 u77 77),Z6620,(R Z773 u77 77),(R Z773 u77 77)⟩,Z1990,Z3026,Z5083⟩,⟨⟨(R u89 Z1281 89),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u107 Z2226 107),(R u48 (R u32 Z3283 32) 48),Z5287⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z5930 u116 116),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1580 32),(R (R Z7341 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2437 112),Z3665⟩,⟨⟨(R Z559 u67 67),(R Z6230 u10 10),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1844,(R (R Z7653 u21 21) u85 85),Z1844,Z1844⟩,(R u119 Z2821 119),Z4512⟩,⟨⟨Z936,(R Z6756 u10 10),Z936,Z936⟩,(R u48 Z2035 48),(R Z3103 u116 116),Z5141⟩,⟨⟨(R u89 Z1340 89),(R (R Z7109 u21 21) u85 85),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u48 Z2260 48),Z3335,Z5410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21158 ok21158)
