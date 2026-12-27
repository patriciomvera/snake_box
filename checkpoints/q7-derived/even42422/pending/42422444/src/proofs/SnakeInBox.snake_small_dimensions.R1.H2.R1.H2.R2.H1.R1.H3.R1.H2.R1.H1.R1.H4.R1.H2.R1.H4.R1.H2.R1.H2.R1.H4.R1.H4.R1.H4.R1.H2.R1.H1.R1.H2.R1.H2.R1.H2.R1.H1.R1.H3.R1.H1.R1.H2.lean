import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s26984 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827140340645946) (lf 57349) (lf 57349)) (node (lf 34638307680279) (lf 891794094777729044) (lf 34638307680279) (lf 34638307680279)) (node (lf 8389369885) (lf 9224480037820018114642) (lf 8389369885) (lf 8389369885)) (lf 3539273)) (node (node (lf 82209907429036952849072136) (lf 1135026965952036954) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091067) (lf 882787994900414486) (lf 16980091067) (lf 16980091067)) (lf 9298240007368016167116) (lf 3441023)) (node (node (lf 1279072873855819796) (lf 1098993765584617505) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 1646665) (lf 945864778902454308) (lf 1646665) (lf 1646665)) (lf 69827377979451) (lf 954852741669879836)) (node (node (lf 12684992683) (lf 891787499989942280) (lf 12684992683) (lf 12684992683)) (node (lf 64327135043605) (lf 882798992432857130) (lf 64327135043605) (lf 64327135043605)) (lf 3457297) (lf 900814494413422636))) (node (node (node (lf 4764852231) (lf 963880284506996808) (lf 4764852231) (lf 4764852231)) (node (lf 3825655849) (lf 765693303869227028) (lf 3825655849) (lf 3825655849)) (lf 1876131) (lf 3424597)) (node (node (lf 117110136316053) (lf 7822338307344378200092) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243487) (lf 82470351814678) (lf 4228243487) (lf 4228243487)) (lf 111225898279994892218925104) (lf 954852740864573456)) (node (node (lf 104464276177038) (lf 7748299118475156291592) (lf 104464276177038) (lf 104464276177038)) (node (lf 1486237360156401674) (lf 909820588183601190) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 68727732084845) (lf 878300893987373086)) (node (node (lf 11745452175) (lf 666610817155891214) (lf 11745452175) (lf 11745452175)) (node (lf 65427317907539) (lf 945863679390810162) (lf 65427317907539) (lf 65427317907539)) (lf 3473693) (lf 900815593925050414))) (node (node (node (lf 109962438312073) (lf 1144026468625399884) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416524441) (lf 882786897804951572) (lf 12416524441) (lf 12416524441)) (lf 8121032745) (lf 3309933)) (node (node (lf 100066162573463) (lf 7896107283534492270646) (lf 100066162573463) (lf 100066162573463)) (node (lf 96718788214909369626001440) (lf 9002956946363166375958) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 139104664330421) (lf 878300893584719896)) (node (node (lf 3154436103) (lf 74770146426888) (lf 3154436103) (lf 3154436103)) (node (lf 15906480331) (lf 909834881834975270) (lf 15906480331) (lf 15906480331)) (lf 2089087) (lf 1144003926154002462)) (node (node (lf 16174686383) (lf 945833992576614414) (lf 16174686383) (lf 16174686383)) (node (lf 1108003719927611542) (lf 1108019656671526962) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522857) (lf 837768497676632116))) (node (node (node (lf 43432789811215) (lf 1117009266760155220) (lf 43432789811215) (lf 43432789811215)) (node (lf 16845856939) (lf 1098959680724336660) (lf 16845856939) (lf 16845856939)) (lf 1941613) (lf 3506553)) (node (node (lf 12416393367) (lf 3355754529) (lf 12416393367) (lf 12416393367)) (node (lf 1459212463857246212) (lf 1098971775351734308) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 139654621749462) (lf 1080953530968047640)) (node (node (lf 1400875) (lf 1107960283042988040) (lf 1400875) (lf 1400875)) (node (lf 5436448785) (lf 115455700910118) (lf 5436448785) (lf 5436448785)) (lf 3227907) (lf 954855490918711336)) (node (node (lf 64324987412517) (lf 9076743918260092289038) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357961290) (lf 9076743949046417866822) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3391803) (lf 837769597188259894)))) (node (node (node (node (lf 1409359877) (lf 963872585778118714) (lf 1409359877) (lf 1409359877)) (node (lf 65424633258007) (lf 1098959680723779604) (lf 65424633258007) (lf 65424633258007)) (lf 6376087583) (lf 3293515)) (node (node (lf 11879456905) (lf 1135043456478969976) (lf 11879456905) (lf 11879456905)) (node (lf 12684992669) (lf 1062931982679588886) (lf 12684992669) (lf 12684992669)) (lf 17114734799) (lf 878285499884830736)) (node (node (lf 1286293) (lf 6272532570977943535624) (lf 1286293) (lf 1286293)) (node (lf 44535120437257) (lf 1126008766681628708) (lf 44535120437257) (lf 44535120437257)) (lf 1702429936701104186) (lf 981891931620196380)) (node (node (lf 1062952877965025450) (lf 9002920909869565952008) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14295916741) (lf 7748524317148222898218) (lf 14295916741) (lf 14295916741)) (lf 3277077) (lf 954857689941966892))) (node (node (node (lf 1122313) (lf 1117002669690388552) (lf 1122313) (lf 1122313)) (node (lf 3825639449) (lf 8707628896098669903892) (lf 3825639449) (lf 3825639449)) (lf 128658162860194) (lf 3391835)) (node (node (lf 116560313385109) (lf 7379517371482252951582) (lf 116560313385109) (lf 116560313385109)) (node (lf 12819325103) (lf 7748515298953851863062) (lf 12819325103) (lf 12819325103)) (lf 68727597867093) (lf 1134996725959720976)) (node (node (lf 270353) (lf 675614713312362504) (lf 270353) (lf 270353)) (node (lf 1053962173263995074) (lf 1098971775351734310) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 114852675792889672658288700) (lf 900809546275553310)) (node (node (lf 3288719405) (lf 675618011981463566) (lf 3288719405) (lf 3288719405)) (node (lf 65426780905495) (lf 909835981346619442) (lf 65426780905495) (lf 65426780905495)) (lf 3440927) (lf 954870335063883822))) (node (node (node (lf 5033517067) (lf 963883583041880142) (lf 5033517067) (lf 5033517067)) (node (lf 1531963) (lf 9224254823753788719124) (lf 1531963) (lf 1531963)) (lf 62129453998121) (lf 3506545)) (node (node (lf 1253401) (lf 1107960283781840904) (lf 1253401) (lf 1253401)) (node (lf 1548473) (lf 9224470997635414523926) (lf 1548473) (lf 1548473)) (lf 1135041811574325428) (lf 878304192119652376)) (node (node (lf 26940786663461) (lf 945830694041714696) (lf 26940786663461) (lf 26940786663461)) (node (lf 43435743043599) (lf 1098986069003108390) (lf 43435743043599) (lf 43435743043599)) (lf 14093889002893308837950) (lf 878297596123529256)) (node (node (lf 11879653521) (lf 891790796242960398) (lf 11879653521) (lf 11879653521)) (node (lf 1761433) (lf 7748524331441874059332) (lf 1761433) (lf 1761433)) (lf 3309867) (lf 918841538447507508))) (node (node (node (lf 81605370723245044522893318) (lf 1144030866671910996) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4094124077) (lf 9076897043945958047764) (lf 4094124077) (lf 4094124077)) (lf 68726792233005) (lf 3244411)) (node (node (lf 12416393353) (lf 115454224154657) (lf 12416393353) (lf 12416393353)) (node (lf 1026937276964839618) (lf 111055640870948) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 139654554370230) (lf 1144003925751349272)) (node (node (lf 1342104577746755594) (lf 7305676339897124077576) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1728595) (lf 134148204068902) (lf 1728595) (lf 1728595)) (lf 3326211) (lf 981877088682983464)) (node (node (lf 134702591025301) (lf 9076897040647423164430) (lf 134702591025301) (lf 134702591025301)) (node (lf 16846119123) (lf 1107994367903989830) (lf 16846119123) (lf 16846119123)) (lf 3440961) (lf 927841589735833654)))) (node (node (node (node (lf 4630683653) (lf 1135009371618508858) (lf 4630683653) (lf 4630683653)) (node (lf 135802102669463) (lf 882786895388786708) (lf 135802102669463) (lf 135802102669463)) (lf 8523604047) (lf 3359055)) (node (node (lf 46731190542357) (lf 6420151563962208682000) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 765694403380854806) (lf 1564735) (lf 1564735)) (lf 139654084772046) (lf 774708755769425936)) (node (node (lf 10551816850933027094542) (lf 9002650693891923230728) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 110514274869385) (lf 135247849914404) (lf 110514274869385) (lf 110514274869385)) (lf 140204713140411) (lf 1135014318951071772)) (node (node (lf 25841409253391) (lf 1098953083654569992) (lf 25841409253391) (lf 25841409253391)) (node (lf 117112149942421) (lf 9224263843047671382058) (lf 117112149942421) (lf 117112149942421)) (lf 3408153) (lf 981891932693938220))) (node (node (node (lf 40134926016521) (lf 1144024269602144328) (lf 40134926016521) (lf 40134926016521)) (node (lf 8120639513) (lf 945837291111596052) (lf 8120639513) (lf 8120639513)) (lf 974953) (lf 3408225)) (node (node (lf 47830836387863) (lf 7822230229749414133804) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292319) (lf 7748524306153106620438) (lf 12819292319) (lf 12819292319)) (lf 1675407239156768852) (lf 878288798956634136)) (node (node (lf 1315075283132653572) (lf 7231799291609604079624) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 59928820162635) (lf 108856349179942) (lf 59928820162635) (lf 59928820162635)) (lf 139105067245757) (lf 954852741804097566)) (node (node (lf 3288703017) (lf 891790796242845710) (lf 3288703017) (lf 3288703017)) (node (lf 16577650899) (lf 111057654333490) (lf 16577650899) (lf 16577650899)) (lf 3227941) (lf 1080959579020197934))) (node (node (node (lf 13758734493) (lf 1135020368882270286) (lf 13758734493) (lf 13758734493)) (node (lf 11585104751533025091634) (lf 9076689878363098628116) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 15906726091) (lf 3309941)) (node (node (lf 10330428900450345598996) (lf 1098959680723755028) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1614019) (lf 107756703236132) (lf 1614019) (lf 1614019)) (lf 66528440148023) (lf 918841536568459288)) (node (node (lf 57727112224777) (lf 1125974681820889096) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197967) (lf 945864778902454310) (lf 13893197967) (lf 13893197967)) (lf 17114783935) (lf 878301994170105896)) (node (node (lf 32439284441139) (lf 882783599270068238) (lf 32439284441139) (lf 32439284441139)) (node (lf 2040009) (lf 9224263857341322543172) (lf 2040009) (lf 2040009)) (lf 3227955) (lf 963869287243235380))) (node (node (node (lf 113811198828687) (lf 1080981571400237142) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074909) (lf 82466727821334) (lf 4094074909) (lf 4094074909)) (lf 139104396091627) (lf 3391869)) (node (node (lf 14698373277) (lf 93465468026913) (lf 14698373277) (lf 14698373277)) (node (lf 5839069255) (lf 134148203626532) (lf 5839069255) (lf 5839069255)) (lf 13872528070710259417144) (lf 756694358065217564)) (node (node (lf 1053937981860438178) (lf 891787497708077064) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 185823505596499) (lf 1126034055449444390) (lf 185823505596499) (lf 185823505596499)) (lf 3482023) (lf 1134999476013858856)) (node (node (lf 134152768102548) (lf 7231799298206673846292) (lf 134152768102548) (lf 134152768102548)) (node (lf 6241869901) (lf 9224480031222948347974) (lf 6241869901) (lf 6241869901)) (lf 3547567) (lf 963877534855512118)))) (node (node (node (node (lf 2617319431) (lf 927851485340483656) (lf 2617319431) (lf 2617319431)) (node (lf 135252279746710) (lf 81370840088596) (lf 135252279746710) (lf 135252279746710)) (lf 778321) (lf 3277139)) (node (node (lf 10182836931263069331460) (lf 7822131139562495524888) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8523341883) (lf 9076563778673043652630) (lf 8523341883) (lf 8523341883)) (lf 1974385) (lf 819744752043212816)) (node (node (lf 86441664369572614550765582) (lf 666607514191822856) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1663051) (lf 1126035154961088548) (lf 1663051) (lf 1663051)) (lf 1144052860663447738) (lf 878296495940796446)) (node (node (lf 11879702699) (lf 9224470989938833129480) (lf 11879702699) (lf 11879702699)) (node (lf 16443416725) (lf 1098971775352242218) (lf 16443416725) (lf 16443416725)) (lf 3522841) (lf 1144008874291871788))) (node (node (node (lf 110512261177481) (lf 963882483530252364) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622839) (lf 1107966880112853012) (lf 16711622839) (lf 16711622839)) (lf 974887) (lf 3514795)) (node (node (lf 47832447049751) (lf 9298113870836938735660) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325151) (lf 7748542320551616135190) (lf 17114325151) (lf 17114325151)) (lf 139104933028053) (lf 878296495538143256)) (node (node (lf 3154452519) (lf 9002686722688942260232) (lf 3154452519) (lf 3154452519)) (node (lf 12249052440094493458500) (lf 134148203626534) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 1139548161054703804) (lf 981874339568369694)) (node (node (lf 7583703057) (lf 765690004797440014) (lf 7583703057) (lf 7583703057)) (node (lf 16577650839) (lf 129749620686898) (lf 16577650839) (lf 16577650839)) (lf 3211559) (lf 1135014320159031342))) (node (node (node (lf 112161730035856) (lf 981901277938794580) (lf 112161730035856) (lf 112161730035856)) (node (lf 16845873339) (lf 8707809040083765051412) (lf 16845873339) (lf 16845873339)) (lf 1925291) (lf 3408249)) (node (node (lf 101715094462613) (lf 82470351675414) (lf 101715094462613) (lf 101715094462613)) (node (lf 1613893) (lf 135247849373732) (lf 1613893) (lf 1613893)) (lf 7986667575) (lf 963859940656201752)) (node (node (lf 101166882300040) (lf 891787497707978760) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436465225) (lf 1107994367903711270) (lf 5436465225) (lf 5436465225)) (lf 1056889) (lf 900827139132686376)) (node (node (lf 1482805) (lf 891790798524825614) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 909835983359918150) (lf 1794139) (lf 1794139)) (lf 3424565) (lf 1080962877555081268))) (node (node (node (lf 113261375897743) (lf 1144031964036055126) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107741) (lf 1098960780235407382) (lf 8389107741) (lf 8389107741)) (lf 139104396091565) (lf 3539325)) (node (node (lf 14631256220) (lf 945863682545041476) (lf 14631256220) (lf 14631256220)) (node (lf 12027664488512367419398) (lf 945863679390810148) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16712114361) (lf 900809546141335580)) (node (node (lf 26941055131685) (lf 1107960283043086344) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 1098971775351799850) (lf 1744981) (lf 1744981)) (lf 3293455) (lf 810742501865848876)) (node (node (lf 31339772796951) (lf 9076473705580984451092) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369941) (lf 1062964968028962898) (lf 8389369941) (lf 8389369941)) (lf 3293509) (lf 1116992774085738550))))) (node (node (node (node (node (lf 90117) (lf 918836589504331834) (lf 90117) (lf 90117)) (node (lf 65425170161715) (lf 945837291111481364) (lf 65425170161715) (lf 65425170161715)) (node (lf 6376087639) (lf 1108019656671527016) (lf 6376087639) (lf 6376087639)) (lf 3162443)) (node (node (lf 10035389090458612408328) (lf 1144034163059310682) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12685058221) (lf 891795194289373206) (lf 12685058221) (lf 12685058221)) (lf 9298240007368016167084) (lf 3506559)) (node (node (lf 10478164998020239958036) (lf 5534662808028219293704) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 57729259987013) (lf 108858631045156) (lf 57729259987013) (lf 57729259987013)) (lf 68727731871803) (lf 954870333855924252)) (node (node (lf 15906218155) (lf 9002902895471056437256) (lf 15906218155) (lf 15906218155)) (node (lf 12544200348022960848916) (lf 9002893906963499352106) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3490065) (lf 900827139401121836))) (node (node (node (lf 2617434119) (lf 981894680869027912) (lf 2617434119) (lf 2617434119)) (node (lf 3825655833) (lf 7231889370199221420052) (lf 3825655833) (lf 3825655833)) (lf 1925315) (lf 3359063)) (node (node (lf 117110136348821) (lf 9298077833243826683932) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341871) (lf 1098960780235522070) (lf 8523341871) (lf 8523341871)) (lf 16175177905) (lf 963859940119330832)) (node (node (lf 270367) (lf 666607518621007880) (lf 270367) (lf 270367)) (node (lf 1486237360290619402) (lf 945849385739436070) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 68727732084797) (lf 819744752982736926)) (node (node (lf 12819226767) (lf 9002677718788222386190) (lf 12819226767) (lf 12819226767)) (node (lf 65426781003847) (lf 107759119401010) (lf 65426781003847) (lf 65426781003847)) (lf 3490077) (lf 918829992434565166))) (node (node (node (lf 900812294652559497) (lf 954876381639639118) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622825) (lf 8707745989688981749780) (lf 16711622825) (lf 16711622825)) (lf 7047028777) (lf 3285391)) (node (node (lf 117658348617879) (lf 9298113888429124780108) (lf 117658348617879) (lf 117658348617879)) (node (lf 1564861) (lf 9076743922658138800150) (lf 1564861) (lf 1564861)) (lf 1135043461982748884) (lf 819744752580083736)) (node (node (lf 3691307015) (lf 882780298319003656) (lf 3691307015) (lf 3691307015)) (node (lf 15906480325) (lf 945863679390810150) (lf 15906480325) (lf 15906480325)) (lf 14093889002893577470014) (lf 1144021518340046878)) (node (node (lf 11879686313) (lf 78072305205262) (lf 11879686313) (lf 11879686313)) (node (lf 1761493) (lf 1126034055449444402) (lf 1761493) (lf 1761493)) (lf 3162411) (lf 900818892459933748))) (node (node (node (lf 43433863553039) (lf 1135023665269669972) (lf 43433863553039) (lf 43433863553039)) (node (lf 1126004373065261226) (lf 1107966880113295380) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 68727060930637) (lf 3539321)) (node (node (lf 101715094446217) (lf 107756703236129) (lf 101715094446217) (lf 101715094446217)) (node (lf 954875284611965122) (lf 1107978974740693028) (lf 954875284611965122) (lf 954875284611965122)) (lf 139654621749430) (lf 1116982327987077144)) (node (node (lf 32438747504683) (lf 1125974681820905480) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965257) (lf 1098993765584617510) (lf 7583965257) (lf 7583965257)) (lf 3260675) (lf 954870334661230632)) (node (node (lf 64324987412501) (lf 1062927584633618446) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765696389844770185290) (lf 9224317901636362715206) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3350935) (lf 900819991971561526)))) (node (node (node (node (lf 2483101701) (lf 963877535123947578) (lf 2483101701) (lf 2483101701)) (node (lf 65424633159703) (lf 1107966880112738324) (lf 65424633159703) (lf 65424633159703)) (lf 6376054863) (lf 3342667)) (node (node (lf 96766755192968) (lf 1144050655733727352) (lf 96766755192968) (lf 96766755192968)) (node (lf 16980091053) (lf 1098960780235423766) (lf 16980091053) (lf 16980091053)) (lf 17114734767) (lf 734173610343907344)) (node (node (lf 1548445) (lf 639585917232857096) (lf 1548445) (lf 1548445)) (node (lf 57729259970569) (lf 1107996566926999588) (lf 57729259970569) (lf 57729259970569)) (lf 1702428837122097210) (lf 1080953531236483100)) (node (node (lf 1433647) (lf 945830695518486536) (lf 1433647) (lf 1433647)) (node (lf 16443416787) (lf 891806191687614506) (lf 16443416787) (lf 16443416787)) (lf 3293461) (lf 954870334929666092))) (node (node (node (lf 40133852209159) (lf 1135017068199903304) (lf 40133852209159) (lf 40133852209159)) (node (lf 8120639541) (lf 9002776801278559600660) (lf 8120639541) (lf 8120639541)) (lf 16443613413) (lf 3490139)) (node (node (lf 116560313417877) (lf 7896107270340352737310) (lf 116560313417877) (lf 116560313417877)) (node (lf 12819325087) (lf 882787997316579350) (lf 12819325087) (lf 12819325087)) (lf 68727597867061) (lf 734172511369134104)) (node (node (lf 1400995) (lf 675614713446580232) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 1107978974740693030) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 114852675792889672121417788) (lf 900827138461597726)) (node (node (lf 3288719401) (lf 675618012786769934) (lf 3288719401) (lf 3288719401)) (node (lf 12618104422856248672278) (lf 108858631045170) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490079) (lf 963865988708352046))) (node (node (node (lf 11611119761) (lf 1080977171206242382) (lf 11611119761) (lf 11611119761)) (node (lf 33539064487979) (lf 7748524305053594992660) (lf 33539064487979) (lf 33539064487979)) (lf 66527500509225) (lf 3539313)) (node (node (lf 13745439023113) (lf 81366410862612) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548465) (lf 9224480004834669281302) (lf 1548465) (lf 1548465)) (lf 2023543) (lf 900809545872900120)) (node (node (lf 22542605918217) (lf 74773770305544) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322848423588720590862) (lf 1107993268392067110) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 17114816759) (lf 810740302842593320)) (node (node (lf 16174686377) (lf 78072305303566) (lf 16174686377) (lf 16174686377)) (node (lf 1745097) (lf 891820485338775620) (lf 1745097) (lf 1745097)) (lf 3359023) (lf 927840490224205876))) (node (node (node (lf 96217938927759) (lf 981902377450422358) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124061) (lf 9224470996535902896148) (lf 4094124061) (lf 4094124061)) (lf 1639378441600868396) (lf 3277179)) (node (node (lf 828746454143238280) (lf 6979633185) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1630279) (lf 115454224252964) (lf 1630279) (lf 1630279)) (lf 2039929) (lf 1144021517937393688)) (node (node (lf 1342104577880973322) (lf 765686710423339016) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 50033618231379) (lf 135247849914406) (lf 50033618231379) (lf 50033618231379)) (lf 3350935) (lf 981891932425502760)) (node (node (lf 134702859460757) (lf 675621310382129172) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846119115) (lf 1126008766681907270) (lf 16846119115) (lf 16846119115)) (lf 3473729) (lf 954863187500105782)))) (node (node (node (node (lf 4630814725) (lf 1144016570873266234) (lf 4630814725) (lf 4630814725)) (node (lf 135802505322647) (lf 891794094777745428) (lf 135802505322647) (lf 135802505322647)) (lf 6375989279) (lf 3457359)) (node (node (lf 29138736029701) (lf 6862873421732043227152) (lf 29138736029701) (lf 29138736029701)) (node (lf 4228341815) (lf 7305676347593705472022) (lf 4228341815) (lf 4228341815)) (lf 139654084772014) (lf 783715955024183312)) (node (node (lf 10551960966121102950414) (lf 9076437670186895654920) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 13490512009) (lf 1099008059235991588) (lf 13490512009) (lf 13490512009)) (lf 139105067032763) (lf 1144003926019784732)) (node (node (lf 11142112670088899674150) (lf 1107960283043528712) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 134704470319253) (lf 945849387216158762) (lf 134704470319253) (lf 134704470319253)) (lf 3424537) (lf 1080958479508570156))) (node (node (node (lf 40134926082057) (lf 954875282128011340) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639157) (lf 81370840186900) (lf 12416639157) (lf 12416639157)) (lf 860231) (lf 3440993)) (node (node (lf 30238247673863) (lf 9150395803058917769260) (lf 30238247673863) (lf 30238247673863)) (node (lf 17114325175) (lf 891795196571336726) (lf 17114325175) (lf 17114325175)) (lf 1675405039931916340) (lf 756694357796782104)) (node (node (lf 1315079681179164676) (lf 7305586267904576503816) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 51132458688581) (lf 111055640870950) (lf 51132458688581) (lf 51132458688581)) (lf 139105067180221) (lf 954870333990141982)) (node (node (lf 7583703085) (lf 78072305188878) (lf 7583703085) (lf 7583703085)) (node (lf 14430134423) (lf 115455700910130) (lf 14430134423) (lf 14430134423)) (lf 3260709) (lf 1080971124630487086))) (node (node (node (lf 11544002704) (lf 1144027565989544014) (lf 11544002704) (lf 11544002704)) (node (lf 11585104751533025091626) (lf 9224263830953043476500) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 15906726059) (lf 3342709)) (node (node (lf 10330428900450345598984) (lf 1098959681596850196) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630403) (lf 108856349081636) (lf 1630403) (lf 1630403)) (lf 8523800663) (lf 927831143637172248)) (node (node (lf 57727649128457) (lf 765686706262556680) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165199) (lf 108858631045158) (lf 13893165199) (lf 13893165199)) (lf 140204511772862) (lf 837761900606865448)) (node (node (lf 168228903354419) (lf 9076680867865308987406) (lf 168228903354419) (lf 168228903354419)) (node (lf 1646745) (lf 9076707919149887209540) (lf 1646745) (lf 1646745)) (lf 3277107) (lf 963877534721294388))) (node (node (node (lf 95668115996815) (lf 1117010366271782998) (lf 95668115996815) (lf 95668115996815)) (node (lf 8389107765) (lf 891795194289356822) (lf 8389107765) (lf 8389107765)) (lf 139104127639757) (lf 3416479)) (node (node (lf 14698373279) (lf 6979731489) (lf 14698373279) (lf 14698373279)) (node (lf 4899528711) (lf 135247849472036) (lf 4899528711) (lf 4899528711)) (lf 13872528070710125199416) (lf 878297595318222876)) (node (node (lf 1053944578930204834) (lf 74773770420232) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 117661972979906) (lf 1126035154961088550) (lf 117661972979906) (lf 117661972979906)) (lf 3514795) (lf 1144006675268616232)) (node (node (lf 134153036538004) (lf 7305586274501646270484) (lf 134153036538004) (lf 134153036538004)) (node (lf 8389369947) (lf 1107996566927245386) (lf 8389369947) (lf 8389369947)) (lf 3178821) (lf 981884785264377910)))) (node (node (node (node (lf 4764803079) (lf 954873083104755784) (lf 4764803079) (lf 4764803079)) (node (lf 135252682399894) (lf 1098959680723795988) (lf 135252682399894) (lf 135252682399894)) (lf 12987084340327048937504) (lf 3293523)) (node (node (lf 10182981059645284720644) (lf 6420223625954293252120) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4228309039) (lf 9224137731262988501014) (lf 4228309039) (lf 4228309039)) (lf 13577380161132188991536) (lf 837759150552727568)) (node (node (lf 10671546511) (lf 666607514997129224) (lf 10671546511) (lf 10671546511)) (node (lf 50033081294923) (lf 93461844148262) (lf 50033081294923) (lf 50033081294923)) (lf 1135045110511911098) (lf 783715955963707422)) (node (node (lf 11879702671) (lf 666610813532012558) (lf 11879702671) (lf 11879702671)) (node (lf 134704470204565) (lf 1107978974741200938) (lf 134704470204565) (lf 134704470204565)) (lf 3375389) (lf 810743601377476654))) (node (node (node (lf 92369178460297) (lf 981896879892283468) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416622761) (lf 7305793440084505690132) (lf 12416622761) (lf 12416622761)) (lf 581671) (lf 3539297)) (node (node (lf 100615985504407) (lf 9298276000423524368428) (lf 100615985504407) (lf 100615985504407)) (node (lf 9371806279240076607646) (lf 909809595080851478) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 139104933028021) (lf 783715955561054232)) (node (node (lf 3691323431) (lf 9076473698983914684424) (lf 3691323431) (lf 3691323431)) (node (lf 12249124504285802504260) (lf 135247849472038) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 139105000128700) (lf 1080953531370700830)) (node (node (lf 11879702701) (lf 78068681326606) (lf 11879702701) (lf 11879702701)) (node (lf 135804116164807) (lf 134148204068914) (lf 135804116164807) (lf 135804116164807)) (lf 3309863) (lf 1144009973803499566))) (node (node (node (lf 13691617436) (lf 981901280086278228) (lf 13691617436) (lf 13691617436)) (node (lf 12819325099) (lf 9002956945263654748180) (lf 12819325099) (lf 12819325099)) (lf 16846250187) (lf 3424633)) (node (node (lf 10268893333) (lf 135247849357345) (lf 10268893333) (lf 10268893333)) (node (lf 46734412161093) (lf 93461844148260) (lf 46734412161093) (lf 46734412161093)) (lf 140204444672183) (lf 963877532842246168)) (node (node (lf 12349472937) (lf 909801896485896200) (lf 12349472937) (lf 12349472937)) (node (lf 7583965263) (lf 1126008766681628710) (lf 7583965263) (lf 7583965263)) (lf 1056881) (lf 918826693899681832)) (node (node (lf 31339638579237) (lf 9076689875064563744782) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978131) (lf 9002920943954426413126) (lf 67626206978131) (lf 67626206978131)) (lf 3424567) (lf 1116991674574110772))) (node (node (node (lf 10035244966473436872712) (lf 1144031966183538774) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12685107381) (lf 1107967979624366102) (lf 12685107381) (lf 12685107381)) (lf 132507057627309) (lf 3359103)) (node (node (lf 14631256222) (lf 1098986069003108385) (lf 14631256222) (lf 14631256222)) (node (lf 113263121064130) (lf 107759119400996) (lf 113263121064130) (lf 113263121064130)) (lf 136905708437688) (lf 900827138327379996)) (node (node (lf 33538124898341) (lf 7748515291257270468616) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135158341) (lf 1107978974740758570) (lf 64327135158341) (lf 64327135158341)) (lf 3375377) (lf 819749701120606252)) (node (node (lf 65424767508531) (lf 81366410887188) (lf 65424767508531) (lf 65424767508531)) (node (lf 6241820701) (lf 1098993765584797778) (lf 6241820701) (lf 6241820701)) (lf 3342661) (lf 1135007172595253302))))) (node (node (node (node (node (lf 141837671120900) (lf 927843788759089210) (lf 141837671120900) (lf 141837671120900)) (node (lf 30239992635415) (lf 81370840072212) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087631) (lf 1126034055449444456) (lf 6376087631) (lf 6376087631)) (lf 3244363)) (node (node (lf 9731956873) (lf 1117024659922944112) (lf 9731956873) (lf 9731956873)) (node (lf 12685058205) (lf 945838390623125526) (lf 12685058205) (lf 12685058205)) (lf 8855504637150434525356) (lf 3539327)) (node (node (lf 1279072875734892573) (lf 639585916293333000) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 40136939708425) (lf 1098987168514752548) (lf 40136939708425) (lf 40136939708425)) (lf 69827243499579) (lf 963859940924637212)) (node (node (lf 15906250925) (lf 9076689871766028861448) (lf 15906250925) (lf 15906250925)) (node (lf 12544308438262509879316) (lf 9076680883258471776298) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3522833) (lf 918841537910636588))) (node (node (node (lf 4764917767) (lf 981894683016511560) (lf 4764917767) (lf 4764917767)) (node (lf 8120639543) (lf 7748398204264028389396) (lf 8120639543) (lf 8120639543)) (lf 1925283) (lf 3408215)) (node (node (lf 98966516727957) (lf 9298113862040845713436) (lf 98966516727957) (lf 98966516727957)) (node (lf 8523341855) (lf 1107967979624480790) (lf 8523341855) (lf 8523341855)) (lf 16175169712) (lf 963877532305375248)) (node (node (lf 270365) (lf 9002677715489687502856) (lf 270365) (lf 270365)) (node (lf 120410416455883) (lf 93465468026918) (lf 120410416455883) (lf 120410416455883)) (lf 114852675792889672658419804) (lf 837759151492251678)) (node (node (lf 855780697969082510) (lf 9076464695083194810382) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 47834326425623) (lf 1098986069003108402) (lf 47834326425623) (lf 47834326425623)) (lf 3359007) (lf 927837191689322542))) (node (node (node (lf 2885804043) (lf 954876383787122766) (lf 2885804043) (lf 2885804043)) (node (lf 16711622809) (lf 9002893894868871446548) (lf 16711622809) (lf 16711622809)) (lf 66528037642313) (lf 3457393)) (node (node (lf 117659959230615) (lf 74769341095944) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564857) (lf 1107967979624923158) (lf 1564857) (lf 1564857)) (lf 1135043461982748852) (lf 878301993096364056)) (node (node (lf 10846928735012546469894) (lf 891787497707962376) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 129756131049668) (lf 107759119400998) (lf 129756131049668) (lf 129756131049668)) (lf 115457138711704186634616894) (lf 774711505823563816)) (node (node (lf 11879686289) (lf 1098956382188912654) (lf 11879686289) (lf 11879686289)) (node (lf 1761481) (lf 1126035154961088562) (lf 1761481) (lf 1761481)) (lf 3244331) (lf 900827139937992756))) (node (node (node (lf 43433863536647) (lf 1135023667417153620) (lf 43433863536647) (lf 43433863536647)) (node (lf 1548349) (lf 9003074038853966594068) (lf 1548349) (lf 1548349)) (lf 68727060930605) (lf 3187075)) (node (node (lf 10268876937) (lf 108856349081633) (lf 10268876937) (lf 10268876937)) (node (lf 1026932878649893058) (lf 107756703334436) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 136356019486902) (lf 1134996726496591896)) (node (node (lf 32438613270539) (lf 765686706799460360) (lf 32438613270539) (lf 32438613270539)) (node (lf 5436416017) (lf 1108000964973576230) (lf 5436416017) (lf 5436416017)) (lf 3293443) (lf 963862690173468712)) (node (node (lf 64324987297813) (lf 1098956382189453326) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855819) (lf 1062958370959196230) (lf 138003407855819) (lf 138003407855819)) (lf 3375425) (lf 900827140072210486)))) (node (node (node (node (lf 4630585349) (lf 981886984287633466) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407855638) (lf 765693303332323348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8523604055) (lf 3391821)) (node (node (lf 1220629) (lf 1144052854756982908) (lf 1220629) (lf 1220629)) (node (lf 16980091037) (lf 1107967979624382486) (lf 16980091037) (lf 16980091037)) (lf 16174932143) (lf 878288798419763216)) (node (node (lf 12684861589) (lf 639585920856735752) (lf 12684861589) (lf 12684861589)) (node (lf 12101532530700077023240) (lf 1098993765584617508) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 1702429936633724986) (lf 1116982328255512604)) (node (node (lf 26941189349415) (lf 9076743914961557405704) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295916693) (lf 9002902914162754109482) (lf 14295916693) (lf 14295916693)) (lf 3326229) (lf 963864889196724268))) (node (node (node (lf 22541666230281) (lf 1135017070347386952) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825541145) (lf 882786895388885012) (lf 3825541145) (lf 3825541145)) (lf 15906676933) (lf 3318163)) (node (node (lf 1237015) (lf 7379481348182792060968) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 9002893895968383074326) (lf 17114325179) (lf 17114325179)) (lf 66528305913909) (lf 878287699444989976)) (node (node (lf 29140078370853) (lf 6272568599774962565128) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 1125993373518610470) (lf 1679437) (lf 1679437)) (lf 114852675792886373586534460) (lf 918841536971112478)) (node (node (lf 3288719377) (lf 7305586271203111387150) (lf 3288719377) (lf 3288719377)) (node (lf 12618104422856248573974) (lf 1098987168514752562) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3522847) (lf 963877534318641198))) (node (node (node (lf 13758603409) (lf 1117005968225271886) (lf 13758603409) (lf 13758603409)) (node (lf 34638576115755) (lf 891794097059708948) (lf 34638576115755) (lf 34638576115755)) (lf 1941739) (lf 3178869)) (node (node (lf 84626873552489231146975240) (lf 882786895388745748) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515697) (lf 93461307244580) (lf 1515697) (lf 1515697)) (lf 69827109511255) (lf 900827138058944536)) (node (node (lf 57727112241189) (lf 1098953083654012936) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893198023) (lf 1126007667169984550) (lf 13893198023) (lf 13893198023)) (lf 140204578889919) (lf 878300894658461736)) (node (node (lf 16174686353) (lf 1098956382189010958) (lf 16174686353) (lf 16174686353)) (node (lf 2040021) (lf 9002902928456405270596) (lf 2040021) (lf 2040021)) (lf 3506479) (lf 954862087988478004))) (node (node (node (lf 113810124972175) (lf 981902379597906006) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107771) (lf 82465922514966) (lf 8389107771) (lf 8389107771)) (lf 1639371844329504812) (lf 3342715)) (node (node (lf 12550660253) (lf 8657895462) (lf 12550660253) (lf 12550660253)) (node (lf 47834058006599) (lf 6979731492) (lf 47834058006599) (lf 47834058006599)) (lf 66528440393833) (lf 734173611149213724)) (node (node (lf 102816082665643) (lf 9002776794681489833992) (lf 102816082665643) (lf 102816082665643)) (node (lf 185823237144659) (lf 137447141605414) (lf 185823237144659) (lf 185823237144659)) (lf 3416479) (lf 1080956280485314600)) (node (node (lf 103366442524820) (lf 675621310516346900) (lf 103366442524820) (lf 103366442524820)) (node (lf 137453652033738) (lf 9076897071433748742214) (lf 137453652033738) (lf 137453652033738)) (lf 3506497) (lf 954870335600754742)))) (node (node (node (node (lf 1006706695) (lf 918844286085726280) (lf 1006706695) (lf 1006706695)) (node (lf 104465954168982) (lf 909808493555662868) (lf 104465954168982) (lf 104465954168982)) (lf 8523603999) (lf 3162451)) (node (node (lf 46732801155093) (lf 6420223621556246741008) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341807) (lf 7748398205363540017174) (lf 4228341807) (lf 4228341807)) (lf 131957100495022) (lf 878297594512916496)) (node (node (lf 10551960982613844549654) (lf 5534689829625983565832) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 13490495625) (lf 1108019656671526948) (lf 13490495625) (lf 13490495625)) (lf 140204578660539) (lf 756694358199435294)) (node (node (lf 11142112670088899641358) (lf 1125974681821446152) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16443416773) (lf 9002956957358282653738) (lf 16443416773) (lf 16443416773)) (lf 3473689) (lf 1116987276527599660))) (node (node (node (lf 79791760605869319544422404) (lf 954875284275494988) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416639145) (lf 1062930883168059412) (lf 12416639145) (lf 12416639145)) (lf 860199) (lf 3473761)) (node (node (lf 47832447000599) (lf 9297969755648862617644) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226783) (lf 9076689879462610255894) (lf 12819226783) (lf 12819226783)) (lf 1675407238955171892) (lf 878294296514854936)) (node (node (lf 1315079681447600132) (lf 7748308125674411048968) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 59928551710789) (lf 115454224252966) (lf 59928551710789) (lf 59928551710789)) (lf 139104664527037) (lf 963859941058854942)) (node (node (lf 3288670225) (lf 1098956382188896270) (lf 3288670225) (lf 3288670225)) (node (lf 16577650887) (lf 1098993765584617522) (lf 16577650887) (lf 16577650887)) (lf 3309861) (lf 1116988376039227438))) (node (node (node (lf 13691486352) (lf 963886879429279828) (lf 13691486352) (lf 13691486352)) (node (lf 12685107371) (lf 9002920916466635718676) (lf 12685107371) (lf 12685107371)) (lf 2056427) (lf 3252619)) (node (node (lf 10330428900450345582600) (lf 1107966880112713748) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1663171) (lf 6979633188) (lf 1663171) (lf 1663171)) (lf 8523800631) (lf 954852741401444376)) (node (node (lf 89464347826477860678582280) (lf 74770146443272) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 113813011087502) (lf 1062958370958917670) (lf 113813011087502) (lf 113813011087502)) (lf 1056895) (lf 878304193193394216)) (node (node (lf 168229171789875) (lf 7453376396575170412558) (lf 168229171789875) (lf 168229171789875)) (node (lf 2039961) (lf 9076743947946906239044) (lf 2039961) (lf 2039961)) (lf 3309875) (lf 981883685752750132))) (node (node (node (lf 113260302041231) (lf 1135024764781297750) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094009373) (lf 945838390623109142) (lf 4094009373) (lf 4094009373)) (lf 139104396091621) (lf 3441021)) (node (node (lf 12483543196) (lf 135247849472033) (lf 12483543196) (lf 12483543196)) (node (lf 5839118407) (lf 137447141163044) (lf 5839118407) (lf 5839118407)) (lf 16712130805) (lf 810737553593761820)) (node (node (lf 1053944579064422562) (lf 1062924286098292744) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 119860996235458) (lf 891806189405749290) (lf 119860996235458) (lf 119860996235458)) (lf 3547567) (lf 783720904101576748)) (node (node (lf 1499191) (lf 7748308132271480815636) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 9076861044835752968266) (lf 6241869853) (lf 6241869853)) (lf 3227973) (lf 981891933365026870)))) (node (node (node (node (lf 1543626759) (lf 954873085252239432) (lf 1543626759) (lf 1543626759)) (node (lf 1515577) (lf 1107966880112754708) (lf 1515577) (lf 1515577)) (lf 1925349) (lf 3342675)) (node (node (lf 10182981059645553156100) (lf 7600815246673852039192) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4228309023) (lf 891795194289471510) (lf 4228309023) (lf 4228309023)) (lf 13577380161132188794928) (lf 900809545336029200)) (node (node (lf 12819095703) (lf 7231790284410349322248) (lf 12819095703) (lf 12819095703)) (node (lf 50032947060747) (lf 882798990016725030) (lf 50032947060747) (lf 50032947060747)) (lf 1144052309766652090) (lf 878297595452440606)) (node (node (lf 105015105904783) (lf 7231790287708884205582) (lf 105015105904783) (lf 105015105904783)) (node (lf 1098995421161226388) (lf 9076897056040585953322) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3391773) (lf 819750800632234030))) (node (node (node (lf 109961364504713) (lf 1080976071694614604) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416622745) (lf 7453367392674450538516) (lf 12416622745) (lf 12416622745)) (lf 8121098345) (lf 3178861)) (node (node (lf 118208171548823) (lf 7896044232040197341236) (lf 118208171548823) (lf 118208171548823)) (node (lf 499769) (lf 945838392099880982) (lf 499769) (lf 499769)) (lf 136905641074869) (lf 878297595049787416)) (node (node (lf 2751782919) (lf 74769341120520) (lf 2751782919) (lf 2751782919)) (node (lf 130305886871749) (lf 137447141163046) (lf 130305886871749) (lf 130305886871749)) (lf 139105000063164) (lf 1116982328389730334)) (node (node (lf 11879702697) (lf 882783596853903374) (lf 11879702697) (lf 11879702697)) (node (lf 135804116164759) (lf 135247849914418) (lf 135804116164759) (lf 135804116164759)) (lf 3424553) (lf 819754099167117364))) (node (node (node (lf 1171471) (lf 1080980469741125716) (lf 1171471) (lf 1171471)) (node (lf 138001528610987) (lf 9224317874148572020756) (lf 138001528610987) (lf 138001528610987)) (lf 16846250155) (lf 3449251)) (node (node (lf 101715094462601) (lf 93461307244577) (lf 101715094462601) (lf 101715094462601)) (node (lf 1459208065542299652) (lf 891806189405683748) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 136905775308983) (lf 981874339165716504)) (node (node (lf 11812544648) (lf 945830694041731080) (lf 11812544648) (lf 11812544648)) (node (lf 5436465169) (lf 111057654333478) (lf 5436465169) (lf 5436465169)) (lf 3162371) (lf 918841537642201128)) (node (node (lf 33538661834789) (lf 9224263827654508593166) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232909905995) (lf 9076707920249398837318) (lf 52232909905995) (lf 52232909905995)) (lf 3522871) (lf 1135006073083625524))) (node (node (node (lf 10035389081661512728584) (lf 1117012565295038554) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12685107373) (lf 765694402843951126) (lf 12685107373) (lf 12685107373)) (lf 139104127590605) (lf 3383707)) (node (node (lf 1286173) (lf 108858631045153) (lf 1286173) (lf 1286173)) (node (lf 117661167575234) (lf 1098986069003108388) (lf 117661167575234) (lf 117661167575234)) (lf 2056315) (lf 918823944650850332)) (node (node (lf 59926403964965) (lf 882780300735184904) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734814781461) (lf 7305793452179133595690) (lf 46734814781461) (lf 46734814781461)) (lf 3408145) (lf 878301994438541356)) (node (node (lf 31339772698647) (lf 765693303332306964) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369933) (lf 1108000964973756498) (lf 8389369933) (lf 8389369933)) (lf 3342663) (lf 1144014371850010678))))) (node (node (node (node (node (lf 1589410) (lf 954865386523361338) (lf 1589410) (lf 1589410)) (node (lf 65424633258023) (lf 1062930883167944724) (lf 65424633258023) (lf 65424633258023)) (node (lf 8523604059) (lf 9224480056511715786868) (lf 8523604059) (lf 8523604059)) (lf 3260747)) (node (node (lf 11879456911) (lf 1135039058432458864) (lf 11879456911) (lf 11879456911)) (node (lf 16980091061) (lf 82470351716374) (lf 16980091061) (lf 16980091061)) (lf 9298226494919463764140) (lf 734170311808974864)) (node (node (lf 10478164998020239958036) (lf 639585916427550728) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 57729259986953) (lf 1107994367903711268) (lf 57729259986953) (lf 57729259986953)) (lf 1702429936701104218) (lf 963877533110681628)) (node (node (lf 15906349229) (lf 909801898499457032) (lf 15906349229) (lf 15906349229)) (node (lf 12544308438262509764628) (lf 7453376411968333201450) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3178773) (lf 927836092177694764))) (node (node (node (lf 4765048839) (lf 1080973872671359048) (lf 4765048839) (lf 4765048839)) (node (lf 3825639465) (lf 765693307493105684) (lf 3825639465) (lf 3825639465)) (lf 1597603) (lf 3424599)) (node (node (lf 116558702772373) (lf 6862999530218191224862) (lf 116558702772373) (lf 116558702772373)) (node (lf 12819325111) (lf 7305793441184017317910) (lf 12819325111) (lf 12819325111)) (lf 2007157) (lf 1116982327450206224)) (node (node (lf 270361) (lf 9076464691784659927048) (lf 270361) (lf 270361)) (node (lf 1053955576194228418) (lf 1062942977795899430) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 114852675792889672658419772) (lf 878304192522305566)) (node (node (lf 1450033) (lf 675618011847245838) (lf 1450033) (lf 1450033)) (node (lf 65426781003799) (lf 1107993268392067122) (lf 65426781003799) (lf 65426781003799)) (lf 3408159) (lf 954858789453594670))) (node (node (node (lf 5033287691) (lf 963883580894396494) (lf 5033287691) (lf 5033287691)) (node (lf 9150418326558640242840) (lf 9076680871163843870740) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 66528037642281) (lf 3482023)) (node (node (lf 117659959279767) (lf 74773770280968) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564849) (lf 9076897045045469675542) (lf 1564849) (lf 1564849)) (lf 1117027413064843444) (lf 837759151089598488)) (node (node (lf 1384489) (lf 909801896485879816) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 1062957271447273510) (lf 1695823) (lf 1695823)) (lf 14093889002893577273406) (lf 783718705078321192)) (node (node (lf 16174686381) (lf 765690008958222350) (lf 16174686381) (lf 16174686381)) (node (lf 2040023) (lf 7453376426261984362564) (lf 2040023) (lf 2040023)) (lf 3260715) (lf 918833290969448500))) (node (node (node (lf 43433863667727) (lf 1144030864524427348) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124085) (lf 9076861015148939018260) (lf 4094124085) (lf 4094124085)) (lf 62129722466349) (lf 3219847)) (node (node (lf 12416393365) (lf 108860308766758) (lf 12416393365) (lf 12416393365)) (node (lf 1026937276696404162) (lf 108856349179940) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1144050661371592886) (lf 1135014318682636312)) (node (node (lf 1342097980676988938) (lf 7231889363602151653384) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 7583965201) (lf 129749620686886) (lf 7583965201) (lf 7583965201)) (lf 3318163) (lf 963877533915988008)) (node (node (lf 93091568025198314593337364) (lf 1107963581578412046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569931) (lf 1098987168515031110) (lf 14698569931) (lf 14698569931)) (lf 3408193) (lf 918834390481076278)))) (node (node (node (node (lf 2483200005) (lf 1116994973108994106) (lf 2483200005) (lf 2483200005)) (node (lf 93696104730989123407757334) (lf 81367216209940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6376054815) (lf 3457357)) (node (node (lf 29139004497941) (lf 6346364587667236257808) (lf 29139004497941) (lf 29139004497941)) (node (lf 9298010295745849426076) (lf 1125982378402299926) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 17114456239) (lf 756694357259911184)) (node (node (lf 1302559) (lf 8707502788712033533960) (lf 1302559) (lf 1302559)) (node (lf 13490512069) (lf 1108000964973576228) (lf 13490512069) (lf 13490512069)) (lf 140204713140443) (lf 1134996726765027356)) (node (node (lf 26941189349391) (lf 1062924286098735112) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470319301) (lf 9076689890457726533674) (lf 134704470319301) (lf 134704470319301)) (lf 3375385) (lf 963877534184423468))) (node (node (node (lf 40133852274697) (lf 1144024267454660680) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639529) (lf 891794094777843732) (lf 8120639529) (lf 8120639529)) (lf 16443547845) (lf 3375457)) (node (node (lf 30238650343447) (lf 7600959370658021179432) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292335) (lf 9076680872263355498518) (lf 12819292335) (lf 12819292335)) (lf 68727329169461) (lf 734173610880778264)) (node (node (lf 1315079681447624741) (lf 675614714251886600) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 44535388921925) (lf 107756703334438) (lf 44535388921925) (lf 44535388921925)) (lf 139105067245805) (lf 927831144039825438)) (node (node (lf 7583703087) (lf 78067876003854) (lf 7583703087) (lf 7583703087)) (node (lf 14430134471) (lf 1107994367903711282) (lf 14430134471) (lf 14430134471)) (lf 3178789) (lf 981891932828155950))) (node (node (node (lf 13758734481) (lf 1135020366734786638) (lf 13758734481) (lf 13758734481)) (node (lf 67623924949035) (lf 9002902902068126203924) (lf 67623924949035) (lf 67623924949035)) (lf 16846266603) (lf 3277173)) (node (node (lf 10330320810210796666888) (lf 945837291111456788) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 104466222612656) (lf 3355754532) (lf 104466222612656) (lf 104466222612656)) (lf 69827109511223) (lf 918823944382414872)) (node (node (lf 57727112241161) (lf 1107960283042971656) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 909835981346619430) (lf 113813078204559) (lf 113813078204559)) (lf 17114816703) (lf 819747502097350696)) (node (node (lf 8855234388183685070992) (lf 7748515294555805351950) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1745049) (lf 9076689904751377694788) (lf 1745049) (lf 1745049)) (lf 3162419) (lf 954870335466537012))) (node (node (node (lf 113811198713999) (lf 1080981569252753494) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094074925) (lf 765694402843934742) (lf 4094074925) (lf 4094074925)) (lf 1639378441399271468) (lf 3375485)) (node (node (lf 14698143901) (lf 134148203528225) (lf 14698143901) (lf 14698143901)) (node (lf 5302198343) (lf 129749620244516) (lf 5302198343) (lf 5302198343)) (lf 13872528070710259515448) (lf 878288799225069596)) (node (node (lf 129205167038635) (lf 882780298319118344) (lf 129205167038635) (lf 129205167038635)) (node (lf 185823505580115) (lf 1108019656671526950) (lf 185823505580115) (lf 185823505580115)) (lf 3449251) (lf 1116985077504344104)) (node (node (lf 134153036562613) (lf 675621311321653268) (lf 134153036562613) (lf 134153036562613)) (node (lf 6241869909) (lf 9224471024023693590598) (lf 6241869909) (lf 6241869909)) (lf 3522881) (lf 963870386754863158)))) (node (node (node (node (lf 1543577607) (lf 918844288233209928) (lf 1543577607) (lf 1543577607)) (node (lf 135252682408119) (lf 945837291111497748) (lf 135252682408119) (lf 135252682408119)) (lf 778333) (lf 3227987)) (node (node (lf 46732801187861) (lf 7600815242275805528080) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 9002776802378071228438) (lf 4228341791) (lf 4228341791)) (lf 139653681889454) (lf 810737552788455440)) (node (node (lf 10551960982613844549646) (lf 666607514057605128) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 110514207752328) (lf 1126034055449444388) (lf 110514207752328) (lf 110514207752328)) (lf 1144052860663447770) (lf 774708756708950046)) (node (node (lf 97318524510351) (lf 9076897037348888281096) (lf 97318524510351) (lf 97318524510351)) (node (lf 14295802005) (lf 9076743933653255077930) (lf 14295802005) (lf 14295802005)) (lf 3490073) (lf 1135001675037114412))) (node (node (node (lf 92919001391241) (lf 963882481382768716) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416639129) (lf 1098959680723894292) (lf 12416639129) (lf 12416639129)) (lf 974919) (lf 3490145)) (node (node (lf 30238650327047) (lf 9150539918246993887276) (lf 30238650327047) (lf 30238650327047)) (node (lf 17114325167) (lf 9224263832052555104278) (lf 17114325167) (lf 17114325167)) (lf 139104933028069) (lf 774708756306296856)) (node (node (lf 30239724216359) (lf 675614717875765256) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625469003) (lf 6979731494) (lf 59929625469003) (lf 59929625469003)) (lf 139105000128748) (lf 963877533244899358)) (node (node (lf 7583703081) (lf 1107963581577854990) (lf 7583703081) (lf 7583703081)) (node (lf 14430036119) (lf 1108000964973576242) (lf 14430036119) (lf 14430036119)) (lf 3326245) (lf 1135002774548742190))) (node (node (node (lf 13691617424) (lf 963886881576763476) (lf 13691617424) (lf 13691617424)) (node (lf 138001394393259) (lf 9076707892761608142868) (lf 138001394393259) (lf 138001394393259)) (lf 1925323) (lf 3375481)) (node (node (lf 84122774184073) (lf 882787998994300950) (lf 84122774184073) (lf 84122774184073)) (node (lf 1728707) (lf 134148203528228) (lf 1728707) (lf 1728707)) (lf 69826975031351) (lf 954870333587488792)) (node (node (lf 89464347826477860678565896) (lf 882780298319020040) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436465229) (lf 1098987168514752550) (lf 5436465229) (lf 5436465229)) (lf 1056893) (lf 900812295390167080)) (node (node (lf 168229171806259) (lf 7748524301755060109326) (lf 168229171806259) (lf 168229171806259)) (node (lf 1117010369560772760) (lf 1107993268392362052) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3326259) (lf 981891933230809140))) (node (node (node (lf 113261375783055) (lf 1135024766928781398) (lf 113261375783055) (lf 113261375783055)) (node (lf 8389107757) (lf 82470351699990) (lf 8389107757) (lf 8389107757)) (lf 139104396091597) (lf 3506557)) (node (node (lf 14631026844) (lf 945863679390810145) (lf 14631026844) (lf 14631026844)) (node (lf 5839052807) (lf 891820483057057828) (lf 5839052807) (lf 5839052807)) (lf 16712130745) (lf 819744752848519196)) (node (node (lf 1417261) (lf 1098953083654127624) (lf 1417261) (lf 1417261)) (node (lf 119861130453186) (lf 93465468092458) (lf 119861130453186) (lf 119861130453186)) (lf 3326217) (lf 878297596391964716)) (node (node (lf 31339772796967) (lf 9002686729286012026900) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820749) (lf 9076897073632771997770) (lf 6241820749) (lf 6241820749)) (lf 3260741) (lf 1080963977066709046)))) (node (node (node (node (lf 2617368583) (lf 963880282359513160) (lf 2617368583) (lf 2617368583)) (node (lf 3825655861) (lf 1125981278890672148) (lf 3825655861) (lf 3825655861)) (lf 1876163) (lf 3391829)) (node (node (lf 99516339658901) (lf 6862999526919656341528) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341879) (lf 945838390623223830) (lf 8523341879) (lf 8523341879)) (lf 13577380161131920359472) (lf 927831143100301328)) (node (node (lf 12819095695) (lf 7305577260705321746440) (lf 12819095695) (lf 12819095695)) (node (lf 1486230763086635018) (lf 891806189405683750) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 2072701) (lf 810737553727979550)) (node (node (lf 12819226795) (lf 7748299121773691174926) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 891820483057057842) (lf 1761367) (lf 1761367)) (lf 3440925) (lf 837765199141748782))) (node (node (node (lf 109962438246537) (lf 1117004868713644108) (lf 109962438246537) (lf 109962438246537)) (node (lf 16711622837) (lf 7748515297854340235284) (lf 16711622837) (lf 16711622837)) (lf 8121032777) (lf 3244397)) (node (node (lf 118209782210711) (lf 9298113875234985246772) (lf 118209782210711) (lf 118209782210711)) (node (lf 1056825) (lf 8707809041183276679190) (lf 1056825) (lf 1056825)) (lf 139104664461525) (lf 810737553325326360)) (node (node (lf 3691372583) (lf 765686706262540296) (lf 3691372583) (lf 3691372583)) (node (lf 13758980293) (lf 891820483057057830) (lf 13758980293) (lf 13758980293)) (lf 139104597409980) (lf 1134996726899245086)) (node (node (lf 11879702673) (lf 891790796242862094) (lf 11879702673) (lf 11879702673)) (node (lf 135804116066455) (lf 1099008059235991602) (lf 135804116066455) (lf 135804116066455)) (lf 3457321) (lf 878301994975412276))) (node (node (node (lf 25840603766799) (lf 1080980471888609364) (lf 25840603766799) (lf 25840603766799)) (node (lf 16845889723) (lf 1062930883168501780) (lf 16845889723) (lf 16845889723)) (lf 15772246187) (lf 3473785)) (node (node (lf 10268893321) (lf 93467145748518) (lf 10268893321) (lf 10268893321)) (node (lf 1459212463588810756) (lf 93465468026916) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 140204310192311) (lf 981891931351760920)) (node (node (lf 12349415560) (lf 74773770321928) (lf 12349415560) (lf 12349415560)) (node (lf 5436448841) (lf 1107996566926999590) (lf 5436448841) (lf 5436448841)) (lf 3195139) (lf 927833893154439208)) (node (node (lf 29140480991253) (lf 9002956941965119864846) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626072694859) (lf 945864780378947654) (lf 67626072694859) (lf 67626072694859)) (lf 3359035) (lf 1144013272338382900))) (node (node (node (lf 10035389090458612408334) (lf 1135026963804553306) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12685107357) (lf 82466727837718) (lf 12685107357) (lf 12685107357)) (lf 139104127393965) (lf 3408255)) (node (node (lf 1279055281669775380) (lf 115455700910113) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 117661570228418) (lf 1107993268392067108) (lf 117661570228418) (lf 117661570228418)) (lf 69827377979483) (lf 927848736091652124)) (node (node (lf 11879686315) (lf 7453376393276635529224) (lf 11879686315) (lf 11879686315)) (node (lf 64327135158293) (lf 7748515309948968140842) (lf 64327135158293) (lf 64327135158293)) (lf 3440913) (lf 837764099630121004)) (node (node (lf 34638307680295) (lf 882786895388770324) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241755165) (lf 9076897078030818508882) (lf 6241755165) (lf 6241755165)) (lf 3457353) (lf 900822190994817082))))))
set_option maxRecDepth 524288 in
private def p26984 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x156c25045618476323a172c2d105c90c9e16a832685c70b4417142e985a20ba21b9c2d706e50e862ad8c0885fb0b4c17e42fb85a60bea1bac2d706e90dde16b837686570b54195432985aa0ca20b9c12b02e505d6095817482e304ac0b8420382aa16f416041fb83f60824101818b086e10c426c8b53150e0e8433e89c2874323b4475817d0092063c1d085650c5a16d42e481690496074416085610b7b17a432e85bc8acb159430d8cf91195158609a812f001605521d0c17d0c0a182432a862d0ac216c42e4861902d2092c0e882c1025e17ac2df8154866f062c21b843116a611541d0833713860d4c03b8495039a129219bc2d30bde0f741ec804902fa174c126824b049223b4475818f0c0e238c1b683370c35238e16988ed11d60de44658565066f18b419b48cb85a618644af88cb063e0d1c03282fb000a0c440098b4491970b4c1968335168a0c4417146198016005400243378baa19040e981db03c2077c19b846d194a0c7a303c455119517be1b886190c36190c31686070baa30740e9832d066a07840ef8b4516d233ec50c43a1809205f42e9824d08aa0b4c47688eb073e0e8417f82fd068e0d4c4e1818f0bde0f6447145d383ae174c0b448e3868e05f402482490496232c18f833518f62d12465c8ed0c0a182432a862d0ba219040e981db03c2077c19b846f0be3147c28d45ef8646181430486550c5a174430b864103a60dbc0ee81db03c2077c16085ef0be219e419b846f07f214a219bc3371195126624c83470929232e1968331066a232c31dc2c1083618ec2f748cb91c623bc4658cfb885e0e6c1744cf986f20db22f2c5e5058133de16085f10bdd318e0eb816b0ba7318c2e94cf5823601d2679c35305fd33c6042805699df046c07d467d86a633922e5c67d0b9533b616a832b01e601e2675c12b08a6060c0b945638ac600122bcc62d0af119ae1f3832a8c57190c33543e187c2151431586390d0533a62868c4706e1339e08d80c699cb046c03c4c6180923182671c125012208b406a44bf897e10a2670c0e30151337e0e6808a99bb0a3429e449f8ab6127a66dc0bd02413366260853a99af09e42954cd58b4a163a669c42d05c9334621682e8999f113424b433b85b60d7c19d4675883619d408c4ccd81620342296c55707f212bc296460183c207945174157845e055a2c2c5850be21802665c09107f632fa664c6490b0718e42c14cc783720d9c03f4cc5824e08c40688cb709e5168e33b86390b45330e18880408b5b10bc21445758aea16b22b6c125046202442b64ca184f210042948ca109dd330613c8401020b04940824103824a040a2dfc6470b7d32fe093856c997b0b0406985e90b2719742c94cbb8bd20b0263ccc790581177609380d50106164c32e857e841f198c10785750bb932e611884ef01aa32de33085978c72165a65ac44d0921328e2558ca28ceb16943174581810a0d522b8c5710b01169633e85a48c4319d43104cb38256001a658c0d7018932be1ef8c96993b327416f4cad8146130a655cca705b932a61708ca7993a04ca652c35b189516762ce86730b2119162b886448bff197c2e0c6470bfd15ce2ba85c08adb03542c8856d0b3a040a083c125080209e429686770ae6168c08344a183720d9c2504ca384e614b2650c6590ce319cc3384c9f80260b842fd856b026932762da85f98c5a17e233ac65d0ce916662ba85989937313432c4c99808e0c7a64bc24f185532561b88c93800a18643218562981b07946064c9187be0dba647c1c302b131e62b785e898ef31e40834387883631dc1c34c8d8aaa0fbc2828c89883632242a24c8b88363144644cc6f0c5d321e35786b1000d19ee33d867d0cdd321613f8c83854e0b3a605c2cd058a302a640c2d118f60c941e582e898ff0c941aa45e78bce0b02173c2d105cd31c663882c098fb04245054c7b861e0d52639c205143918ee2ba863a8cb70a7c639456f8ade196a63cc41b0b3a19cc318438387de100c1b5841b070631de318861f8ce6187a31bc5730c6e106a63acb07074a2c3a639c21f09ae0b046288c718bca31be33e867a98db113c24345d98cba1762635c28303dd31a614181c3059d319e2a7849698cb0b4c0034c638c86171a630c31f183330640b44c5f885a10a262ec3491791316e61c861698b3116421445df8cfa177a62bc455085131562a584e898a7152c22a84908a931554208854898a315542a44c4f8582041c2f38c4d8ce61672625c55b093e0b0432286470bd531262ab855b08d5311e30b86698caa19a2311c67d0c45184633e861085ff0b4c17f465186de159e30d84b50ace194231ec6650c79311660f8322988715840024c4180920c8c60c816a987f01140c8816a987b172461dc0050ace159261cc6550c0916de00981348ad715ac2db4c3785aa0cfc1744c358b5e170a619c5f30c29303e0028c0f0269161e332858698630754614836e985f18b430d4c2d8c861862615c37103ae30a630d862d0ba9309e10381d6984b173c2d7c6650b5d308e0f081d49843190c2e94c1f800a181432a8560983b01241904c1b802604c260acc1505b930662e48c178c5a182260ac6030be719942f94c13810a01da608c133000a303e2d786650ab9303600781348b8b19542e24667810a00f22dcc6670b71302e09581a498130d8c0db8449093d) (q (ReplayFast.packedGroup 6 0x365e22c81709b2b098407c4d9397560c145d14d9189c6363e1e384e88aef15dc2fd4c5b87be316a6c6c17504fa05c26c5c45902e5316e1918c5b06e1095e12b8172993330e464c4d8982ea36140b84d87856202fc0904d85838609f41674d839afe0b826c0c0450ad135fe619836e9afb152c2704d7b892201bc24943bd877a0dca6bcc08f01a1179e149821f0bcd35de15984df0aa534be19e8d2e9aeb0f141e980c49ae704340524d718b3a03426b7c05b00aa07ce0e2808a83e307cc16481f091db23b41b74ca78026329c16f4d6d8ee21db42328744991310541528c889ad704ac2f44547854a151a323c37b0c8d35a61f480f69acf03c428c4d65884a145c07985188b43117413081728acb04142b285710b41358e11884f11ac3127c322865e9abf03f42c3809c9abb06bc1b3849f199202026adc45d1a6916162c2830c9a93003c6a44d598ade17ba6abcc2103a530660248c1918393556084805a9aa731442bcc6830b560452034c57900d135461f383768bbb00bc2ee4d4f8312014a6a6c01305c1352e1248c409a9307940994c15802630526a3c42b085135161308cea9a870d0c2df4d41889a10a269fc5f305bd34f661e816a9a77114c0c181709a73128466485649a6f0f7c1b84d3584c205d2192c32507d934ce27f86348b870b6400985c29a6311441a083269a5f11441934d2d855e34ae11b82169a5318dc5094d27987a05a2692c063010126ae10589aa9a471294165853e9a430fa41bb4d1f85ae001a68ec28303760b3a68dc4c10a3534661bd84b49a2f0dec50d4cb9803232e2689cc710a8d340661c832099f7125466bc1cd00ed31ee21c8d128cab004466b865491d30de41ec836e8cfb003449e463d866a0b8231dc1d70c0730842b145c38b86003400489fe8b87250c00889168933147428b82810a7d11b6143853e86130fa41ba421b86220bf210cc21b058a08620fdc3d9065a3072097c439025e193a098ccd705c104be097804902fa31ec19a8013086e10e4218867d11ce239422a849919f616c42fa813502620b8418485c90b86305c31e831f064211b41ac840507de07ec1d04309844e0cd40be804902d2059c13382951a0206ac3018203063e0c84184840507de18ea33ec04900260cd468b867d02fa004c22a8cfb06020ebc17e467d82fa01240b3816900260cd447484551a0233ec301867c9a2f17242fc8c1705ba19f633e831e9a2b081c4974c7b887231ec689c43708622d4a687c00f142131ee6878c7a9a230f1417d4d0f875e04bc21c843116c131ee18c843908620bfc17e8b4506a631ea686c08700a5342e0f484c68ccb042431b80a70156096412f86649a13335c16e4d07802e00242b14d0580122532681c4550b5915e62bc85c89a030a5400985af0be618f409a813105ba11b4133822703560d8c6254cff846218ea624c14b189133f62f085e699f70cd416e84990be933e6009800b12ad335e2f9800499a7085c668c237018504be2308439025d33360be8134998f06440b34cc589da12ca661cc3b0baa074a65cc0090ad1329608d8072994309646504ca383c6074a650c25f059d32361ea80a898ef1964338852898d318142e74c6187460e9c5394655866a0df432a4c49801604c2604c2fb0c2e0d1c61c832291df005c61d48ed985e16d224cc0490b8a30e43038167063e11b40c5849891c70a2c29f48cb83be003c33b467d86020d1c17d464d86fa193233bc1d30ce7309409a4665847a0b3a32ec5f50c0e11ba2d6c2d10b59195600882e0825f04bc327c43115a91936008864786da190e61982e08c6f042407c45f1892e0f641a38322825f04bc2188b36825f04bc2188b66866f042405541fb8c8a106a097c04909fa05f419b820903f6059c2e485c3185e16bc31e8c49086e1364218836d06e22d4c4758a8707de0f7409781d103c2077c0ee8b691432190c630846f08da14a41ad85c78c6e19da097c12f026a051c009800f00162d1450c895f01ae330a0fdc1fb066f05f4024831909fa0cdc2e98167049217242e185c7182e18f461081d3086207840ef8b6914321154321832108de0f642f84643865a0cd45a2839b085e0ba231fc12518ed18e614c8c8c8c6b155c65046338ab232e22b6c3fb0ad918c62ac8cc48c5f049c666433b87ee0cea316c55719ad18a62ac8ca28c4f08ec63445e3846a0852279c55909e513c62ac84f081ff049407f4101824a04022a2c5550a89151e2aa85468a8715542a1407b825201ea03ec12900f913be2ac84ee8a4f155c29340838252020a03fc12900fd126e2ad849a81ab049c06a40cf824e033a068c12701a1033609380cc81a7049c06945298aae14a2292c5570a4914ae2ab852a893b156c24e45ab8c7216aa2b4c5e30ad1175e2f185d68b1b178c2c645778bc615da2c5c62d0b15184e32386128c1f191c307461b8cba189a2edc65d0bb5186633986288c1b19cc30645e18ce61782304c6430c9d162632185888c0f195431f46058cca193220dc635083517be319841a8bdb18c420d45eb8c5e106a160c5ed058115762f582c0800b157400245698ad200122afc55f00090f862ab840709fe0fcc1f045e985a2001a089c123022504560918114822f048c08b411182460442040c1290101046609181188b7f0b44669452d84e614b22dec2d119a115960948cc68943) (ReplayFast.packedGroup 6 0x30fa4a8c24f12a126e60248047137115d62ba86849c1b38342624d9983c63662767c4e105660852766c51f03b21322765c3eb1bf92c160f18b04918f007c4634c3f865a385261ecc3d187d3b261028cc29d8f10d45264ec5841628e2761c2050c7517fe27885ff06193b060be81669d7f10d45c54ebd97be10d45a84ebb870228921a6c34d05fd3ae621a8bde9d6f0fac6fd4eb593f610d45024eb3886a2c0a18ec0030bf230bc18e82e09d630b1c0c445f58bea0b82059c09b0166074a757c3eb06513ab621a8bb09d5710d45ec4655808e1952463cc3b118d3aa601181309d4f0a2c28c4ea5810a01526cecd9d05c1387e6a68d9d9c3e0dba1a7c34f1b393a8e1bf836e9d4307340e5803e8c8f0e94323460f83c6180a12ec25d02e9106e307841a953737ac0bb82491b99172e54d8c55153106562e581949d3f380c65b80d29c7b068469d4c9b8ade380a5aec43316b904162008279193604126ebc3811c792efe0f28bbe85ef0df417985691bad0bce17b82f3186533b66f581a106a233b274cc37d1d313a761be837b14c936c61be837b14c130960e384a48c9730940ea45998b3219e21d0c37f1b6105561d081550ae6192a74dc1e103be28aa74cc37b14553a5e1be8dd69d2b0f2c1e7866695fb29140078afc9d2710cc50c4e91887610cc5b44e8f802600444fd4e8d802600445044e8b87d60caa744c00f03be04ca743c02700362572742c23303d93a0e0ef8c0e918f17244634e818042009c4de4e7f887610cc5a24e2d801e077c7164ccd801e077c6664e7d84ea04126ecc00f1bb139ee042803a9cf302140294e7788662cda73ac3b91af939ce181894a9ce308ec0ad4e6f95da053c5674ca980260df40ef8ca89cdb078c04d466d8bae19b26a4c56b1a9139ae21d843315a9383e733803a8aef06fc167403594a226141be801302a2005c065830b1c1e15dc01a4c9b9936380a734c51f0a2d360e195832707b20cb46c14d0186a234c2649c025192636c22facd010be9399e0758e6587a600fa731c17f02e5398671e86149cbf04240534e5d838e073402b4e5b8506062272cc1ef050a029a653c30b02a2329a72bc2cb050a0a0c72ac08b00a5394e13d81ee9c7b004c71e4607826a11bc30385b09c3737bc70d89be985330a41b64e51860a329a727c43b13b5268621889a08c07180c0ea4d09860a3422726c3451add392e15b84e29c9305dc33b49df9c46277a4d6c31305f922f62a58516914f0bb44d6489f917a229c058889e9c8f128c2484e45856a0482721c1bf0115266e4cd89a303be2732720c10b059d38fe0998d579aae16ca0c3c5750cc506160c38185059d266e0f081e5133538f62d785f30c0a04cc16f844b096531a663484b49c77152c2714e398526080a71bccb701a9375e00882f18c3a17ec1b682f105bd0f961f28dd69c6b16bc2e78c22863b0c741b74e338276074a718c1771aa9272e21a89ca9c5b093c7164e2f829a0c0c6534e2d82fa30d46f64e2b865a35326f7c43b1bdd095e0c0825693bf267c1c089de9c5307040d24e27814a38961e780aa9aff0c9c195832d07b235fc6a64e2386f60df44d14e1f87b2387a710c34d1b39387e19683289c3b05dc02d4e1b886a276270cc17f033205c270bcc9306dd37be21989c299ff049c67f465b8aaa196a65ec1271979310e0238c4280d301140344c898246322231cc4070c711576149855c8bcf099c2f34633824e18ca24ec1b9093935e61148d78820f155c0834c9988023262228c4511bdd057e217839b05cd05760af82cd02b919ae16b866a8c5b100431645e3855e178a70ac45f0651384e15c85529c230ae40904da5855a3692707c00d06160b7a706c28b0a79095e22e82569c170b1c1668214893b0d9c03f8cc9093938260dd81a48abb099c10f855c9c0f06f4702c2af0349380e11884f09c030efc17e4cbd846232f26ffc4750851351e2268d468acf07842b3836c9bfb152c28e449d837212726fdc45106820ca262cc12b18b137e60bb81728a8f10542a34c7798ee13ca6fbc45d0a3517be2f7861b0755331e4758a0906fa2bf2475c37b06fe27fa463c045198d231647588c7029a2312475c14b02a223aa6fac4a909dd37ce020808a9be3117c1934def867a0ca26f6c17d1b9a05a26f5c459034205d26f4c0270ad1379e0b48c35986a04d26f2c28303d901a6034816a9bc7113c297851a9bc3182c1914ddf8ba2185c0ea836f03b20de40554ddd985a374a6edc4c3047e13226ecc1df026a07540bb824902e5126622d84989baf0ddc6eac3c306e9374e1be836e988f0f7c1b78c470a1534d622e81a11a6937461d38c2a9b9f0df46c14dcd800619ce33981d49b97129424a4dc983be07526e3c0d10b2632ea6b8cd710205371620a82a5022d326613c85288057162c2fc8c3b013600ac16f4c4380420d2464c8c429b870f14020449f83720d9c24f4dc1883e130c263828704760b3a150c05f054204626dfc2d305aa0d526dec32f066617ba6ddc23109dd36e61e583c305f930ce1b68c3305bd33661438cd89b6f14bc28c4db588b610a26d9c45706a20c9a6d8c3a506d936be2558aa29b5b14f42644dab86060b726d4c37b1b05369e25284929b4b14542a94da38566154a6d0c491092e367e0e084a49b3b0bec1e282fe9b3708dc10a4b3d87be2cf26ccc5210969))) (q (ReplayFast.packedGroup 6 0xde421283291642108419a8b27090e05dc1418de5026a0b142da82630b16203477a809c887f2c2457e8acd16360e6c50681df0faa0de42128d1b049230c41c58b228737276443e8afd06f22c24566839b07262c74591801306de18542f982df087e2c9257ec9d9084a02841948b211612108417483750986131c58e8b23050e2bf419a8b270a5e2cb41ef885906fa2834594c63716520aac1314afd959a028421082e9163a004c4ec8b09098e0764261851f06ea2c8c2128329164220cc41d837d07be2834596852f164e38c430349d987a20f1c4ec40a195fa0ddc59180a114fa0cb45848b2510fe387c0628d7501be0bf46948b1e9c3f220c5848b1b084207d40e985d50bf2387c26184c704660a1c0f6821701b60ac40614e1f96122b341bc83951e1d21fe27c83d50a130314061843d8562085a050cafd1612028427a84e0814321fc57e8b09094e13d427282b31106152c05087d11c3e21cc143821503da098c29e80fb015a02ec04684770db221bc21e863081432bf458484f509ca2c6c43f81f51106074c2a58b2d0a82142476580a119b9220e5848b1b159a10840ec81df098e141e1cc8a0c814302842ea85d10bf219a42838afd06ee2c8c1968acd06d60f7c6a688831641142657e8b0909ea13940fa854101422c6c0eb85d10cd2152c2848b2c9107114458e487f81422bf41bb8b231612108443a887f06d6218c441881109ea0e6426284e504f63a12441cafd161210847868eca81432bf45848421084a147c05082491cc2146c5968ecb0a02220c07d8e131e1b13d4595c4c5098613941428233014607b2050cafd06ee2c8c0508809101a0dac4038db91361028628f8f0d165a2cac28f8f0d165a109428b82ad15fa2c242108f110142085c1198239098902865848421018a0f5426284c304f608f405081ec9e23147c7868b2d084a22f2787cd4d16392cae212851715fa0ddc591854b14fb29f458d8b2b04323b447874f0d95fa0ddc5918b1b09fa3c3407b827f04c60ab415384e9018e2cac7688a7d1e1f0e9c3f74f0d89fa2c2421082ab04c609ec785c4c9079a1312784c263055603da782c5d71dff02740ea8ef581fa3b2e12480f895fb0f1457e4ebb92a605445924e8d9dea2c7a594c10901ed2c2658483c51651398612484250a3e140c28d8b2c9c930dec6194db5871a0dca594cb1b159a2ca40f08db506e62c8c72481f1141a0dfc3e64e499b6a2c2472483d3015139266da8373164639240f78233047e08f470f80c509ca29f41d38b2a9c932c2414283d3014d387e58d8233047e08f43f780c509ca3b426dac3cb16132c245924d819c3a04d2694cacd02ba254c18381510ead33b63e187cb05da1f42584cb0908662c7a644c28703dd31261e182e696132ca458d8acd08420bf41cf83af16462c2458e8db905cd2c260f0837b1cc20db257ec8ef1dfe2c7c1da82fc93b30bf44d8cb1f11df10cc59247b7867e0b923d8c7b10eea11943db45d386f63aea0b2c24f1861000e21d8f0502ca00340088013000608147108add128a280408488ef0ba6318c0bb819100a602144d848ef8492093c31b83eb1611059621a816491cf042472a4203840a008c10141658876059232dc40d0cb523962aa8c888b730b546da455f9d1a2bf20bcc45719d900ae008802a82cb38845818e2108ae3c141028179029638fc0ef81d90abe2e2c0b28f088abf08140a5801711de3b0c2da85bb189205140b18b8a82cb15ac2eb8c4902ca075a101c0450abe3b242dc8191028a04b44634201821203d20fcc23d03dd05e60bc81f91c422b4a0fcc1791c920b5400384251e0a38844d88add008a3b0c21c8249049e2c1c7658b0882f3392416a80071e0a388421289d911ca239c4df8b1f003a01146c080051876387c2d785d506f20df46948a1303f2080419b81d9181e04cc0bc817b040527662128b8b13b201147854e4985aa001c782834f16060d3c7248b529a53074c0eb81df0492093c69483eb16b53926212834f040a2e2c4c080851e1a175c7248e1e9e1b074c0eb81df0492093c526863707d62faa785c0231d9215a40ec81df1e13387c5268379066d39261bc837d149a042419b805303b23922783c19118c53c1616a8cb2833306641674f0392b23c0621a89809dff2cac2188b249dfb14bc28b4efb886a2e6a77cc43517d13bde21b89609deb10dc5954df9849237e46074ec980463b226cec61d0bf6367270fc61d0bf6387a779c2d5000d38be0ef8e2e98db14bc6364eaf8a3e3aba619c01318653abe0bb84869d17116c7574e3788b63a2a614ce3709e5177e21c8bdc84a7177c1294c27874630a46134ef187861392766c43316d919b622b84288c870d4432144d989b2134c33681d68c5710e45d7450b984218ac0ea8ecd0a1537461048dd09ddf10e4776c43b14a13bae29784809dd30724045466d8cda1432773c04718753b9621a8bfc9c6738cc7444ee3846a085a770c43516213b7e020803d1dbb07240ad49ad876e26b2327c64f15b130fe0088c3e8c870df4008832706560cb41ec86429db714bc26446438c86374a477c00d11dd3b0e0118ec28c770124127863a9db3093c6204ed780920c8a61ec01f049e011461e4d3f860234fa76ac1c51cb53b4e63c84ee9da329f41048b2a987f0df41b78c3f05c1355e6ab8e88918f01144634c3f87b2) (q (ReplayFast.packedGroup 6 0xa40ae4a6194c2077c0f28bba94c339445304bbf812a0352532c2cb0592056a52cc28b025611e40e381889487290c74e8a58946b28d40ef8bbe946b28d40f08a649cc304ac7844e5183c228ca71cc27d01f138c621084c90156286a70fc14b029a25aa6fec1910f6137d66af80f89b9f128c24a4d818b4632626afc12b04f63c226abc14d18ed2046408880f0952201a694c0130c0d346e21284949a2f052c3a94c8d880a0fc61ab83f0991304ac02a8ed500b5321e16582cd03d91a464fb8a1b040a28da330c4211b721e2433083c7078a0f241db83b50f2a0bec3c086b704320d4c3bd8c871b8600f40e4815b058a08ec0908ce10ef2131c38b84ad012a02bc4fb46619b720bf41e8831307a61e540ae8745197219842208c8c8cc30bf41e986b707a21e54118831305fe36e43c482331a1202b406182b1042e132c68b8691005a034c2cb86611bea36ec3cb84a71911345e036808b0596344672f81ec9a133b3c10c4cb982ba1d1435b87950f1210843bc84c7015212b404a891b192b28240a88a60991b0f4c35b83d10f2a1e346ba84e50ef6134405a8ac4990f05743a2844b0066320e4af8993040e25ca636c22f088e13c262fc1b9010130a611e80ea983f046c0614b6381ee09fc131494d81ae030a48dc91b128225340f1891692372d8c4bb81e512352d8e0f081df12492d264c8894b03c225ca596c4551bf9205e023834918b5205640a881708512c9e280863487770eec6904b2587be373a584c3a5004a325257ec42b18d92b3660f8c1c94fb113c1688c5e915b3354088489b86fa30ca44ac8ad112a00bc44d45bf83be355a19ec33d0b7d23061bd8e509157111c31848a99156230405888a8915702d405788aa941b0c6c64a49019972182a47fc01b1a1123f606d8399014d083e10784f091f70f3464648f7878e23761e6837291a30f241e783729127351c2524891858a0b0c0f6488f850e14ea41dc4e50aa51bbe28885528d7b1444709467b881a14042a2867b0a511616018844b0b0a02021f8c31b07e217b430c83e2861b0bb418646ad85da0d2a344c6ad0d12048c09286ed0ddd1ab6356823711b91ab63448125024e1aac35680068d1b06fc0de803a8cc71c9c35e888f000d15ce2b986628d131a3415886890e3b08dc4684689824e04a438e80850d121a1c003471d8d1a0ac438e80891c8220ec0b0868d0e3a0224076804b0562049c3938891000e069435e48919816223e35b81630d751af635c81630d791c9e36386c9000d1c7634682b110760584093812911fe00ec4478e071122058c07688928d1b049c3468123190d1c6615785768d1b23dc11b868d0e32042c41d81230112321416782af11f61c9c0b1871c91f7048c41d8007119e058c38d471982461c62346c1290246012c34648f78252048c346c68b0d191cce3998731000d1cae394872b000d1c6638b8719000d233e3928727000d20ee0928127119e20ec35688fa9077240447e883b01da23da480c83b11fa24040768d8a920323f415888cf11ff00ec11a888291fb049c46781230d6223ee659883a91ef11640258172919f20ec11b88cf11bb0ac4468c0bb0429233e11b812b024a048c46e86ef025602240258007190a108c0b948cd919a23dc46783811201233646888cd06fe23ea468c37b06fa234246cc8fd11b20e9447f46ef8dde001a4ecc4231cc523c612d817491bf0a140f648dd825604a4091868d8d1a001a45ec2b11dc5220e14482cf0386071401d483b91ba10d4478419f8466320a0ccc19f0331203663083a5160d16ce63a8a7a8b1316245a18b4906fe28422c4c5891a2e285a2c4c38106fa2d8a284c23d0181141e68883c0887f099c11385e482bf0abc0e082ce8267115445e40a18142057c1bc843f07b22c2446e88df16362b341ca8b1d07320e2c6dc8013141a2c8c58f836f1862185430e85870b5e17cc2eb809b013a04d409982df03a6088c13581b106060c1471c439b89860a1c0f6415f961210841cd84c302be131c14381ed046608f42838b230a1213940628a7c8a13141c591842116120e6c263815f09860a1c0f6823b047a28341e28dc305ce254c58e8b2506160df440d450788422c241cd84c702be130c14381ed047608f41b983af078a370c58f8d291649057e1cd8b09094e2c6c046850706e60ebc1d883b307920f1458f82191da2057c36187e30ff22c741188303060a30a2283c43f01420f645848acd1646141c1cf83c9078a0dc40af8615163a16bc0098133028e370c75d450796462c24210844303d20e6c050850709c21394159821501b6029c07780c28a0f29f406d850887372c241e384f510fe0dcc1cd4443991a131a21fcb0916362b340ec81df141a220c1cc8c8c873729f459140a196122bf4283839b165a2b3458d81df15fa1094050832916422c2421f82491a36378c3e38b27066a0e5458e443f887e162c2ea8acd1b922c6a21fcacd001e2c6c0ef8afd06f2027477a864b01fa2b340078b1b03be02846c0439b959a003c58d81df15fa0de41cd858918423bfa1cdcacd15fa2c2421280a106522c841cd83df16460e3c58e8b1b001e0de42d985f71d120b7c2218b2487372bf41bc8b0916362b341cd8a0d03be003c21f8b1d071e2c8c1b78c310c2a357c765443f887e2c2457e8acd16360e6c50681df0faa130400780a11076) (ReplayFast.packedGroup 6 0x11ce25282cb0a71016625b889308520b2c0e381cd08e211cc66e805887070d7c16d809507053eee0198cbe9f7300cc06a4fb786be233420dc33b07ee106a239c4730a7912ee11f84bb03dd360615285449a9336046604cc583ca33140a68d490ca5226e181889a92d325a416c893f014225ac0ae8317029a3bf618187569db710ac76d4c53889e3bf2328c37f03ca194260ac335182a0c8261bc3b301be031220ecc37067e10741934bd19aea0bf22b9c45518a6125c0e08e0482af112c5e8857302ad3ed61ef816492f70a9c15880f4924324844bd8009147d2486008800d12413ece6d88bca85f30be41b583228bcf077c5da837d1749178613381d10bce17841284fb18b12052c5114d85844602d406846218a5218841c24d79855236120cfc27b033d167604782710b3a35e20bac2ad056e05d26c4c1bd059a0b1c22e8d889f5f100465f4ef1879a3bc26d9c33f1b653eb616182cb0349342e27c83991a153eae0378e428b7b0d0419e83cb0b793ea61198217058607ba7d3c1991ab53e96494821109c9396672c80a89f4703dc7c180f89f430b2c16681ee99570c140a58caa9f3f0f542724f9d861605446554d9587d636526eac3e71baa0dda1c9c393061137561f38dd498bb0f2405349cf98ba273a2cec59d02053e262068f889eff10347bf462f8c5e0a5c20780b10b1e3e6e2d281149f3302ec0904d7181220fec6b84f978a96115424946ad86b21ab27cac06d1c213e4e04883fb02013e160178f849f233d1c63989ec99930adc2a94c5f85020b3a24fc49f1992317a7c7c1250802171c316438785b60e1a5e8c22b09e52e7e28780f896fb2e7c5e8824f16f911d623a84a49f1b11dc2524f8b852e045a7c4c4cd0a893e1e0578f858446034a2f7c36b080617ba7c1c2ab02413e06678828900a93dfe26b85448d5b102c35646ef855a1bba62fc36718bd2efe1148bbe9efb02547bc4f7b8162034a7bcc36504521772697c27b05520b3a228cd2f085a1144640833c9eb707843e84929848608e412289290d860f447a2823f047224a43de824509f2090c02088fb12353d5e09b879a8d3b1a747ab8686925324a427c8421048608fc11c824509ee0f1c1e883cd11f6031402082e706e63d947bb8e6f1eb6032c639c20918e53dde7b38f489a2b25e468a893a9eeb06dc0d8879292f33d9c10589789e673ccc3614f5b9cde1b0c36a8f5b0b113dce369803310313d0e3fb8d390d3124e608d80c092533d0c11f82430e9613e411c8245078e0f4402086b3018a3b2c494892f03c224e27b8c2071edf2a741d18a9e9e8700a412182450d66108411c83c707a20f340628ecb0eae0bf41738f4315570c141838aaa9edb2a9453d81e1158d3dae01787569ed3077c4a54f67841208144b04f639ec624da7b2cf6119063d8e494814d12553d867378f5b14da3d7e0a88a869eb7052c7ad4f5d929e24f473982070fc53d6e0a78207162139be737814b02a22cda7abc0310d9528164fd814f1409251e0a68946810716542b88082928b3d6c4a28f5703be1d3c0a68922928b10ec4a24f5b8f7a1d2c6418207029a253a7acc961086e25627abc1df040e249a7aac14d12ae0c0c4ac4f53829a2462739c9451ce6250a7a4cf4912813d463af875705da1d9234ec02d00661a727a7c10901492bb65768d931e913d3613880fe8eff04ac131877f0f7a1d2c3e087c3006625447a48963029a081c4c949638256028412789628eff1dfc3a787570ea607447a5cd9312de25c418189729b27364c183830b173d2bb64a08ae7060e2bb23bfcf4b0efe1f843ff812d006625044a7820712793d2e7a58f45006607443c0812d1cdd3d2e4a8812d0ef607447a4c955029a25ca4a8c12b127e25444a04f47840a081c4fc4f458e9e00cc3f14915922a1f0a7a1cf3d1d9600cc7814ecb8e9e02d43b249158fc61d5c40f881b016a3cd404a89151d953d067a182ed0ebe3d043c34f438eca1e347a0c033025a24a2454c3c11e7e3cf44544f3f9e7e1fbc05787349e7f02c405a87229e7b2a9c559830b126522a61e088a90eae207c79a8a73029624ca48ac14b12293cee0e889ee9e73025404787009e6f01bc6054f3595062a341d18a849e671acc09b86ba9e631dec02586f69e5f03041e04f2d849a10547964f19846a3c62796c24f1e5704542ba85449e53103c20a88789e4f12b411584ee9e4b027c0f64d2b854e34aa784cf0915693c8e21d8bae9e4310ec5f04f1f82560aa45b14f1d884a125a714ce2909213bee0958efb01413c6e1db82fc9e330acc10b4f1787860c2278ac7ef05da1f8a789c1bd03493c461e583c506e53c3e1a182e89a5b030c69680c69e1b10ec55a4f0988762a3277fca8d1deb10d45624c9d805200b477a48f98026327409a438386d623e41c14ef582ba1d2a76ac097012a1aaa768c88910c612b43ee439b884207c411e839a9d9f03940534ecb93f627fc48b8a050616053c3ab4ebb862e331c75d8943128a0c0c74c4ebb998e053c568830b1d3320a42238826998f1db43b784450ead1aa601e84210256396c0c480a505920a2c0ac86a9105613143ee87710062246a5bfc84d05da20a257cc28104c52bbe0f18aee9447331c57c8b0d0702280a31ec0130c79174e2e98b7f06fe288a5c1ce9917053a76120805b00aa070c01bc03702b1398e120815a9ca3)))) (q (q (ReplayFast.packedGroup 6 0x22fa358c27704e622c22ecc2ed1e7916661d189f48a5b2efc2cc852c820f12bc04b8106881b103437743fd87fa17641fc83fb114517661fe88a10802230a1fec3f707fa0ffc45244798246049c466889888eb096428c441785a60b540368354870711d425d85d907a20f541e683c707060b54168805908f20b5c35c81cd1be6016c07880ed183e105c3e287830eb220743668821104a1cac09680b106d629d220bc5d907aa0f4402083cd05aa0b4402c84bb08f20b4c35883830d72073425d85d911f611e416883d507a2010436883cd078e0b4c36484170dd61d0c35a81df1bfe290235ac2d113fe250c04a86b48d930b5c16884fb04721b2451189430ec51b2620b82d105a61b24530891b03be280a368c28109ea13dc650853a8d73176416a82d100b211e402b46b18d621ae45c146c588762f2a23cc1c708f2129235cc6b10d7204b43e782db0f911ae63c582db0f091ac63b182db0eb9105e16882d31e950e0e2ec84bb078e0f341ea83d111f6105c362872d070620743668801012a1b443668821018a1d343f243838e5a1b1420b84bb0bb223ec1e883d5079a0f1c16b82d105aa11d402086d10d621d54252847708f214bc3a183ed0ea2231409686b90f1e1e141c187908eab1ac406281c703821d0c3a8812d0efa1ae43bb878f016a025409b89ec8ea303143b387550d6a1d4404a874d816a3cea358c2d105a62e0c73986b10d691d0e16882d30f16196c3b1472d8d8a105c3758475839611d2375c5d907aa12ec36083d10f8a0f1c16882d300821d340198e730d921b461e3887f04311b26360874d00661f4c16882d3018a1efc05a8f55126d1b1620b84bb0bb223ec1e883d5079a0f1c16b82d109f6348c121823908ee010406286c50f8a1f4c3e786c10f921efc3a682db016a3ec449846c580820b44169891b0da2364c35886c503a21b22368c2d705a2207444987588d630b441698d9300661d540e88750882f17641e883d5079a0f1c27a84f7082e1ac414686d08d63105c69186b10da3152c29d46b185ae0b54299867587da03e220bcd2308ee0b5c16a84170a760fb414680f88833077c0f28aa2882f0b5427e8d9109960b4c299815f199e0d54251805d183e0b3c14882b10832105a2bac4a3059d106609181270d61105e2ba841710f6103c3a144178832105c472840d0e6d15d636886eb0cea215c39988690aea1b5a375c8210e5620c42ba86cc8ceb0fdc168835f05b61bbc43d87430dd602c446b86748ddf155464546d190721b4439688410aeb02c46c085750225176602184bb850e12ea021c8fb0085016623b83448087016449485d314b2108402185d9078e0f341ea83d10d7e1adc35982fd05ce1b2c020865a8bb324a42e98a59078e0f341e888230e961d842ec809509ea21fc37782190ea63b2c79d874e904703241e8804108420f3417383c705fa079c40d87890f9a196e0968b8283cf03241e8804108420f3417383c705fa0dcc49481e709f621fc10c865b0066245232dc219122e3d247b180951ece1ef20f3c0c907a2010421083cd05ce0f1c1b984db09ea0314449865b0b123d8c3de82051e91010e02c89290ba6108402181e701920f1c1e683d109ea0dcc17e82e70082176432d891b0f9a1f0c5118f5512fa36c44c5465b88420b9c0198fb11035176621082e706e6296409587450e961d843ab8a2308e202540be88eb148611dc3ad4227811e02443e641e787aa016449485d30d7e1acc0f381cd0076089c48d83d10d39079e02c804314b217646c886e9099613740f3840d0db1176602c80430256364426e82130bb2307c0d245d9894a11dc0218a591252108409584dd0426089c1678281079a198c1b986d505d211c22e9c1cb02b5089e27a804283cf24a41ea82151c161afc37486b705220abc158815b0aaa09bc35d86af0d6606a40918c51044e31c2021ca5912520f541e683c709f60f4447b887f094e0864021848d0d9e079c36c86bf0d861ba435b86bb09ae09bc0d4865b11b623d40ef88d483cf086452c812703ce1fac3c488550f9a219c3d3826f0352196a0f3c12704320bf452c882310f21e343f787d10f5609bc11180950352174c7c885d903cd208e093821914b2208c05a877b0f3a1ef43fe826f03520a8c11480950aaa103416083870b2e1f9c5df8477094a072c7a24823824e086479a88230ef61e743de87fd04de06a41518229012a15546e34823902a02543ef84d71e1120567a389ee8d9f0864417881b0f861f8c365881f012a02d426b89f88087086421084250efe11dc297832707da010c411881510361f8c40c86cb103e0c6c1b580b51571010e212877f08ee0c9c17e842105ce010c36a86d90dba1b3c369831b05b60bb45e3477f884a3682021c21905fa296429a852f172a0b1c0e681cb00861dfa5cac21905fa056c1678ccf00820ad44548f3f1e8233b220dc3590aaa104420d4b83928639cc185830516052bee0d5802d1a49250e4a18afb029e2b4248bc9231ea6245a1c3c35f07ee0e1a2e9c555054632ea25bc5551a2511d6121815a88e3174c5c18b9480b311d4165805908e214fa02cc059096e315a23ac05908ea315a7deca31146e0dec51648eb85b628b45228a3f03c223aa6ffc91d14070c1c51d4893944629840a685888a730dac239ca0314b60784518405980b211cc238c4711bfd) (q (ReplayFast.packedGroup 6 0x214457f48698842004c005800f0212249c5238851862a0b9a420c3731dca2d92418c42507d614723c1c7111df51c4e33f87110e2621043c180c70ffa1fbc3f0812b10623cb454c47838e221e0c10c48418e222104416c82d018d2106389867f0e2213f410c87ef08d220c61e781ea8f8b0114783475d83b6077425b4469843211a43fe47138cfe1c440fa829d018e1f1443c80b9151a07dc418824906f23ca408a8d210b4e16a456186710ade1d742538713097213bc4454713884a13f428b888d01e23264389475d94f610945638f6d18621d741ec8e689063109428c881303a220c43ef47c589fa11a405780b9079e1b6233fc71109fa1cd43a0867f0e621f1410c8723053e135c7bf86810b26210442888690d5e3cfc1118d8501a62a3453d808d0296077c38a871f04761e12434c67f079e1cc2428c73504321c8c26b88511549210639a87410e221f1410c872309ae19fc39884250a322104428cf3f079e1aba420c8cf04321c8c55281d10e3e20c626081f1014603d23e2c67f0e621e0e1e780c28e732964249467f8e821cd4388842506f20dcc33f87830a3a1ce41b587c5043220b666885c68f8b1cd4063872309ae2edc5b28205158519fe3a087350e22109427e85190e7e1f1449485c7018e1c8c14f84d71efe19fc34086710b2620b425384af1ca61c7a416c5c70e461cfc1bc8421105a132413d8c9903da1bb4046809f1b0a1aba3e2c73f06f21cd421084c30e7a12a426687c5105a34ac063482d97822dbc10c8ac7040a1c8a3e2c0c30d5e086479f8ac68f070de41b987350e821c4427e8513119e0a643c1873d099a3e2433f8681189a15bc2c98f270e3e1f1406186af04323cfc6dd823115860dfc06847c586f20e6c046809f0dda09ac1fd81028f071d0439a87110f8a135c3c187228f8b12ec38f8513119e1c443e280c70e4607445528f3f07aa1aba3e2c7110f071e0c10c471189c224a427487c5055e1c423e2c7c510461382412c3fb07ee1bf2411c3831f2d207616d86ea8f930abc24b461b875a186c2d447c589c224a427484250a320a9c388c783042911a679482a51e55119e2338469110d1bfe51a8a0715de2c4a32dc76d104e1e4c32d87d88af315e42a346fb8ab6156444246eb97061bac0a8814b16891bae344897c885322bc44b802f1139106e214875b0ebe1d843ab841b0ee51b9e15b82a90a311a267aa8e728b8f0a9c10b457788161f122bac69d1ec50afe48b86eb140907ae087839f1e7e02e43614035885614bc2618edb047e00d4141844f03d6120415f8185055a0ae402880f4857f113c297851904be06120f5c44f0a5e071c40e4035885614bc2618edb047e113c23084a709fa120c0f583c70aee00d43e48489057215d428d83d507a2307c07780c500a6128c04582cf00521a2413285c71a9220b4432885110ee1b9c66583fb08160d6404882bf0c7d171e38187110e0e1bec37f855707f2149420583590b8d15d62bb87c90572113c215852f0906130c76d823f0ae91f26227852f0f9100d62bb844f0a5e00d43e4c51901e6314a01ac577089e10ac297848309863b6c11f84891c2200d465081c119ad00d62bb842b0a5e130c22781eb078e129c27e851b01de00d443b8d490e0d00d676d8577085614bc2618e1115fa113c0f582d10a3603bc02983d5014e021427a82d3065a076401a87c88fcb0a9c10a478387aa030a2bbcedb085614bc261823f15fa113c2418783089e14bc2bb87e50a32128c65047e58912145403a804d01e915de6298de3091209ec15680790aee01d23c1c42b0a5e130c76d823f104610ac29784c307a21f943c14823889e10ac29785d309052076167854f101b328428c47e587aa01023c1c44f085614bc24184c31db608fc66f8e570e8607b22ccc3a704161fba0f5c1eb18a63b6c297844f0a3209ec21584c3047e1f920f5c78315fa113c215852f09060cb42618edb047e07641ea83d1078e13d421484890a9e128c17382ff042e056c167887f00820a140f580350eca1fbc36c881f10aa1c145768f65012231ca01ac599074a0e9c4068bcf006a2fa22ccc3690b3220041d18c6112662acc54e8aa702a232a2400c93b14f62b14557800d1f391e0e227842b0a5e120c2618edb047e1e0c6298de3055a15d613d85748f0710ac22787830a5e130c76d823f0f92146413d87e583da03c41ea80a68f930e7c1b9844f08562bf42978483065a130c76d823f03b20f541e884f50ba6010417382fd10fe153c25182cf03d624843e48ebd075226345878bfd1f3a2f523e4ca75150a2ac45548cab12691f161ac8f8e8f0b09ec0f64783889e10ac29784c31db6129c27e83d5078e1e14142842910aa1e0c36c80910e091e1676d842b0a5e130c3c2823f03d91e16046844f085614bc26184a709fa0f1c214878390aa21d43c682770c430fe4310477d928625f40a689568eef380c2feccb701a10be62b485fd0c160be4178475d83c231a4611475989b6368a328c6511d5e23b4606475584c22cb23a8ca8705a610cc541474d9d1e343c5684155889205523a1c10900a51cb60228ec08e570b5c6a046ef85ae32ca375c14b02a22862368cb0d03c62baa2ccc9f30b3227e2366c6cd13ee2ab41be8ac08d9b1ad44fa838115511b260a88a608d7329e453881e313d51ad61bf837b13e11ac635888b904de) (ReplayFast.packedGroup 6 0x24a443980b91012009c2108237047a1fbc27287d103a203ec2878875098a12ac551818f9672082c5e040b9804e144443a80b9031e083479f86d9043e24a411e81f6843f02e4013851110ea063c1068f3f0db2129c72987d109560f54439418f86da02e439a8027055a145443584090a2221d41f984fd097a21cc49482150fde3cfc14e86d909a61f44139821f031d134e13d8f2501ed12f61b680b90e6a009c156851510d61024288887507e613f408c87ef1e7e0a7411286d9097a063c132827304f21f447928704831f155c091812b0a5219bc33c85a519ee045c0d3805d031e134a25ec557024604ac11e82410fa21d9413985290cde19e42d28cf7022e06ac0d8805d0f5638243c6436d8172009c156851510d6144443a83f3084204ac27e80a106da12f443985250fde382c10a8235033e08743b287d1098a09cc6ab8ae08a4b04ac05081f5040a082c2728b7a897b24a410a83e39e7e0f5436c436d8256028405c80270a2221d410687ef1e7e081410586d91f3e2dea106c2191c16136c0cf81f790e612ac3e840b9804e1454288887506ee092409584fd01722a545488a6f01ee07dc253836c83ef10840958a9703ee1fbc10c84db165507de0958a91014207d410385ca81731cd4013851510d6144443a811903ee1fbc25380b9053a10241f984fd022a169c2d486710c32176c294852507c60af4097820c83ef009c39a81190fde02e428888750a2a2a8c0fb87d11ca607c4494887301ee12a4051885483ef29c4551851110ea076420c84ab13de23ec43941198a96086205cc29d03ea14544358511055a13f405c84bd03ee04642bc87d10a963db22bcce5303e224a411e823b011a139443986d90eca29ec0a687768233102443a83f30492129c08c811503aa169c2e886710c32171429483e304ee05a602481688233129c43a85570246108409581d904e6131429489290cde19e42d28cf70232069c0c6805d09a70b3c7d687aa897b2a34272892909ea29b45458e531eb502e628a83770a2221d4124820714da2a1405c8a8b06db078461187d10baa394c617892906da12a443940b98a2a0ddc5428a6d0a22092421080b903b23c2a05cc1d50baa174461785c506da37b41bc80351511009e3888027017212f443c821909aa1fba25ec67f017221e41528f2909fa02b42bc40b9804e04ac05c8439014111ae3dd84cd0f6910fe40984cd101d094e12985e485230e8c1d38a92817302e40138711052210fc269821906460c0c49487fd040e08242e787df1ca612f41b9846b1e69173e53681d903be23ec7c8443f804e1c44148821906460c0c05c84250a3212ec21f87fd102607443ef443f89a6009a148c67f1e521c44212812b09fa02b469680c7018608dc2e382170a320a4416182c7087e14bc0c4857910261eec0b1879888d3203c0b187b4887f1c4406380c3046e085c16382910b8e34b405680270cfe3ca409183d51f52076c23481590b9e1554266880f0f6a10fc3b745cf8246204c3dd888b0ee6156421fc1ab1f3610fa26bc4d703be078452744d7960a2802234c0df018507f623986d103be11ca0edc7df099a1f6a05cc027086e02e4013867f0e22076c10c81fd05fa0c8c1e883028647133426887fc8607222c26b87f883fb086454e81fd03d61ff426683d50ff1076e05c80270e22109469680c7018608dc2e3851d07b2076c18187bb099a0f543da4303966204ac5ba84250322272424b834706a22ea406d80df00920c8c517890112e102e60138711084a04ac05c83031a5a031c06187ab046e171c28c880903b62dd40b187390f190c0e43c82190fde133c0fe846b10e507f654e820b1661044e4d589ba817310dc01340b78476394a013c67f1e521c4427e8027167602dc0638aa51e7e044c05c81fd0db221e46c086810ade0c0a198caf30842004c3db8ba6860710841e783d307aa0bf4173881f10e62ebc5d3830309e1044e0138711016e031c552867f0fde07ac6908bb7074a076c5d740b78e22009c10c80c303b62ebc04cc43b1675009e33f87110e26009c04c882d04920dcc794812b09fa086423487fd0fde07ac6c086830b56371405b83a503b62e3c3e28b58816f04ac5cb87c516c9026633f8f2909fa1c443898027049207d40638eff017221e46c086830b56081456c812b014202dc14e81230842371404c801300162d2c4288960813301142b18d3d1842063c3ae81d4804f1c44389867f004e07d406380f50132202405c8efe8133074477f80af01721b643e8809f07aa0e6a013c783084a146428f87130e2210844188841004e02640e985cf0c0a044c5fa852f17ee34647878bd282272c2c0be88690ced02664188711004e2c2c389842103b2077c0f08a5708862fda013c7110e26109428e878310820f6433f8f2908420124434809901ea009c2ea81d303b2044c1988a0b19462c54263843b160e11ae1e882fc86630764054843b160e076e1e982fc82273ca4212851d07b2012401385d503ae0a5c0e982670c82172428c851f0246076c0ef81e102260424534803514cd044e024817d086a3b04237846b031a0cc46254027985e30ec1b88023003e009c30d811281331c4433f8713084a1474434884107b22b6407a80fd021228740ef81d30baa162c617809906e2032405880c3151921a607a886918fa10840048011129e))) (q (q (ReplayFast.packedGroup 6 0x218420084ab18ed22fe76a8f390da922a64948d7d115122be48d80cb057d22a60138899059a04ac16284250432046c0d28dca91332294494824705920b340958189115238dc44c805b068a0e5c1ca81f09133031416280270242226403588a9114a24a412384e50842109405381f10986178424b48a9818a0b14013812105920b340958189114f01b402948a5804e226411a80c5058a0484042815c913b10644f741fd8d7207f4567859915d507f635c81fd113a16644fd48a38fa21ef4450c58f0b95227636886b903c6166456b489985920b340958d4e912f04ac1618eb0911b10842128eea91170d2417c4323884a03bc076851c86070c8c1818872910f077c6764877818a13843b786b3198e0c8c7658ac486470c8c43c84cf0fdd21a64348885089220a2434c4470896209a428c987128e256a401c033100520de347875b106e1da2420c50f0a2203e241ec68f0eae1d2c359802f123520de0948c8c90631db43a787530e96156c2ae481d88420ba441b881f103a2152416c95f0f3310ec4c04777884a1e62233c4670eed00de0e48036900704ac2258b830f6f263c0be896a8f3303bc076851a8f2709043c1c03d02b91dde3c984630f2d1d7605a84ec8e7335842794713818a19e43b7874f0d66134405a8efe8cf3172c0a786790d161fe438987f68d7b031435186990d1e1a1c05a814e84431f9c41e880304421f1a2f0c6bd173d08862ad81b9852617820aac44b16d500c60dc8137044200c40aa4713888e2dac588814b093d0fce439876510de1a8c0a784470052127a128c0271a420ae410b84fd0596099412c815b02921fbc40488730eca0894149855907e61c4c105820904a2238467e47138d161c465ac843316d51a2e1028af3029a2ef20a4c0ad0b9619e477d8c750cfe08143fc87e10e9e1564117824d029a052427888d918f119fe5d783a5176d19e605685990752163c5808bdf029a1d3a33bc6770e36018c345467780ce0184349466f950629cc0a68ab28c631d5c2ec875e8c3724a42e9461993ce2e6c0c8879c8af31c8c38d8f77026e13ae56c815116d502e60df81a4804f02e427580c7004e15e417e83d511a213942e584390bb5181646884390b95176e1ea84e511a20bf42e585db1dfd179618287568bb710841e782e711a204ac011843b160e2f845e78b8f175e000c009820517ba1f8c3f5804905b60dac56645cf898e03941cd45cb9e6a172c5ac83a516c9172e1d383a916a1163e103820b1edd15e61e9802689db3cd47b88efe881f12a463b43ad9546081c56342a19586081c54f4027817213ac0f580c70842009c49482a109ea3bc41e8837305ce396476f86cd02ba053c3b042a1925207ac063842107a223dc17e83cd1e6a0b9c76f815d029e0a843ab8d93125d0a860ae814f0e9e1acc3ab8d15040e22a41828aae804f02e427581eb018e13942bc802702ba1d3c38a876f0d6613441128aa5151a29ec150858f0cae0344277808d03be129c0f8874a8543103c311843b0759009e27584e5017207ac0638027151a10c4543402789d6139405c81eb018e3bd4014857909d602e40f580c7004e13b478883131ede081c39186c30ff21d3c20782311ef600e466a82a089db13ac2bc84ed017207ac063802708420bf4020803d0392056c11d85cb153a2a841d18a9f06ee0dcc2878379098a36d45518cc513dd172e10387230d861fe43f187bd03be078431884450fee122c244879d00f21fa403388a689db00a427280b903d6031c013842114f629c453b82070e461b0c3fc874f081e08c47bd84ed0b1e29e42d282a1039200e40ad82fd047631842628a750a1e0dda150c72302561a64150879d056e123c0de8075034915e627584e5017207ac06380270256051c0a780410af2172c53d8a7114de29dc10387f9088e1fdc244848b0f3a01e40c889a68b97051c06381eb029e0104272814d158a0c4c7888ab307462af22bcc4eb018e02e41898f111e69053e7b18579029d07ae0f58f3f0d5d13ae01384eb046e030c08c457982963d7a294c71b01621aea0a7cf6314da053c53b44eb804e0acc2108215042e030c26d80db07a623441e780df05fa0e6c185c2e702ba131c269876f0e961d843ab891b144612b453085e706162912269c421098e0b9c2698a231706206a269c2bf0842131c17384d30f861b2448d44d38842131c57686eb03be1f343ed838106fa112c5fd44bd88420b9c095847110361f343b08b831d362bb205cc0270172031c15980c3046e0f8e2a5821683ef387c49f814f15bd063e0c7814f02a226ba0c7c9b30296270a05cc0270a9607dc05c880904321fbc0c781d10fa203d4142836d821207b2106c12b0142081c54c418f831e21cc1068aa5087229fa106c21907c5063e0fb80b9004e08340c782978a1e03ea0c7c4eb04321fbc404842110ea0a5c3e884c503a212ac0c7429789d60a5a106c4eb03ee02e401380fb0a1e0db414b887509d6108410687d086db08643f7880903a21f4414bc0f5043f108414281ed195a07ba0fbc7350172202414b8027125221cc0fb86d9043e1f44119823b0fde3cfc272876507e60db413582690e0a1e34025803b1ec90fce0d581b70f56122c437436d8ab23d8465e421f804e04640ec81f70db224a443980b91012009c21087ef1e7e074407d850f10ea08362628dae83ef) (ReplayFast.packedGroup 6 0x210414682cf0a7e066c6e740bb85fe34840668027084213f42b982b91c22221c1ea83d3079e037c06d80bb05ce05741cd8711098e03b43bb84d3051a1d3c3b7874b0ec21d4c1678559119a069c0dc4887804e15cc70882b9019a0f8c0624877873200d22f7c3ef0bdd212e3a58d6d0dfd15ce095884b0ae613a2113c8bf044e1afa425c02706463484066843d0e22048415a8f1c904f131c40c471185fe10840628d7507aa0f3c06f80db05ce05741cd84c709a61d943a587570ebe1bc43b082ed012e135c7de40cd819a0f4c69080cd0e2203a449482fd047a0f3c07384d28e2303341208765046e1d3c494876f09a203842ed46c98d3a1a3c7b586b28d570afc33c86cb0f86023c37c467980662e0c36486be8aef364c737875687e31acc3a587610a5a1dc208cc12b01421624403878902c61e9a066c0cd02320fc41e5803487e304641e583f11cbe07c21f8c1190cf234840668929059a0b14013812b048e0f2c05485770e220fc43bc87cd0ada11c407687c102c61e6c35581a487e3033433c8119004e24a42bb8711079602a46908421084a13f4413832301de212c242848907e21b54430883310862164431c12702ad0fc646688930ede1d943b4875b07e21d7a425c3cb0152013401d891b005a288c2c486a1886a2982016c6d50ec200b43504827819a19e408c80271252091c2bb87111a42014c02d88270d57046c3554827879622fc05484611252087416682c5025606940458629005211dc2ec86b110c6041c7d787008adb02a43ed86bf0e961de43e686f51f6209d42b6471187961084787457782320f2c06684211e1e24a433c82470aee1aae6be82188aef046401389290cf20f2c0548d21059a0b14095811b034a15dc31487db0e961f643cd87cd088e11c42c486358322277c4e84629825617643b088610f4e21742238a6115aa2b7c0c889b28bb304ac51184710b1229844cd814d0b3b06443a34577804e046c0568119079603342308a5908f61ddc1fe8d6f005215dc083c6bf0daa1aac08386e48aef24a410e80d30b2219c462685770dea3e4c3e645778b3a1c34314870e881f1acc3a5859d0de1046669080cd12520464062823307ae17647a78d4307390fc6205855907e1046620781190aed178602086b30e961d5c663868f005e2d222ecc4210a5e13122bbc027125219e402080cd08c213f427282470bb207c4253852f0eee17842bb86350de235243b846359252087415f814f1eee39bc06582090dc61aac31a86e48bc3033433c8929004e103c708805d0082348423087108bb3009c2078e111252139433c824707ae01740208d21019a118427e8397014617842ec87119f2a122435e849d10de17043b645d989ca010417e85770e221acc3b287570ebe3b2c2ec4711829e3ddc7378209040a1c422bbc7f90fc61fbc37b87e90ff615642bb440f8cf2033416280271aca0c8c29781211252138410c824703e2029c181804105fa0e5c425806d104e21dc34e840f1325212e49484e10432091c0f88ccf00d632d4413ca590e8519e669080cd12520b140138421046a08ec06286791aca0c8c181852f014a20641e5839d05ca048423b879300da01ac68d4819818a13943c388190dc61afc36a86c3095a22fc348481990321fe43de87eb095a02545344819816a2a3440a8f6d044e1bd23c3c0c510e61fbc42a87d1095a3b543484679846a031449484e50476348406680271c2233cc33c83cb006a02a41d683a910e61fbc42a87d1095a025434843a98eba1fe43de87eb095a025452789f7075229a21d6c0c509ca1b6437186bf0daa1b0c2e584ad09a22fb45ff83a5075919e60138235018a19e47084739956a3db467640cd859a129406647138ff21fcc3f38559191a1fa2385c2ff0b96163c05a8ab514f62a94443881482af156464640cd819a0b2401381570a7e1dda0abc0cd004e055c1918421125208ec2638235018a009c70883cb0cf3199c0ae4157894e033416482cd02560624494802702ae08cc27280c51a420c8c0768e1119e619e4359874f0eca3b2c276467992521bec10e8f750b8221cc36c87ef10121e3418684f3024e09a41498c788b830314708805d19e613941ad8f95007619e435e435b80ba33cc2728425092a01ac01d87130d790c36439844710dd055e49484a705920b3409581890842131c38583cb008222644348f75125208741ad815709e621bc413884b0dc2197c01983590b820c321adc2ff10e620a43718b7f006626020abc35b10321f2c3c38f73025a055a1adc21d06b61ce244cc929043a1d7c3a2876f0eda331c1ad81b30e711c2e2108929098e0b24166812b0312009c1ca8db90796010446a865b0e161acc3a2874b198e1d5c34781b3005e3de473981df12e51c2e020869d105a103e75d8f551d31033616482cd0256062449480270842229444c8233115203346b2853f098e0f2c46b40cd9152226411988a5004e13f4462848911b20f2c164853f014a0b3409581891252087406687790fb61bd43a587dd0f9a1f6413a8447081d033649482c90a7e0b340958189043a1bfc6b688bf057e00a401d8f95015a11940668591189a3d34386870b0e1e12ac45544658dc21adc23286e491b30b24166812b0312235e02988d580da37ca462c899046624a421088410989103e1fd840e918724a410e870110c6)) (q (ReplayFast.packedGroup 6 0x10c14482cf038607140d3877700a229640768d21084213f40a481091bca399c26388830aba1af41e5822106c201fc2b888310b82053c34e87ef061a25e44af414985720a240c2853e8177009c04b804300a23a2c19182b901760334708835507c62f4204bc043019a009c210809702920f441e580a71bca131c0f38d7d087a031440c8e110605079e0a483cb07a203340218097014e3794013811b19e60ea20a4c02701760bf404b8149079a079c292807100da03341ad843d0086348421082511082122412984c507323792129c03d191e31ac05285e10b82053c36c88af0fa1094621282910925079e0668027023a0c3c062414985fa025c02180bb019a009c09583d70292047408d80c51c120d5410b8e8b07d6152c27a8f9708f612620a4c0cd0086025c0538de507ae0bf405d80270a4a047c0368215007a323c0a484e909ea094435f87cd03ce1d2a128c0a7117e0fec15f8ecb0d650526066809707ae13ec02180cd012e02ec01382fd0a4a01b401e8c8f023e085402e80a71bca108426486bd10820a2c36782cf06ca069c03f857d0afe31342c98149117e0afc7a686f082931afc3e686f50e96327467140978086033421083d507a60f3c04b8c6b1bca00d426180db1d9e225c420835b042a0c0c1d6409787a60bf41e783d50086348401380ab012e0d6c1294097879e10841ea84c707a60b9c095811d0236037c704815d09a61d842ec874a808702ec690802708420524128811b074e0d541f5804307aa0f4c1e780df01b605741cd84c709a61d843b286f10e961da404b8538808705240138251023602ec1d3835507d603e412c811d015a033421384210256031410b84cb1afa04cc41183d1079a13d425d80431c0e1c6401e82e70cb615742ad83fb0fa21f0c3e687d50d2e0d942f743fb814e22fc48d82bf005a1bc41fd840e874f009c128811d019a0bf45e883d1061f35f410b42518292348406684210a9a0bf46dc830f06260f4c1e880a702ba34242b984c704a215b440c88bf08e60afc1d386cd0ec115ce21081f103da14c426143a9819a009c292811f042a348421084c7075115360a480bb004e229c292c0bb06aa13b61f58fa2875b0f540ae85db10e61fbc40f87651eca112c3458b6a86b70334270854d042a1392129c3cf07aa0e6c0668027087a13b4128c421098e21cc3f7870510aa1f4404b81fd895a1a420a4c0bb1a4203340138421064603b43bb854505720b3c0d3825107aa0f4c1e78f2505fa0b9c263853f08c2094c10a81211f2a139402e8071075a12240a4815d01ca046429281fd0bb61fbc40f885510de2334222835a83fb228c0fe820b0b3211cc0f285e70fd514961ea80270572033410a84e508420f4c1e782e705fa1b3442a84ed8c0a176a129c11b1d6e0d52128c027064603b407782510ae60f2c1e8802706460ae40668545059e069c07680ef0176348427e811b00da01c410a84e519e612241d686fb0aba094c27686d884a708c4292875d0f1a20243d582690526058c12945258fde1dec3f0879d0fee1fcc34c87eb04d20a5420183ef06ce33fa276c4e50d86198c29284ec8abb04a42ae4573804e0c8c15c80cd0a8a0b3c07680ef01760944036803d091205740a4455d824e1a1a1adc55b093634e432286970aba1a6a128c0cd004e3844596843d018905260368071039d02ee06680270176047c0a48887059d0526210814907a20f3417380270176047c0668e37084a15141288185068a015403584950596033405d8251004e047c147c185094909460a483cd07aa009c2a280a704a2210412c835b051e00d40f84545851a1dda1adce37084205241e883cd05ce0d1402d42518292009c05d811f019a046c10a832309d23594128853109f5094606682cf1a1a07140dd80768293009c05d811f019a05241ad82510646151468682ce8a8b1094298847484a302ec066888702b6052421080270176047c066811b042a139444382cf0a62130c1ca83cb079e0bfc0208251029e18c43b2435b8292009c05d811f019a108444382cf05160a0c2624149819a10941ad814909220a462128a59038e20320a4c0270176047c066811b042a0d6c181832309fa052443987ef0e0a21e4423878d0ab20894092829f082209d42a2868519ee069c3bf842519420b3c29985188293009c1ad83230176047c066811b042a139417f8d211a1a39e40298ca1059e0564035826502920a421adc0270176047c06684250ae61ddc44382cf06b60a0c3c38495112701ac029478786b607c404680270176047c066811b042a221c167828304ca32842b9877705fe348424583ad0ab21e1c3f7870510ea20243d5878d044a049420082930352313a3c3cd2105fe009c05d811b023e033410a84e5110e32841ad82cf0506122c128829087e7081433f429189ca0bfc09583f30fc21e743bd816315320a4454a43f385fe13942e583ad09a23c321d6c4e5025621cc3fc87b5101e1e542e581630b1e149454c435b875a02ec013811f019a046c44385730eee109424a806b06b60f3c055815b1ccd0d6e05d8027023e033408d821509ca109424a806b110e0b3c02e82ff1a42056c128835b07e50ea627283a8875b02ec443878709490ea61d483ac8f0f009c06680bb023e15cc3bb888719420b3c0c2828e87530ea43c34887884a066c67d4573884a) (ReplayFast.packedGroup 6 0x9c21283c3078e0f241e283e901de073c056811d017206e402d8d6f038a00a46e186270522210424a80cf08c21292067c3fd044e041c0678591189a183408086f90dfa0cec380429180c6021c05c817b1e3906e60138251010e05ec1e380bd07d2073c031804f0371073e2838e1109c506e605e80ef004e0f241e180a708420f14173817b1c6e0d1401a81f1044e11841f483c7010e018c27e80ad0372337c02c8029020e033c07fc5910ce2313407f41b980c6021c08e80b91a3605ee0138063010e0f142108c49017a10941f580ef06aa0edc7ca8d651c8a124c52c805900b502f60438063004e10841e28c4907860f1c1e48375017a3e8c053817b076e022c6b7804f0392321c26380430ad902f60138063010e02f42128323009a3e5419483b706a905ee0138063010e02f4044817b0792370c1e383c308423e8c07c83b7050232841aa823b1bf6131c29f417b804e018c04380bd078619941ba83c9078e0f142108c49084a04ac27e8d650a361ddc2618f95091e328420783b7044e0d5424483291bf6013c0bd84710b12290c3d88191133e388c4ce417b9036217435887cd10c21114461415788ce20ca05ec063010e06e46b282b90172009c3bb8fa3017a02b4212851b084213f41e183c7078a0ecc173840f044e125466f81cd0052328410e84a508c2041c09380d30b2219c4626860d01fe013c1fe815702021be419d86fc81ff103c08382270842130c053830f02f61ac407f870082f704ac51184711f2605ec37a870f0e1a12b429341b980c60a44420804d010e0a4470880ad00c60ae405c802719b61444128842109fa0d6c66f81cd14b20f0c0148dc3007230dc1718637039e0f1c1dc83b7047608741b684a5098e118408c84c10d761b8c36386b70d7e1b540d48559119a06e2260c421098e049c06985910c1a13040ab8a230a3a07843e1833b0f8d14767de837f07022e82260c4c1040e10dc5d644c1886a300a1adc291010e018c15c80b91a350a460318087084a14741558f1d017304ac05c408780c6009c210842500da01ac1e28c4906b60a44287832b010e016424a41579066210c42c815710c110a610286cd0f9a0744403408780c601b41ad82910a1e009c1e483c50cce0f1c27e815d010e1dbc3af86b30eb6218c3b44087804e0f241e2866702ba0944031806d00d60d6c04382910a22143c31b842506563c5c17d842118920f1c1e1839f0256134c15f81f1050e378c0c484a504a621a408d814f0196263c4c38429066a25f2129c12b1e66094a148c02707920f0c148802707860f1c21084c307920f143338f1700c601b417d81f102ba079a236c12b13fa11c474d87cc861f0c3c3bc436d8d86049c389435b80c601b40358f1c861f1adc3cb852d0f11094e33180a0839f0b3c650854501f1018e01383c9061e073c12983a900c5094e05181f109821dda031c30f06460c24210835b05ce00f40e7815d0d920764095806304a6130c28f836d12ea25bc7a48965128205f400987570ec20b6c303436d84a60c3c0e7828506b60944236836c874f0574359874f0ede331c11883a688db00f40ae8027073e108409582cd043a342c72d84a500ae0cb421486b30e9e1dbc66383a7874e257a214c2bf10d225f4326898a84a70c3c0e7846d0eed018e210835b05ce0c3c0e7828503b200f41288027073e118401a81ef047603bc3bb851f00c60d8434e88691e9226444a5897d13160dec2b34063807a1574013839f09fa11dc2a5848909160bec38980770a4a14e4129869d112a10a4031868e84a70bec01e8f5d19063d64103814d1192094a29cc57712e210ec4aa4525807a149429c8577121514e610389bd138226fc48389af138a0c147244525807a27a448989e113a6276c4db869d1181126652c847700ad073e187835b007a0944013842109320a3419182b9094202a418483c7098e14fc230815d048e0b3c0c284a3039e0d8424782fb09a513ee7ab87bc89af1acc05d876e89331ddc187c35b004e108402a8053061e126425084c909ae071c23d84a489af089c052840289430f0c0134499861e014c02a835b04a2009c0958a59051611fc0c481a703860f0c052803d044e0afc359874f0eda1d5c347822306c61772187c05300aa0d6c24c851f097611fc35488e3061e321a24cc02707520f0c207c421014e130c0f84403878e0fee01e815d057e17821f1c027078600d21d4c3c7004d0e9e10282071d3d0e163fc844b0fc50d8601e815d0e9e1d5c359868f198e1db401784a112be25cc32482050b2e3e121adc3c5004d0c3e26080a685231ddc0534227917e089c37a4253906e1d7a128c027078a009c05f821909be0c8c1588215046e08cc05282351b861374110c42107860ed41d884c703cf134c021874a8293135c5d6860115cd03360f886d90dc61afc36586e50da612ac17684d71759025e43e886107de21cc201836b012d02ee11885fd1b75025e1d583850c3e189203fcf691e91010e0ae81f108420b9c48d857709ae010c40d86790ec1010e5118fb114c20c1c3ab4027804e025c19182b9019a02ec08d821500ba010c14482cf038607140d3877714b201440768d2109fa33cc62a814907aa0f441e684bb1106157405482210d7a0d8403f85711062207434e85cb128a3d220a4c027012e0c8c15c80cd0176046c10a8c5500ba))))) (q (q (q (ReplayFast.packedGroup 6 0x11e41388507078212247108483068a1bfc0fe8156820f009c0168ca103920f140ae80ff879200f2051c06302f6028c28a80f6814705ec0168027078e028c15480ff046a041c77140ff8146009c031802d02f60fec20d82a9017201bc6b481ba8147009c031802d078e0fec212849701fe0d4c05182350182138c6b483c08147009c016840307f60f141e380a302b5041e73a821481ff013c016802702f60f141fd8403078e028c05b84211892106c02d84250926337c1e1815b0052013c03184fd043a12946b4846108ee041c07f80d488370f143c1440982560aa47894403805a05ec05b80a507f7013c0168241006e014a1d4c3c318b90e9e11a815a867707c4095846d14410c3e4d089a483670dd428340a383e207240e583fa805b018c01680a303de394c14280f48363155c2ac8888814700b40f8808d061e018c013821d125208f471d80c11b86028c1e281b103661d3c1c286c31e8a071e4af8439132506ce091804f053a05543a2876f0d66156405780d10b2e06cc160827704d21dc42888752836706cc0d4876d09161d1a0aac14f1eee02bc73786e30d9608241028154836308f406087150e4608f43578729029e00cc7bb40a3805a009c11e8dc300c60c3c06089291c7608740f8808d09fa028c0d887150e7a1d0439186af099e0a7c2a18681078a164c7dc8728836308f420a87730ffa1ba40578f64814700b4013823d1b86018c18782c51f42109409580a300ba06942498cdf078a12940e384990371028e27e802d061e07c4046821d047a0cec0168027047a370c031830f018224a471d821d03e2023402784fd0e2e1c5439e87410e461abc0d884cf053e049c25b8c5104ee09a413a86810e7e1c94376856f0b26144c0518c6d01a20dd439d83a70af10cee19d81171b8a0a743fe433b8b5216ac2c986830a8e1ff437480af01a100b601383c50059091e2578ed0805b018c01384210676091c166802d039a00fc62483c307920ea472c86c9123609c2016c247059a0cec0318027084231241e183c90752396413883c700820b3472c891b00c603040138e3b05220f04283835314c218a451181bf00590ea678b8026848f009c1e4833b004e091c1d483c31cb10ea619d824700c6009c21083a909420b9c16783c7038e0ff420182fb075e0d4c24784890c5209c2201c33b004e018c06083c700820884250830907810ff614681b8848f24a412343a98676009c2a783fd07860ea21fec041084a12441e3829109263eac27184030d92178403f8c830f790ea62a7833b1b22153c031833b0182009c12f830905760e9e24685068677009c19d83c9094202a21adcb0308762b5219dc0270786009c1e4804106760f1c1ad874b0ede1acc3b08095095a0e1e50d836d8876293a1adc02706760c24269433b876a0edc10c430f804e10947d082331f52067c0f784df050e146214bc1e50bcd07f621082e50b12288c7de847303fa3d1c0f087230fc630ac4698409070d09c6060871f0f7a1f3435f80af0d9907f60f887c70fce07f441f41c7879203041e183c9014e07c411383c71b86088415f81f30e9d06ee1e383c909c6030428341b5840a1f12027c027078a013a092c7230fd2019c3ce404f804e0f0c03181bb024a010476f8235018206d411d821d0096013c1d4802902ee029c11381c71c7607ce7c88a390872283a0e3cf310fce1b0c3de83ff04e232fa0ddc3c9004d04960ae81b50376013c21082e50096009c0e386f10eae1d6c09283c3078e0f24053876105221acc04882db148104960da804b0376071c37881251f56013c0e28027084e108421284a5091611841e1841a838f06d47d5830f0346012c0e28027038e2964252818512520f0c1e480a7081e089c15f41c7836a012c027802707860f2405382bf044e07c44468c88837706d40f981b50096013c031802700f20f0c1e383c9014e05740dd82bf044e103c0f88c8914b222320ddc0a708420b9437887610d661d5c3ad809105b6290448e830706a628ea0dac063036a062c0398027078a0f2401e83c702560574364829706460a440e384a50376333c02f854b0862244a191c96b0322243214bc02707920f1401e815d0d920f1c03181b5031601cc4af890700be0a440ddc42514b2071c252848908f6145c28c80f100a906d601383c5079200f41e38063036a057419186c90376257a148c869198d06d601383c5079200f41e3806302ba0c8c0da81bb85220b8c434848d00ea0c3a0dac02707920f1401e815d0d92108414b8c49078605dc031894b12fa004c0da81bb00ea0d4c3cc41bb8376009c1e283c9007a0574364842118920f1c4be894b002625cc031842502560c3c4868fad1c123814246804503121b9c06083a70a5e053c5a48ec8836b1b2401e894b00e61a4c3d087a70d761d1c48681b5003e01147be8c0e8647009c1e283c7079200f40ae8063068e01d418787470cee0b8c080430f884a04ac70486e70a9e296424842e38f421ed42258746852f0f141e4803d08423124095815d052e1b241a3896705f625a214bc3c5079200f41e3812b02ba1b244b582911c3e24fa148c75f0e8e12346634251817a124a0e7c5470a861cf42678722837310946b3851682f7018c07a405f8cee1cbc34f805f0f4904060c7890c817b018c2888296810f03bc02d406382f602f4043806304a2) (q (ReplayFast.packedGroup 6 0x2a4c1278ab68c0b00f4302815d0d9118164b8820512651806013834f075e0ed41f683c9043203ec038806d0a4a1e8435d879d0d2600bc68a45fd89c2138c1dc85e2850b0a1c142840e8bdb0f3c06d839a8bcf15640f081dd1da517866698218816302c4393436386c611146b145dd92520f3427a88071cb21b322ecc4211de2139449483d109ea0b9c76f8e5903e2170602182708b6f3cfc0f586d88b570b1c162815a8b470a44416459f844e159a058c8090162233a2ccc12b1f5a302c0f64591892e1616212812b009e38a22bec497084a04ac7d68c0b02be12422bcc12b0af114a629487aa8af3382c70245739bba158a2b3c2bf1246247c77e891c8ab71b2448145579e2a1fa20dcc1b90316058c331854f900e02543e0454d807a057414886c912e5151e2678aa48a8b1e8c3d382db0f41150e40288530a02213a29cc421063d14c60a487c082d701240b5452d92ba262c0a689488a570a0429e45279be2320470a452580da00f228ec9850196294218fc3c505cd0bbe6bb8e1301810b7630585fb063e0bbc16e450f9c2236420a8c77d1286143c0a88b448a37154c0d28496836b093c0da451383ca1b42287c14b128513c64b2890b0322255226cc0851f0111be19a846e89ab0f7c12784d9049e0f7c65784d519d10bc62b482f089bf18b42d18cc0896308c40694153820632fc2cf8153193506765a683df1685065e0cb819d1a3a34bc0b9432f81ae029a139c37b04e50af631e83350cb909ce1b786151a7e3022107c4b305260894107422b89be0cbc6de85ed0ade19c413984f1057a08ac29584b484e712cc25882730a55137e2ab85590961130617c82db05e112de32585b689430df46ce447b8552317a209c7490e8e001a08bc413022d11e60c08d8a88e708f468e446d808a3b22232ce13003b0fb407d40198032007445b84af1175007625684ab1171006645a88b3095222c200ac0150046119200ac015135200644814015803e007400a44678792199a00ac0151255119600e8017120d110e146853e8863077c3258e88817b081405e442784920f64596441b855601ca20ac4351701100e01382d31a8d09b6136867a87fb0e64221433b873a0cea1fdc20b0d150f9600688fe87c70d942c2410786f2041a187c35d15f50a960248ec084df0b54336425185623e620b3c04902cd07f622c8e1881670004059403980723ba205ec2091695028e21b8b4a809f0ad415780c0805b10d42188959076a2582013c12b0842009c01683c3078e0f241e284c70146013c05e8c87112215cc24681a504763cdc14883531b861b2441640bd817a009a031c22304621fe2027c04f00c506a63db894a82ab086435781550d85013e0278027078e108401683c309861094128417b82aa1ca2027c027009e10841e2802d07c631242528e21039a0d1402b4063804e0f1c051802d07c60f24031817b094a0734039835507ca06a471d8f2e83530b341638027078e382c73a821682f7009c1e38421005a0f0c26384c30792018c21284931f2e153c287837507820304080c233042d028e0168027078e10841e184c30a62131c02783e30792018c212817b0146017408081a91b86337c24a41cf8eea1ed435d87a110061d1a0d4c101004e018c027802d07c60f1c21083c3098e130c298817b084a08ec0e48c67059d0406013802d078e10841e184c7098614c4051805d0201063e21d8439171d028e0138063009e00b41f183c708420f0c26384c30a3e14c40bd83c5079207642108c490146370c11d8ede81470bec0ae80a300f2367c148818f17ca10ec5b3418f82ba0bec0c787450f021e243758b8305b634a20c7c2fb06b604ac0be80a108762e2a051c15d0256337c0518291138e278c0be89b282f70f1417d842118920f240958075007a0574364810100be028c487890902fa2412080cc0b03da02f608483a881471d143c08101031e1a22016c0a3011a07c401383c30792018c0d48029017a152c016854f1dc610841e282e702f60c2413841b98ef21adc04a87888247048c09386ae83530574016417b80c6009c1e480bd0a9600b42a78ee30182028c04683c3078a013c48d803d0612072404681f1044e108421285070912056c02682c9090a14fc37f846508ce025441940bd814602340f8802707860f241138421078a0b9c1e3804f00c6109427e83fd061211e405e81fd018206ec13883c106a605ec10e8c0b0372124c29f849919be00a4330826f061e06a415182a50e3506a62aa81cf0d021a142c98cf703521c6c3ce8f870d750c3e374809510cd07f605e802d1dc60b1c1d340bd804e0f1c05e802c814700b401380a3078e02f673a8e3b016f382c1d340a3814602dc1fe8027078a0f2405b802d084a02f429f815d03fa32d476f803d048f3cdc24941fd805a009c05e853f02ba11841e283c907860f1c05b8063039611dc0ad823b19c20c241d3842105ce03040f987230ff21f8c3fe87eb0fce10542ac8fb6817b02dc0dc80a2816f00b40278063004e1084212854b1e320f1c05b817b048208ec06083c50786312405480bd06120cec1388507078212242478353090604641878dfd0dfd05ee013802d07920f140abcedf02b9041e1238ed109521f6a05bc0a30a2200b405b80f10492152c78c8027009e018c1cf8421084a041c12080c1078a0f0c62483750152) (ReplayFast.packedGroup 6 0x2dc039811f01021394274892909123bc427a8e5903e2246c3de874b0f861e6c01887d881031b242ae8041004e04ac1d38e130e9e1e743f187fd0d863d240d5822d06ca155415180810afe160c2c982c101aa099404682630fc225441258e1f067102de00a8041005a123c038848d09d216dc1d380ff126d0056020802d016e1b2400a848f0af2123427483a701fe06d203fc91b0f79005600a8041016e1b2401682fd084206d403f820d074e1d3c1c287e3079a0b9c344407f8d9201040958575125a24ac2ce8902802b034402080b70d92005401682fd084208641a7848909c224a41e684f5042a06d417383731cb207c448d82b102aa12f444f874b0f36058c03f8150841b13a470885b682ab1b24020857512663bf449840d1808202dc36481b506c600b417e8027084a0f3424983731c221d642ec83a701fd02de01682fd004e10940958fab0116337c16382cb1c16098c1aa8121092603ec2a983e70bb100b60138421084a04ac06880b7078e0f241e18041005a3eac0458cdf1cbe0b1c16581c51c16321c148812104c6094c26381b501f614ec1f1820d09020554425402d81a202dc1e480410d9206d4219802c836b009c095890d12be06d44b943638d920104013812b0a9a0a44486895f036b26544b581b5126d01fe7a485c3057e01fc21a812b0142241c49e80451d0501fe095890d12be25ac03f846c816f0f2405b42bb82b6070c02b40b7816e055a0dcc1b90cc61e9c04a879a841b31fc1d78324816f02dc0688027058a04842a9815d0592009c1e18421078e08ec263853b041603d460582cd084a00f4025804d090e369a05bc3c3078e02dc068842118920ec41da84e30a1e123c0ae8edf007a082c11d80f5098e02a4025811904e2072621d814881a3034470583c9039208d433381588393034410c84dd07920f0c0d48233042a0b0c68841a9878601040548220831b198c31984690f29034610680d082f708147a140d1878e034207fc7e30e9e11243fb40d18792034426580ff031604ac271815d02f61224148895f12e625ac49b818d1e6608143f187f906c61fda09cc13912bd05ee210815d0792034407f818b18921b241f1806d076a04440aa87570e2a02bc5558f3c82ab00cc0a780af0e51044636586e31e661acc2258b45060a2d4a068c1c901fe01741e383c9078608340ae82bb0352071c1f1829b01a2055435940d182ba0f8c031817b0ec21c5405781110b52164c068808d012a1e143a5417b806605ea1f1cf450d85071e1d3874f070a071a15dc1c9078e08340ae83c901fe01742108c4900da1b2415d82eb074e1d3c0d583e2874f34541d3895487c71f8c3fc874f07c61a6215dc3c702ba0f0c1e483c106ea03bc1d48567044e07b4143840e835308341e183c9078e072407f818b004e109403980f50352154c24981cd1c8106a607a842102ba009c212812b05860aec2448e5f0096013414881ed1972094c24284c7082614dc0d4884b0196053a106c3c91dbe072623381c902ba08320e4c9290792072437186c304161b1c16280ff0316009c21085530dd2133c1e186d50a8e08ec35f84c703a212b45e045479e661acc275896083930f24105815d041a07241e18e5f08270afc3a9874f06be0ce20e4c15d041a10841e480ff18920722106c9290792082c1cf8347004e04ac271848906a20a441d883ed01f601b43648987132a25ac4c5804918b507260e4808d04160b140138553041a0e9c3f0874f02720ce21d3cd151ece24aa106c92904161b247a280cb00da053c10687150ea61dbc3b984cf1e5907260468929058a07241a984e3082639bc7a283a70edd104e68a8f490e9d0d4e494848906a60a442bb8972874f02340e480270aa634543b980cb0a8d0d7e7a38ec510290ce60e4812b0142009c4b1824f151e032c50f41c994fe25540658a0e81ff03fc0e4833907921aec0ae83c70f42104c171803312bd0d3e10587e4867303fc02e80290792149435d871b053a0e9c3ce429d853a02bc4568f86839310ec0e440ff839210ec1a783d900de0d1c013812b014203fc1e4815d0d9225544b18c4106a2256a0e4c1c906720d3c1a883d9025602841a3802707da0ebc5988b5b1db22d3a1a7c0710b4e03ea19cc1c90f42119c19c879d07921aec1a98a8312b202bc017871b00da1a4a0cec19d168107260e4835f01fe1e7c1e48edf0417009c095860481ff01bc07f41c98672009c09583c90bfa082c1a783af0c020fb42d387a10d761e7468a8033005e1d1c34981c902b2181616282c904c5169e01380711e3d082e1e4833906be082c3cf87e100de1812105c3c30bfa0f041ba83c9078e1084624833901e20ea40ae820b00de169a105c7a10d761e7479e820b0a3917f61e483c70842312419c83b509c6123c3d0879d0c163cf219cc027025608641da8339054e098c164821486bf0924300862506730e9c10c84dd0792009c6bb83c307620ce41af85fd0b4f1b24246861e86bf086426587a10f6a1aec03986930462047c1b2802f042a17fc11a82e286730174013806f00da1e843dd871b0f4e03ec07a804d1b8a0fb43d185450b4e0c641af83f70c1a0ce21d3ce0b07920e9c0204625879209243008607078e182c3ce87e30d8601bc01e8699091a0574017861f85222602305c60500de01b435d80af0e35181e013812b153a))) (q (q (ReplayFast.packedGroup 6 0x153c5344129825628ac5bc81df15c103f60b180fd167206444e640fd804e093c58b88cb14d50346013812b1782301c1278b9c805b1f443e087cd0f36076c3ef87dd020e0a541fc826c803310841e584c707a602a400a83c5183e3c4405686fb003200b4314879b0f9a04ac511858908e2053431a402d87960f4c0548015078a307c2108c81062a0ba407c82bf01aa01440dc40198ea61d843b686b30e8e1d2c0d7812704520a5413380951b8d005600a83c5005a08641a784cb07a213841e983cb091e0acc24482150df6087411a823300321d4c3b787610eda1acc3a3874b035e049c14a826718f23c9a00cc02d043200541e2834f07a2138415982150592009c21083cb0466131c29d83d3091208d42478e0b084a04ac00c822701a203540dc818900a2120206ac12b03ee0282068c3cb07a6089c21084c701523c4409583150076012c04281b90c5211c43e6401981a200b410c8015078a0d3c1e884e105660854164802708420f2c11984c70a760f4c0548235091e3c4426582bf00520c5401d833b1f2a03d429480b102c6012c00c818c81a300b410c8015078a0d3c1e884e105660854164802708420f2c11984c70a760f4c0548235043a3c44068814f062a00ec3668f95100e1cc43e686d50d721064317885481a3108426380a90ec21acc3a58107012a27da016c015078a00b41e884e4805b00b400a83c5004e1084212812b01a2051c06a83d31e220f4418185530912384c15685b701ea03ec232814f01fa0c941a6803b0b9619bc025858f07463cc42428a75152a05f455f40d5802a0f44068802d002a0354788812901fe0c4c1fd84eb074d04a65468a7b029a2b1206ac0d501a2051c016801507a63c44189803b0b963c3401685cb01a200541e2812b03d631d4036814d1c8a186206ac0d10ff208bc2ac802d002a0f1401380d50d86049c1e58f110fd604a40f58e130ffa04dc3f0829902aa1fcc19280ef104a1bdc048826b02a6313a0aac50506d6300209bc027084203cc0768d5f014e209a094ca8d14f6052c49d40d587a60052068c015078a03443a783d101aa0c0c77f87fd005a1fe41e98f110b561b0c0f5812700c6048402e806d00e21a643ce81ad0546057401483130b9631d433f85e70f7a08ec2e987f7086a357206ac0270b56154a068c02d002a0f1401380d51c26034477f8f1107a602d435980ff0626057207fc3f30b9503560168015078a009c1e883d303d63bfc18184d10aa616ac3b7402d802a0f1401387ef005a21e424783d10f560f4c272883b0db2122470982c5058e3cfc06a815b0ec9035609b830d150d00b600a83c50a8200b4068c3d1060500b600a83c501aa1d94016854109d20344435802701f2357c73087d104fa0a043c68875025a13fc58c40d5805a00541e2854100620f4418180d187a602de435854109d21fbc01380b7101214145e28b73040a2b2a05bc86b080e1fbc14f80ed0b6e354c39a4031804e03e4730820b0596056a016c015078a150427487ef07a20c0c1e983cb0db2215401680a70e0a024451c8f47143900b62a084e9025603c407788090b6e1cd454c8f2d1549005606a80d1002a02dc1208037006200b401383d511a20f3c0ae80e506060c941cd85db103e1a8c43c887310aa1f4443583650252155479383ef080e356206ac0d5002a02dc1208037005a0bf42128e9d00ae03b40788d7900e60ca41aa40d5802a02dc12080370576034400a80b7048200dc018802d004e10841ea88d1079e05740728303064a0b9c1cd85db10d6131c40f86a310f2202442a88cd06ca18e2068c0b7006200b421282190bc6138430d8492816f00c400a802d00ff10841ea88d1079e1384173821906060eb42ed80e50eca21cc40f88550736112c26387d116220a5c5314031802a00b4018806f05860b1416382b305720ab407a8f2507aa10841e782e7004e03ec46883ed064a123c212812b0912131c1a8853b090206241008421098e18a442584fb023101be01383d51b3620ea018c015005a009c12083d50062085441d4031858e056a00ac01500623b743c18014805f00f43de87c30d7e1a5c01783a6806301bc0168929041600541eb8379046a009c16284e50aa60c0c166803105fa0574252807f02420d542db833d040227e45578ac5156a2a345528e2f14f501fe013852501a101be0168929002a08d401382c509ca154c21282470f2500c6037802d002a02dc11a84e5047600c41bb83e706e60bf41aa8db50716199c1d3807e816f055c00a406f805a2372018ce51002b00b417e8027084210940208015006208641a784cb016e0dcc06a86c900de01b446e812301ea08040858389071613842a8804b009a14ec0f8857709120854242865b043a073c42581b7029e0afc05880cb052a1b2c37186bf0bce2e0a06ac0b7005a237401680b706e600c41a78219002a0104013812b09c215442448db507120e2c10a829106a607c448d899512d6093c3e040b780620d3c10c8015008200b417e80d5016e03ec08f82151252138424485a2816f005401380b681ab009c364806d01a303ec05bc35107d900c600a805d008200b417e803100da16dc0a786b30e9e1c5414e80b709ca23742ec40b7805a1d943ab82fd016e13443b788dd114102de5628307156902063b286d90066207a018c6c9002a0174020802d0d7a) (ReplayFast.packedGroup 6 0x4ac0508a8d16762b645b98b5f16b22d2c1278049004a004c285856283b7005417d8f23022b081478640c7894e0054013812b09c217840638303039e16dc5658a99154a2a34127880f0d8e20243f088cf100a36ec20581ff030e04520e7c3d301560eb20dbc02702562be20dac027025603dc07d828d04c506be3dd87b5099e1e720d3c209019f077c3de4095819e009c161853b0a7a0b1c1628015012a0e2c69883ed01f611ec1568f1c812b025401382c30a760b1401784211a22131a0abc1a300f1033e01382c30a7a005415c82b5199d025601382c30a7600bc04a82b9023a0f241e980ab02ba01fa04ac027058614ec0178095015710841e785ce812b0b1c162842102b20f241e783d3098e17b41cd809f00fe0ab407a402f87a20f540174087804e0ab42324083802a0bec1d38557126500be0ab84bb010612e404380cf004e14f44948edf078e05741c1887f015603f410c802f0d920e9c3f580950d85055e27a808281fb1084212804d00961212067c08309ea12ec04184b9044e02ae0548929002a0f1c43f83731dbe057415f82190eca1acc385874e810f020c25c84bb12520a3414080ab01ea0f441e383d509ea089c43f843d1dbe057415f84130d65020e00a80270a7614dc146828101f20f1c1e68373003334c41f64015804e10940958015003224a40418087078e033c60f80c3018a14ec7d6843d09b60e0c24940cf803200541e384f510fd021e04180191252005404380cf078e030c08e8184819f020c00c8929002a10940958897078e307c06180c51c1210f426d8c250925021e0678087010600644948015078e0f3417e80c3018a2374053843d09ea3b7c0ae804303e21f0c35f87790fba1bd43e6874b044e08b4019827707f232fa067c0cf078e0062067c087010600644948015004e108417e80c3018a03b4077843d09b60ddc26580cf06320f3427a82e702163b7c72c804303de14ec0ae87d10f861f043ee87d50f9a1d2c3ef84bd15da09341b583e0819f021c0418015183e0bf41aa408787a20062041c3d5003100e615382628033006401c83c905fa021a01cc0390106073400c8015015a009c21080fd005201044d68157059208d411d80c1018a129408d83c308c20d5426383411bf614ec07780ce82af03f400c80410072020c0e6815a820f041c09b87cc81fb020c01c8019002a337c0368f1b183e03041e183b31cbe057408782851d09020e00c80fd079200f40ae808282a704ac3e687c10f361de40b184708107005407e803900320f2401e83b70842312405686c9091a020c4168689088220a2041c6c90eae1dbc359868f0e8e12c41b281ad0105043e21084c70152079a07ec0390032005405682fd010e00f460f80c3018a0f5c1aa811d03ea03f41bc848909c222f421e86c9059a082c11984a508a2354405dc4e105fa009c09580bb12be26544b98981132625ac4c5824f184d02ee09582e309e202ec482893d032224fa05dc2fd004e02ec344814d12c61ffa05dc7650ede1acc3a587730b7e078426680ba810f006400a842101be23441e780db0bda0c2a034c1490866298201cc019002a10840a98291010e00fc03482fd007223441e780db0bda0b9c26384d30ec21d2c5308a22807301a40438019002a0d1c60f80c3021e00e2034c01902a6021c210801518920ee41db8c7b00d1021e00a802702ae021c1e483b905dd021e0ab8015004e021c6d18e13018d021e00c82fd004e055c2478153002a04ac2728213034e0d540d78df301860b2c0e28263010e31fc02680f8810f10940438328835f108406f88d1079e036c2f682e7098e134c314874a834f0054013812b00da307c1a888d107da06365b180fa82af10946bd8015084a063406f8156831b005400c815301c2109476f81579f56124a070c2cd01c237ca0a9c019002a009c212815d01be00f476f8f37046a030406283b91c26124a034c291007e2c445b58bd717d2264c0a585e48073009c095803d0a9a057414886c912be26544b5890d0646093c00f806880630b1c165826280330f1400a80ad004e0f4c1e58f111aea307c061811d00323b8c01c84cb09c21574244803102a60c940778054806300541e283d3183e00640ab8355015a0f2c0618d75046a00e408e8ee30996009c2708489012e03f4788818d00620c9402a418d8df60f2c1e9842501da03bc1948051031a217440387a70daa1e240d7829504d2394465e418d9e220f2c1e98027084204ac0ae8029062a056c1658c87098e14ec2388107037206320abc9ad02b9025e37d855d011a029c72c80ef094e054c05d86d90dc21b7436a80970d0d054e37d887310c2221443e86a7012f0d9c2f74019802a0f141e980c3023a35d41e580ad004e108400c8233042e132c2708489050a0b3c0f681ef034e023405384a7165603bc26b8cdd08c2025c11784ef0176197c3708645088e126a0a3c027025609ec1314019878a00546ba83d3183e030c08e80fd1e220f2c0138421084a04ac05484c70032082c07682630b8e089c13e828109c21224241884b057e0c54314856c81fb123c60584e1042d006621083cb098e00541e283d3018635d40fa8c1f004e006424484e1087a0b2429d802d01fa04de0838ed10956218207ec4e10842131c0548129026e034407e846b0f5504de2708421098e02a4404843f0d8e)) (q (ReplayFast.packedGroup 6 0x2641e583c3004e154c01781b7003203d404b80f9002a3e9408d80fd00660fb40888d310a7904460138015084a025401281b7003200bc2a980f5012e02641e583c31f4a046c07e812b05963eb429a8dca81fb009c29d82cb0516035676f8e54813300bc04a8025004e154c0db801901ea025c07c8015084210940958099077a0ee47d2811b07da0c9c05d84c70a7614dc7d68477092902ee14281ec813300bc04a8025004e154c0db801901ea025c07c80150242221c04c809f859214f429d80331a020fb204cc0270aa60b3c10a828710760f14091409787921c742724019805e009c210828d0a7600641e780ab098e17b404f8c28803300bc04a8025004e154c146853b0066129c66e8019036e147c00a812b012e0de477883c31b720f2c1cc8d3101320b3c76f84a302ba03f414886c90a9a26544b589871316093c6234099804e0fb407d84cb043a3e9411a8121008201742e180bb0132053a05dc0150ebe1dbc3ab876509de1ab4309865e8133010415f80d501321b24065806b0096198a04cc0d50a5a21440248c931e05025e0178095004a009c2a9828d0a7600cc66e8019036e005421084c7012e0ee46bb83c5076a02ec16780990476370c69883ed01f6048402e811100d6012c02682530a8a049408a814e824b1d843ab82db0eb5045616c82bf019614b409c837d0d12206a088c46109321b242a68361052215d40bd895e8177397c64340978996005421284e5046608540f682cf015a307c06184a3012e125200cc027004a02542a984cb036e00bc00a8425003202ec07c828d19ba14ec253811119b2045479281ed059e221c2518121092a02b41dc80978172025a08ac0270aa6132c00a821d047608f4119883b0a720f146e181510ebe1dbc35987610eae1da41ac855909de049c1f784051ab104460138095036e02ec07c828d0a76337401780250aa6006400a84210256131c1e5839502220f0c6dc83cf0cce05740a88f5116fa1d4a088c015084a04ac09083b909ca3e9412882cf0946125407e8e07022102ee08a802701760fb208ac02f012a0094013855300323c441d888d11b6a00cc1eb84e50a76223c1c482cb059208540ad8edf023637cc0a8883c817700bc04a8025004e154c00c80bb05960b2414381150236085441d83c50792048e0ad81a8822b02ec1658015084a0c9c04a812b034a3e3424a40bb804e02540128e21002a1094193802f0aa600640778421025614f429d85bd08ee125405d8121034a02e460583b911fa321c0de84e5098e09441e581119dbe044205dc015004e02540128425092a14f4230853b005e154c00c84210236221c03582cf0176131c77883cb079e178c01e81118d920a444be40bb847608f4119803b062e05441b040998842342a00cc1b7002a009c0da80f5051a337429d801900673c441d888d107160f5a012c095005e005421280330176026409183c50792009408d8590804b005417d853909c606dc2128507024219ac1ba83d901de029c0128111024a045402081c707c6081c2bb4125814e005417d84e30842131c113835f03921ef2088c0a7002a0bec0888115044e10dc5094115850a08ec0f64111802a0bec2718041038e0f8c36481e700d60ce40884025814e005417d8027022a009450e888f044d045600a82fb014e3c2408a81251dd90456013812b15e62b8c58c8115049e1f82092c0a7044e0a140f6823b0082071c065814b0d65048e09180bb005e0c0c04c8373002a0bfc2718033012a06dc0138421024a061c26381af01de3bfc05b80ff0fc21ff43f581550fe502de05b8878835f009c142853d002a109407c83ed064e11dc65a4187804e14ec447828d01522062092c30309c6009c0e783d30a76299403f412381320dcc05d802f002a009c21080c50bda1c44263828d0a75026605d83c301320f3c0624099817600bc1e1830309c63bfc05d802f07860c0c00a82ff004e33642718095036e02641e583cf0a760a3405280c701c233b40918b3b15b207845b7412386be08145e081e515e5045e00a82ff004e04ac05085cb16762dcc12788088133005417f842107fa0f2c1c583cf018a031c0708ced0132005417f8f9103a2077c2d9880881c32ad45ac8205175d031e00a82ff0f7a155c5288baf03be2c1a05dc033012a06dc0178015004e07d408b82c9046a08dc11980c70a760de41e184e1043202b408d8585072a0f2c1c5804101c21b2405d4117842e085405f84e0818f009c21082c90466131c29d4033812a06dc0178027084203d4146853b018e0f0c26380330466085c1dc82148067009c0db80f5051a14ec063853907920f142538cdd002a10940dd80c10cd6076c09181e7022e00cc42684cf10a500ce00a8425025600cc02e8067035e391c0d241178e7a133c3a040338526049408b81870065079e40784cf1025049641484cf105d00ce00a82fb024a1b8c14e8029006605743b74125899e089427986e9015e0a7418386068247048c01381b701ea0a3429d84a719ba00543f486c30ff21f843fe87230fd61f8c20880630ab20d640928f8b0b5216942b785eb09e60fdc22281e6824b1c8c00a87e900ba018409280b90d31076e06084e3004e06dc07a828d0a76005417d84a7036a0f6401281db0fd21b0c3fc87e10ffa36ec14c865718de15220f3c7e708ee1fda012c0270842) (ReplayFast.packedGroup 6 0x109408d80bf05fe00bc1088077098602ec08380950162089c07780ed0656048c05080b7001e3412050c02701422dc205bc0b1002a02dc06781df01721f2c488898306922622067c027025626d458b8c3d15c102e60a585be816f10ec5d640b1804e04ac51b89251456286c504800b0161025603b8019000600b401782110176041c01280bf07ae108426182b1023600542128029062a157c04a80b7092a174c01d81cd059e12940858461044e38c41f8814d141102de09580b91c0e00ea058ca6b187a268a04ac027025630145dd8b6913ca30f45cc4077804a00b401782110236000c00c83cb00ee321c10f8de501a901de016802f0422132c0128015017e0bfc08d82b100060064210812b098a033403b8fad0172057c703803d0d920a4448d806280ef00540168025017e0bfc001801908421314066811b015a109424a80770082029466f822d0d3a034c48d85950f961e6c34b8571061d01de016802f0422174a031c01519da1f2c3ed87c304620d642ff402f804a046c00a8027084a00ba016c025002a009c212802d023603141dc802f9c261642016c025000600640138421025600b41ec80ef005e131403184e51de20ec41cf8107044e28ac5358691146e325c52d4063805e009401680ef01e6000c00c80271c26018c1e1822701f9018e21084c5002a0bfc18188190796033404c80c7016a202443988750fa212ac068402f804a00b407780f30006006400a8027084a07c420784a7072a0e2c1bc83c31b723bc41f68e130606045c017806305422abc6bf8a7a80c7045c01380ff040a202443a88790a022f12017c6c30ff21fec3fe87e10dee018c593402d804a000c00c8027084200b40f884c307160f0c1e58db91de2384c1818f091bea0c0c05b821f01fe08ec3fc87e300820f8c3a7844b132500b6012802d0032005400180271c8a01ac0588e13005e01dc17f8377060603b405b80951dfe0f2c07f867f18ea033c07e40b189ca0f143c181a8805b006421084c5084a00541958025000604ac01680f9049201dc2728ef1020e14e4113855f1c6228ac51b8a5513ee012476140778842131400a80271c2600bc17f8377060620641e580cd012a018c439887510f21c143e8886b095634ca016c02501da006421084c50006005401684e309ca3bc41da83b11c22041c29c8077009604941b68118805b03b400a80271c2600bc17f8377060602dc04a8eff079619fc63a802d03be03f204ac01505fe108426280cd0e16031a012c015004e1094095809501ee03ec78f827f004a098a04ac003003200540138421084a02541e1831f078a130c17d81f1020e02c4088822701e204541dc83b307da0c9c0288125055e3b8c020810e824b07c40a981b9025104560018421003202541e184c303e20f1408380b10222089c00a8027084a08640d483b102ba0fb401e804d064d044600a82fb070d02c604a83c30032000c21084c303e2041c00a83c505f60e1c00c8003012a0f0c1e280b101821084261831f03e2041c00a8027084a04ac11380f1024604440d483b107da09c4193812900a206e40de82b7034a013403a411183e203440888439014304ac09280a08163030421084c303e2041c0d880270256138c05880fd024604540508b71024b093c59c41238a9e1b1a08ac43901a104460138bc31592069c58b40fd89c6108426181f1004e03f41af87f90ff61f843fe87bd0956140453540fd8842130c013812b0142286c5078a1f049e2042058c1f101e2089c0f980150fd21fec3fe87e30dee09e4200841106b218fa04bc1df0c05025600c8003012a030c00a82ff0842025c1a782191c1603d42708b2b02160acc1e581f1019a0b3c11a8041014a053c15f80b1115e032c19c8ced1e0102960f8801505fe1d2c7a88148812f006400180950186005417f85b709ca025c07a820b1b4a0c0c55a89f9154a29ec1e581df0f0a33b204bc4e50b6e006400180950186005417f8027084203c40858097079620ec16281ed098a027c3038530813f00542ab8ced0d72227420c8f908133005417f8738812f13942db80c3002a0bfc00c802702560c0c55a8a9915962a941e5824f0a861ffc1768808812b030c00a80270842130c1b981f1012e16dc272809501320c0c1f68ac31eda2b1c20e86b50f99026607881f1002a009c212846519920c9c20e8079009a09c402f899b0d71025e21084c303e20dcc00a8027084a0d3c10c8e0b01ea138408582b307da0b3c193841d00a2013403a8c0b00be054c09b899b1369025627281f101ea20646d28302800704240014033884a1642017c015078606ca012c2ad092d000e0538379014a076400a8027084a0ea46dc83cb07320e341cb80251f521c4401782c5041608ec41d80f900820c0c1f68117064e000c1968800805f3ea40ec802703de394c16180f910760f641f68303022e00bc0018acb154a05945614003802a000c5d38bcf017a155a001c015084a0c9c1968003176e2f045d783310c8d000e00a82050006155c5f0402f82562a645bd8b9700062e12012cfa1002a009c212812b09c23bc4159819f046603d407c821503de0fb408d8fad092a129400a8d308033009c0178095036e00942a9801901ea025c01980a519b2029a019c02f012a00940138553036e006407a80f901323bc40198121013e0852019c095004a)))) (q (q (ReplayFast.packedGroup 6 0xc003402d80063192013c0031de500961e783cb0079006613f85110a75005601e8e63007d000e001802f01be00cc017801500620bfc0128003004e1084212803707aa139401c802d1c22154c46883cf07a602ac00c82ad010e0e6c17388a301ea0c9c0a48051009a155c08c805f040e044a016c039005900660188033000600dc1ea84e500320f3c1e981cf0736041c04c80c716de08145e04039806200cc001803707aa13940128019004e10842cc83cf11a213141e98107199201fc17383030812045c0638429178100de01780e5000500ce0128015084a15f40018237005e0acc06f8214805f00c40018033005e0f5427084e50566366a017c031006e0dcc00a82ff0006006421083d507a600ba01bc3cf000500ce00183cf0062000c013803704320f5401983d301d60eb4181806f1c260ab4100403388420064001803707aa130c10c8031058a082c11e82410066041c1818997162a034468b8b6e806f000c1e9803106e6005417f8003003210841ea802f8bda036c0ae84c3005d00c61e48002804b000c1e4800307a6000c1ea80250006005401884e509c208dc15982150236339467a80f502161c62018c015006e00c408f8078806300dc15782b7006100de0018033006208dc21e85e080630c0c0184033804e154a018c01919ce00c40128003084200cc4048873079e130c42a84a901a100ce67385db000500c600a82ff109e21d441587fb11120bb426880e0804b009400a8027084a04ac018834f09ca00cc24b82a904c609fc13e8893002a0094018834f09ca00cc105800300ea00dc03f4033802a009c7098da51e3e01e2018c0250062082c00a82ff000600642108ce719ea067c01b84c511a20f3c06d80df005f134c052402587aa000e0018929005e00940ad8031804e04ac0184025805e0094001892900320054210803905f601041e383cd00660b9c0408063018601e41a7804309ea394c72c85c080c70204020802705523c7c0a380f100c50206020802701da03cc6af80628087000c1e3802f1252171c06283cd006600e4020801505f63e0c2db80830d9202041f1808b0b96397c0df8f33190e1c2a01cc3d1000500be001802f12520f4476f402f800624a4017861b02b206f400a8d1a805f00bc07d80f9004a000c00c83c7079a0ddc0488e5f1252237c1e88421079a0b9c00a82fb078e009c26480a50072384c10c86cf0086052448d8557013e0c1405e8ba48087086421082e7002a0bec3e686bf114633b428e86cc807300541e882fb079a0f1c01c8043057e1afc3e087d1016a0282048c3c7002a009c2128cef018a1d642be402f804a000c4948019002a0f1c01780ef07a20f3401980a701221c4421e84f503e23b7c0ae8062812300bc0778003078e009400c809080c7029c21084c9044e018c64a80a481230f3405383d108420b9c00a82ff004e10940488497092a384c30d84f5008207c405286ab0b3d02461e680a707a210841738929002a0ad4722806b042a221c01e81590d92018c0f884f5074e159c36187eb01221bda031c0a7084213241138924805f000c1e380c3125200bc10a85b7004a00540138425079a00cc1f680390aa6125c24881c11a621292017c01502ae0b1c00183c701860054212802f05660adc2db83d1092a186c6f9804100be156a01cc3d108420f341738027025613d42ee8ac9152e093c551402f858e000c1e380c3002a109401682af0922000c30d84e90b6e0f446f980410d92020a016c0151e39009600183cd004a129c00189290032009c0958e59006607c401787dd0d7e1f3409383f900c6297450b8a251462148c12787c1012a00e437a81030b36188c049802d044608146b84093802a1f2c49483c7069e171c3e880ad0996102c1d5403983e2009c09580ed04fe00e41384063894e07c43e6842106f6024c0318a2c8127129c0f880190fba00cc3e6837b01621484210812b012611c47878a288163009c21080631491024e25381f10f9a0dec00c87dd07f200543e58421084a093c0ea85d50ba2305c61785c50cd2024c058832b07b20dc41e882f505f60b9c51d40b18842018c51e4093849e0f7c69b84d502d6307428682a306ae1032017c0031252129c72c8025094e3ad40f086a1141d00962538003003200540138425025602340f883cd004a00b4019802f0daa1f3404981e303ca2b3c56d8af515d602545728d8315d20124648861d028615a204ac42100c70f44173402f8006129c04683cd006607c41c0837f0a26000c0178033878e0dca017c01508420f441e382fb05ce33b45e44025800624a400a83c7004a030c08d843d09b600ca016c7bd0ff612bc3f54025800624a400a84250432085426d87c88007006400a84210006009401681f5056200bc1a78219042a132c11a8233098a0254058810707860f2c6dc8041014a033415f814f019622bc3ed87c30896018a058c421098a132c00a80b701620f0c1e58db900820294066814f019622bc6768982816f009c0958a371456286c5358a09049e203c3638753029618ca058c227024603bc1ba8e7b01420f1411040a18162028401380bb017202dc4cc40bb802a0bfc5518bad176a25dc1d280cb0db102de05880a1025602e4127896c8163009c0958af1162e093c5704095843201de6c38e1109c100be01681f5004a000c00c80150842) (q (ReplayFast.packedGroup 6 0x88e1bc80350b1108860e28ca4843f01144dc8b2084372d7c21b8b4e841b08cc28441e183be37340f0420b8212035c19786ef1e9e0de40ec820b049219d2105c1d5096e17540bb85f91c5635520f0c00f012d054e008860e828707840a94125829204940a14207873a07fa101c6db015e1cda0ffc3c10b12172c42b408f83e200ec0bd804b003e16243e786d70e0604940478a0e82d7007c0b541fb803e05ea0aac0bd02aa37aa09fc459034202f46f58ca51b1a096c0e282cf042204fa0a9cdeb02a602f20fccb03003e2faa0fbcadd003e2e420a1cb2f159e2cd45078b3b02862cda0f9cb5103d710cc5b041e996da2864098c1310162194a0f3c1df06fa30c41248cea83cb2d5c01a8b5a8147028c59f4079942601e45ab41dd88ae190a0edc049008a2752075c34501d5075e21a843b1565073e1578e4a831f10e40c741c983c60e041708da90bf60f642c68f04838f10ec21a81b717962fac0088126837310e421d8bce836f10ec76341b580e6046c70741b387be3a8a0c7c18f024e2fc209fc0d91271049e024824f024e093c024863b027e34f20d8c4f5098d06be21a86c4823b047410041a98876177a0d3c4391c9d064621d8ebe80c710d40314187804e0fb20bdce6b02f600b4569417b9cd610d40168b0282d710d41ad416584aa11e20afc3d90ea9040e22e810282bb05f46f34159808e0d2401085690982310a05dc349008e02ea0abc01b060a0be41f282f5141905560bb8249096d054e0bb82490ce5054672f81f9066d032e02380ca828f113c0a3414f866e0f3c7a7414d8026003c51d41478a6611d20a2c26304f6389a0a1c3a3113505060428e0e827b0dfc736413982fe05c209bc0df0772307a099c01105ed02ae05583a082630dfc6cc402b86fa00aa095c1df142d049e0a1814118c503f607e864e824b04940ef81268253077c50a412783c62b5a092c9fb03c2286a091c12300260044505412395fe003c52341198b86255c0048a10822733e433e8ad081fb10e477040f18a4e0b92066c1e51bad030e00082f2810310ec061407986fe194200fc43b086a007c049811280470b5c019401f8106007c21d8078803f007c69a8435019a10ec08a80fd01e200b404081e103b2008c5268be7000e107c1fe40fd804e03f208bc1df06fa329a08ac435005a018a083c7431c1d03c60168b8a81b7036c60f408180920202075c1091d49008e0ef807f0045031e0f080c6819f10ec75540a1887618aa00fc0830876007c03cc01300f1007e041801e813f050c09e85be803f007c0168e1a806f09840788d5a80470df40ef80eb063a16d42ea8e32803f008c013801f006e045421d8079886a00b45e54037840610e421a843b17b22aec04f8bf2803f009c011803700f2028413085a10dde05dc0678047003e041c7418a3e820f011c00f863707b200b44e78c44819f16846ad826108ba011c00f80310ad2187408c80bf0876041a050c037082901e601680ce806f009c01184fd01fa00dc03c845d0b42351421a86ef02ee2fe419a8047003e00c40658c0f026219040ef81dd0c4211ba03cc047003e03ac01885b5006e011c00f80a103b207840918109066e0de4098832d00b605dc60d814d17260e4c5cc4037808e007c01885690b6a175430e85fb00f207640ef81170246351421a8a5f006e00b45264123886a289a07ec435005a03f208bc109022e0cdc124837903ae353409d832d1c3a306a08cc6370402045c1ec82b506de11cc1bc8e5e822f0cdc4748636822b008c0c88045003e00c44638d3d0b7601e409681d10289044e0168bde81fb10ec5ec40cf88762f1a011c0230106033a078ce450401033e00980ce819b00b436240238046272a043c4550a9617c45964023886a008c0138bb101e22ecc16b83e9061203345bb845d04c237dc07c8087088503361bc8bb90322033408785f90c7a2e8c1c7839114c103c60118bb9004e2ec400f80fd16ee117413085a102ee03c42a580ff008614645d1851f0516195415e8fa714660de40f4833681fb00c406640239396008c21a80fc8223378c0fd8afc81fb2ecc07883bb00c710ec5d54023886a03f408880231a8a2dda011c8f3008e06442a580631746044c5dd843b1756027c0118aa08227113c201852f18a62eac28c83d90692352a088c0271d5903fe22a854b1d4e03fa01bc047006d043e152817d1869017e5208a4d00be248a083c02d1475040e0cc825d059d03fe2a584550a7e146207ec43501e310e45de40cd8322172406640eb83be01e2072ca0100222bda070c43b1d7101467458d9500a2168206ac47d026503461be81df193d033e21a8ba2819b10d43968bb8819730ec2ea81e11bf2308a063ce350269030e21c8ef8817f16d42ea8dd8817b06846cb40bb804202e61ef8c44816f07f416740b59d2e02c62b585d71bb102ae6168d06814b077c0e940a1808e007c03c409f877e38041e88d7c80470dec23084fd0996008c75482730ac60ccc1ee86090455000e001872a8133000c1374095800616e2049c0031a3d024600185ac810f000c25f4083800617a2040c07900ff04f40a18e3e80f3004c03acc110276330a037c3b9196100de19a803680c7000c168842d1a81017e10d83111891010e0018d028073000c53e40379bd20b72019c0031a8d00c600f8ee6805f000c1688d46800f) (ReplayFast.packedGroup 6 0x5ec0ec8f4f00d20b443a6801907b2089c06782d3007a0c04020823500ee1d44062815904b901a60948b32807b011c60a803d1662284c0f38b54807b011c010888a8033009416b8031044e05ec06780a105a20b4c21182d5007a006406e819d002601dc020830103e602a406982df03b217dc7a78c2d00d2086c6488c3316b60e8c5b940d3802602a416f88f90bf605dc2eb81730492075459e8b3281530de41b5837d1cbe284c50f8817142901de06780dd02f60b140128243047602a4026cf4f03ae0132034c0cf09ee006410884e501ba00940bd82c5009a075c6e1404d85ae0b44169858903e20e7403487ce803300c406782c5004a0b5c168875101a6031427b80190786013428783c5079201040eb85890dae1fb40578732809b033c11a83c91b85006606780250062034c06284f702f60b5c168841f08461394270823500ee08cc11b803b008203ec07b804b009a0f2c0b884c70916162400c848104a1031616b82d304320f042e580c50fe1034e0848fa2818b0b4c16b85cb07821d44162810309f2034c11e80c482070b5c16882d3040d034e16982d70b960f043a880ad079e03160908202815b0b5c16882d3083e131c0ff4031819e0b34050802505ae0b44169841f05aa00c405e8deb04620814129818301d63834103403d819e009416b82d3007a00c412983c1020500f6067821d01420094014817b024a1b7c01e808d1e9e397c0848cd90e12220413c8fae807b009405080cf02f6049401e82cd05ae0b4c09180ad0306034c126819f047e370c06240d3858a0b5c1698243046a075c062c0c509ca040a056c02502460284067817b024a00f420f80ad01a60934121852b0989034e20f823b047e0104069805b19ba0f2c26140d385a20b541a240ad8dbe087416682c502c200a40b6812d0f5e189c0cf803b0ed61fd402581ab053603dc0c985cd0242165c05680d282470b5c1688122825b107c27c8e0c824b0b5c168841f048a08f412080e3049a060c70681238b120e7442d403d85ae0b4c2118ceb02e618dc07d80f9009600f406e82370792143c081c5cb10d900f616b82d1083e00ec01e824304760f2c706858910b5033e211816503fa066447882ce8143028412b8fa68143028406780a101ba05ec06b8235047208cc037808f80820f2c01282d705a2107c2638589011e1f3c3b1812d0f15035e06e82cd058a009416b82d105a603141e383c31b86397c6e0823b0b1204943e740cf842213dc71d40a184ae02840fe80e90205028612b80a1020602246c4803a814334d41628121059a009416b82d105a6356c2d08261006e03d4025803b007a0f2c2f18243078a370462a81fe806306840428ca4804b00c40128137027100c6012813901be021473d8667078a0314054822d042d009601282d30142009416a82d3035205ec0678013004a00c40fd813905a60b5421d820b031d033e01282d105a606e2018c0cf05a6028421c817b05a2048c01882d1024607ec169843b031d00c61698423034e3bbc01880be819f0b4c16a81a88153037411a80c480df035c03780cf078a0f0c01e80a9011239c2067ccb1117a2532037c0d70082018e1e58e5e804b04e401282c3058a084c031806f03d9018e09c80250426108c0678d9102ea07ec03140cf81ae3bc40544025827207ec01281cb04d2108c0b8806380c60b4416982d5019e071c0c841cb85a2107c21182d501ae3d3c72f8d5519b20d1403784830422174c1e5804080c70b4c031403f883e131c14384c2804b00940fd82d705aa073c167828904fa19d2012c1fb0272107c16582cd0112072c0128185038600ec01f80d703da0f2c6d640258396022416682cb04d207ec211817105ae107c16a802509ea0fb42638b2903d9072e04482cb03f60b4420f842305aa09b40e181cb00ae14ec241834484db0224136813884d304e41348089037a09b606f803a84d3073c16781650349075e16683c31b81073e09c84f704220ee4272413982720b4c0eb4139887604e40e784f704a609741198237046a010416b82d105a6107c1e584c70152052475e84351f661f3a12ec4f70a1e0b3416282d309ca0f241e18dc31b8208ec05481490f7e1c8405786c084a7081412584e5078a119a102c243048a39ea0e7c43905a610ec77c413985ae0b4c09c821903f610e40e78f2105ae0b4c16a843b175e2fc45ee820507be0fb43fa41cf85a63c320d8c2d105aa0d1426c4139827205ea0a0cd910a9609a40a04139839e007c09c8085182601cc08f821504d236440a0c253091209a4168841f08460b5416781fd165205040f681c319e23a541a28483036214ea09cc01f05ae0b5409c8215054e0ac400e4139803e073c211850f04ba099c167826902720632134c2d705aa0fb2133c2d705aa042c132c3ed01ed097616b850f003e0b5400e82ad1b2109463e7883510ca217c2318a34820f09741288106839f073c128c1650331073e1288107839e06947048089037a041a0e7c2af0aa2363c0e7425184a2097616b82d50336068c1f682cf04a7042c71c8e7884a3152c0d182151b2109363eb876b025a1e42123c247049708dc11a8e7a848f0a9c64282cf04fa39e2118c08504f608bc697841b059d08be11e823b1cf508b615782b100e508ae5ae8b4e845301ac72242279bde00b44df4127824e0452112ca9b0179))) (q (q (ReplayFast.packedGroup 6 0xfc08d820d059e3474110403f8106042402080f7006e007410081450a2a0fac124803b029e07640168177007e014c1d48185003e33e409a823f004a16c427385c502d23a32029c109008203dc01b8201028a14541f5803b029e00fc1d48185047e139c07e404f803e327c027404180a6009c049803b003a053c2b0828303b200b40bb8109011a0ea401f818510ee087411f823d02a20de41cb83cb00b60154036800709ca03f400f80590082172c079880b0e0e1d9c36d882107fe09ac7dd405b805a05dc1968d7d01fa016600f8c9f014500fe01b8e5b010600fa029c093029e0a0c01b81871651010601285cb10da20e418d8848806f020c013810900a6010401b8d5b1a8a0984100806b068a0152020c0270082024c08480590e8635541a28d3b00d6099202cc02700b2010402e825b04aa014c01d8f4f012604240bf818302de05b4167823f07520fb41a280f700aa01b441d84968083024c084802700a6010202cc01d00a6009c049810900b200dc020405980b206040bf8027012634d4073805a80bb024c1f6863680b70fb4167825b0c6d016601387431aaa0d1469d80bd1c85014e02c8053003a009c0848f4f00b605fc0c08183059e08cc49c8e4c80b73d3c00e80270e8635541a28d3b08a6390c0cb82331271016602980d900b2095405b405981b2014c23c82cf13b232ca029c25b0239013e73f8b3e809b10ec7108b8c807f0d1401f404187da3e8a01fc10900aa07146aa403d83aa083c0e9402b9ae6043471240178092077c00b81d50baa0074041895900562cfa00bc049002e2a0c0ef800f005209241278b5b03ca378c1bc83d91c2e0dbc30b86150c3a171461c85870bae044476b809b014a05dc06481f502ce24e40328226802f077c0078029002e09241278b5b03ca378c1bc83d91c2e0dbc30a861d0b0e175c0594017801e025c00b801d12b100ee084897b042a08dc1198f4e806301245aa8ad3025e003c0ef8ccd16b2057408785b50492062c60b8086805300b47488b56804b00b4115401d802a001a00cc12101e9005616b8423003200c4014803d00ba005424b84910382069470282b5037613a200ac03d00ba00a42a8854b002a022400e80e9059e009406f801c804b3844133401d8052152c2a8803d00ba006416b82d5004a0b24131803b0422384400e403b8052009427b803b1b861392012c03b0082005404480290aa20b3c012810d0796029a012c0290aa2005404482cf0076010401281f107960f4401f40258052154400a8089059e00ec02084230062013c24a803d004a042c026828f00b501360bd82d705a20b4c20f82d500b20f2c26485890f9e21140a4834900d100ee2118031009e1254014855102f600942e98235048608ec02684e4802b108c018804f092a00a400a83d300760f442e983c5046a139200ac4230062013c24a8ea10029013e0148551007a017400c81a5037a014c0448e64807b00c40128227010a33d40188c13034600a412982151b22152c08340298062009416b82d3005200f402e80851826013c3a883c10432172c42487f10d4a0d7403e857b18de1844030887b091621c424f8433166208245ac406188220a7c2a484370695013e018803d010a33d201ec03d009e018406f806280c3018401e804f00ce056c11a80d680c300c400c803d009e019c211851b01be01840bd804107a235d4080808e80cf00c400c82d108460b54033849509460d1472e406781be014a031c2b905660302030c06f009d014e15b868d0349013e01e802505ae089c018801905a60f042e58e1110921cdc03380610f5a1a9415b8089034900f601280310032108c24b84911f5a070470281a505520ad410082a9058a0b5c113817b05a60b540f6803d0782172c42487f110161f4c0e8806906922cc201ec0df009d00c616982d50b0200f40188025005236fc02e8073194a047c0298063042a050416b82d30782172c35287f1035a01ec14d81950af5018e74a807680a700c46df8073023e1d0c029818501c608bc7a740539b7e0b4416a80ea807b0b4c16a8355007a014c07c810b006203ec31b80630d2a009416b82d100ba329408f8e950f521624038805700ee0b3c0e181b480ef08bc1028253015901c6168841f05aa0d14230849d0f6601642518ddb059d014e031803105ae0b4416a8dbf00e60fb407784fd0de6014c02a834508c211fc26f87b880c70b4c16a8580807b0b4c16a85810062006401e82d305aa01cc1aa403d85a6108c16a8417055603cc076869500a601543d786f304fa0fd4131835500ba00f424987b30a22159413c87b8807b0b4421182d50912016428b4031807a00c46df819b021208041188e26807b0b4c16a807106a900c66df848f004a0b5c16a819b034600f41f68063059e08bc0184063828e06c2018ce9501d208141258030807b3a5400c802501f606341188247194203a410280318182138c0564019819e03a400c83d9004a00c4113817b01420b44169842305aa037403b80410602018c3a6803d01a62d0201ec013007a2d3c59980b5142901de0548031019e009411d823500ee3d3c3df86c10ea20314057850f0e41037601282d705a607ca054c17b004a0b5c0ec8f4f015204ac59a40a985aa0094018817b03b23d3c03482d10e9a089c05082d30152034e59f80bb169902a616a80250062) (ReplayFast.packedGroup 6 0x14744400b801200b4005801307be374c0d980831799004e004802d000e000c0a4800d003e294c5f7800f0002012402381f702862772000c00d001e000c00080748017000c004802d086a07e4006802d00060f7c0058013000e000c0168009006a003421a8191036e2f2c04f81df0ae605540238e1a8027000c016800d0016004621782d118b20642005c4350012001c093814d0026002c007842f00bd0036004802d1d66000a002c13b0149000e01680930106000c004800714262d4458f8b3f00220df4006800516aa00c4012845b1b3a15ac6668ad2801b002401b8ad3012600240018b1f049e001c5098b5101062cfc1be81df096e05f46188fb516aa0f646fd8024801310ec175800d004210cc21d80071432005473f82d1166e00240148043006600dc5b38e2d15a9002621d8433002e006c0108023000e286459b8009187617542b48653086e02ac1bf81e30079008e21d82eb001a0084219843b000e01240228a19002a00941138db31cfd00860498022802f10ec219801d12bd005621d81330092011401281dd044d00364d88003803a008401d802b0006005c0128039044e05ec0238349007e3bdc00580b9006e00340028043002900fe01d800308b2005c0128039044e0d2402380210056024408980b9188a057c01b40398076000c0498017004a00e45678d351bd600dc020824907be29b41d28dd119d230ac56c854103ea364201cc03b0006005c012804b1a6a37ac05e8037049205dc73b80390042078401f4039874a34dc30e85d71b9200e2025c093002e34d4020c11b034202f4652804b04c9008600e80030042089c00d893d008225546b581df02aa255a01dc003012607aa015c093005607ac001402b82f6000c015800f007100ae01d802b1a6a089a015c03b04c21684002845d0052000c00b8025086e03fc0158b3a807f001c4f6403b802e009401b80030176089c014843302862cda001c02d000500c619a80308007024c5a88017004a35ac59f8007142600c419a800316a900e62198038802f005c6ea8e2103e5005e00b8e21166239dc00bc17b007e001c00b845f007501060038918807f00fc22f81790b7a0cfc078842f005210cc5b38051000e07a201fc1791c42117c02880070b7a0cfc01b8a1316aa03c4098842f005100ee0098e21007e00ec509403f886602d450c403b86fa367471080b1166100e60038a18806f00b401b4035829a0392017cc3d0229003600681568003000403f402b8042032a011c43b03d50056017836906322b445978035033a008c0158deb017a09240bb80391b9a077c00a4039834210dc5a5845916122a0409f8ce514220d1c0588de0806b34d4015802f805a2cfa015c02315a22d1c113804706923a0421b8b4b00562c740be80b9188a349c2138b4c8057089c21b8b4b1d020d240118047017231140af8b4c8047001c3a640179cfe388459f4015800e2842001c003167e001c5098031065a005c00a8b56802f000c59f800714260df40118b5b1922185456980cd16a50056569842b094e02640198015002e060c71e81fd0116015a00bc0251662005c58f4003885a0d0c569844d00062d442de802b0049000e2168002805700bc003802300f20f7c5ad4005805a00140b5802380762cc2002c16b1cee05ac0028e8b07d600ac06a8094800b0094020801d007e015401a8379000a030c6a280070072046402982f0800b013c02a8de30492008c6a28007007e2c8c02d8a1700220124693800502ee17cc57e832d1b562d8202acd45007e014c01f80071a8a013c02a80290126001c50b805900b70074743405982a610dc1248b2d16c9015602981331d25014e02488ee809f3514003803f00720f641f4822303d60dbc30a80c30be61d3470b82df00920c1400e8952808300fc01c8e7e807f00b401dcad30076024c5a84017802e001c509403b80722cfc0038a13003a256408b8b52806300c4014803b166100c659884a700222b4c0688b2502ee2d6c2d08b1f002e00c201dc011039100de7668b5a805710cc21b8b6a8033045459840078126001c0a78187000e00dc31b827b1651001e08483a9007e036c00c8d550056007408483eb010600b41d483d9065a00dc01d800706f20f3427280fd003e33e40128e8d009217d40514007812600ec00c8d5500560fac041834510ee0424016814f07521d0c01b8e5f02a20f5413d82010452001c27280810b963a34405878f02c61eb201fc0830032355401583eb029e0d1443b8fa1007d00ae016814f021203dc00c87430056010433281bf039a001c21184170929010631b825900820e640f7404180320b3401fc01d11cd00ae0fd863704be096408480f70032024c0468d0d0236001c1678665033e0ea41e5821d01ce08ec77885cb10da1e3c38387670db620841fa82751f750066013803700320b0c163818900a6097c2278201057236dc16282c303de053a00cc037021200fc015801904fa098c276802b021200fc049803702ee0064124827d04c607ec027832d004a089c10f804107b23e8a027c03f021200746b740418642306461c8b1b1bbe2c8a015c03f003a010472b802a808300b400e803f02f605dc01b8109029e076402082cd01b2062472f808306f235bc1968341009e014a020c041029d014e01b809307da2ca2020c10911fa07ba01fc14f0506)) (q (ReplayFast.packedGroup 3 0x2401680030022006c0ed8b868037115c25081af003600bc70d401b88ae0244026401182c20042009c00d000615ac0094005801a000c2da85d50009005e00a800d03be003c001843508720dfc751813d013a12cc25a83db1c06140c32c80c7189a39f2008c00d03be005422c80bf0b1602c432985fb0c3a003c005802d000610d421c801106fe04f404e84b3020a12d2008c43500122f6421a8009187e06bc0088be6802b024c001802d01c1002e0498003001a007c0048007005a002c5258be3001e077c0008127008e2e2411289d68017001c004802d00163b1c001400b801a000c00586150c3a16bc009c5d7000b) (ReplayFast.packedGroup 2 0xb400480190012001c0018435005a29340018009005a10d40fc80130ca60014617858b001a077c0058009005a000c00b8001001e06440bc845902aa2f6c0488bc6801f00340058009005a000c12784310296009c00e897e800300142c58c2f0026194c00b8015001a077c000800f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26984 : (runProg 6 (evenMask 217) (s26984,get4 s26984 0) p26984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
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
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h66 h67 h70 h73 h77 h82 h83 h89 h108 h116 h119 h121
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u77 (R u70 (R u65 Z225 65) 70) 77)
  have u6 := (R u70 Z247 70)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u108 Z2473 108) 112)
  have u110 := (R u112 (R u108 Z2477 108) 112)
  have u104 := (R u112 (R u108 Z2481 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s26984 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4516,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1372,(R Z7206 u82 82),Z1372,Z1372⟩,⟨(R u48 Z2364 48),Z7832,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3660⟩,⟨⟨Z378,Z4704,Z378,Z378⟩,⟨(R u96 Z1549 96),(R Z7322 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2781,Z3883⟩,⟨⟨(R (R Z693 u6 6) u13 13),Z6641,(R (R Z693 u6 6) u13 13),(R (R Z693 u6 6) u13 13)⟩,⟨Z1818,(R Z7532 u82 82),Z1818,Z1818⟩,Z3109,Z4162⟩,⟨⟨(R u70 Z1129 70),(R Z6850 u116 116),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2156,(R Z7646 u116 116),Z2156,Z2156⟩,Z3395,Z4330⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4568,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1418 32),(R Z7227 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u113 Z2510 113),Z3710⟩,⟨⟨Z501,Z5158,Z501,Z501⟩,⟨(R u32 Z1580 32),(R (R Z7347 u89 89) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2866,Z4022⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z6757,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7570 u83 83),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3163,Z4204⟩,⟨⟨(R u119 Z1190 119),(R Z7047 u116 116),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2201,(R Z7690 u89 89),Z2201,Z2201⟩,Z3455,Z4382⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4620,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1456 96),(R Z7251 u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u51 Z2637 51),Z3816⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5666,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1642 32),Z7380,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2991,Z4072⟩,⟨⟨(R u51 Z955 51),(R (R Z6795 u82 82) u89 89),(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u70 Z1960 70),(R Z7589 u83 83),(R u70 Z1960 70),(R u70 Z1960 70)⟩,Z3211,Z4250⟩,⟨⟨(R u96 Z1236 96),(R Z7100 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2241 u111 111),(R Z7730 u89 89),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3515,Z4426⟩⟩,⟨⟨⟨Z309,Z4662,Z309,Z309⟩,⟨(R u77 Z1512 77),(R Z7280 u116 116),(R u77 Z1512 77),(R u77 Z1512 77)⟩,Z2734,Z3863⟩,⟨⟨(R u108 Z601 108),(R (R Z6405 u83 83) u89 89),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7509 u82 82),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R (R Z3046 u115 115) u121 121),Z4106⟩,⟨⟨Z1042,(R Z6816 u83 83),Z1042,Z1042⟩,⟨(R u48 Z2045 48),(R (R Z7612 u83 83) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3321,Z4286⟩,⟨⟨Z1316,Z7156,Z1316,Z1316⟩,⟨Z2316,Z7780,Z2316,Z2316⟩,Z3591,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4530,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1376,(R Z7212 u82 82),Z1376,Z1376⟩,(R u48 Z2405 48),Z3668⟩,⟨⟨(R u70 Z391 70),Z4722,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u96 Z1559 96),(R Z7327 u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u119 Z2821 119),Z3976⟩,⟨⟨(R u77 (R u70 Z702 70) 77),Z6736,(R u77 (R u70 Z702 70) 77),(R u77 (R u70 Z702 70) 77)⟩,⟨Z1831,(R Z7538 u82 82),Z1831,Z1831⟩,(R (R Z3127 u53 53) u57 57),Z4172⟩,⟨⟨(R Z1143 u82 82),Z6860,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u108 Z2164 108),Z7653,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3417,Z4342⟩⟩,⟨⟨⟨Z141,Z4578,Z141,Z141⟩,⟨(R u32 Z1425 32),Z7233,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R (R (R u113 Z2521 113) u115 115) u121 121),Z3735⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5248,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1600 96),Z7355,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2958,Z4042⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6765 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1922 u69 69),(R Z7575 u83 83),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3181,Z4214⟩,⟨⟨(R u32 Z1203 32),(R Z7055 u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2209,(R Z7697 u89 89),Z2209,Z2209⟩,Z3463,Z4396⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4628,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1466,Z7256,Z1466,Z1466⟩,Z2647,Z3831⟩,⟨⟨Z565,Z6023,Z565,Z565⟩,⟨(R u96 Z1648 96),Z7396,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2997 u121 121),Z4080⟩,⟨⟨Z990,(R Z6799 u82 82),Z990,Z990⟩,⟨Z1990,(R Z7594 u83 83),Z1990,Z1990⟩,(R Z3236 u55 55),Z4260⟩,⟨⟨(R u96 Z1244 96),(R Z7119 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z7734,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,Z3524,Z4436⟩⟩,⟨⟨⟨Z326,Z4672,Z326,Z326⟩,⟨(R u32 Z1521 32),Z7290,(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2754,Z3869⟩,⟨⟨(R u108 Z611 108),(R Z6421 u83 83),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1763 u66 66),(R (R Z7514 u82 82) u89 89),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R (R Z3051 u115 115) u121 121),Z4118⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z6820,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z2083,(R (R Z7620 u83 83) u116 116),Z2083,Z2083⟩,Z3327,Z4294⟩,⟨⟨Z1349,Z7170,Z1349,Z1349⟩,⟨(R u77 Z2340 77),(R Z7785 u116 116),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3616,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4546,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1396,(R Z7217 u83 83),Z1396,Z1396⟩,(R u48 Z2409 48),Z3680⟩,⟨⟨Z472,Z4737,Z472,Z472⟩,⟨Z1572,(R Z7332 u89 89),Z1572,Z1572⟩,(R u119 (R Z2834 u115 115) 119),Z3990⟩,⟨⟨(R Z745 u13 13),Z6745,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1848,(R (R Z7555 u82 82) u116 116),Z1848,Z1848⟩,Z3135,Z4184⟩,⟨⟨Z1160,(R Z6871 u116 116),Z1160,Z1160⟩,⟨Z2171,Z7659,Z2171,Z2171⟩,Z3433,Z4352⟩⟩,⟨⟨⟨Z160,Z4588,Z160,Z160⟩,⟨(R u32 Z1432 32),(R Z7241 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u51 (R u49 Z2577 49) 51),Z3759⟩,⟨⟨Z519,Z5436,Z519,Z519⟩,⟨(R u96 Z1604 96),Z7363,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z2967 u50 50) u57 57),Z4056⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6769,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1927,(R (R Z7579 u83 83) u89 89),Z1927,Z1927⟩,Z3191,Z4226⟩,⟨⟨(R u32 Z1212 32),(R Z7086 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u108 Z2218 108),(R (R Z7706 u89 89) u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3491,Z4406⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4644,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R Z1489 u13 13),Z7263,(R Z1489 u13 13),(R Z1489 u13 13)⟩,(R u113 Z2713 113),Z3848⟩,⟨⟨(R Z588 u44 44),Z6221,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7491 u82 82) u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3009,Z4088⟩,⟨⟨Z1005,(R Z6805 u82 82),Z1005,Z1005⟩,⟨(R u119 Z2019 119),(R Z7598 u83 83),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u119 Z3255 119),Z4268⟩,⟨⟨Z1255,(R Z7131 u116 116),Z1255,Z1255⟩,⟨(R u112 (R u108 Z2285 108) 112),Z7740,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,Z3557,Z4446⟩⟩,⟨⟨⟨Z346,Z4680,Z346,Z346⟩,⟨(R u32 Z1531 32),(R (R Z7309 u82 82) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2762,Z3874⟩,⟨⟨(R u77 Z654 77),(R Z6469 u116 116),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u51 Z1773 51),(R (R Z7519 u82 82) u89 89),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R Z3077 u44 44),Z4126⟩,⟨⟨(R Z1091 u69 69),(R Z6830 u89 89),(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7631 u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3335,Z4306⟩,⟨⟨(R (R Z1357 u82 82) u89 89),Z7178,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u48 Z2350 48),Z7796,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3620,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4558,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z7221 u83 83) u116 116),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u48 Z2458 48),Z3703⟩,⟨⟨(R Z480 u9 9),Z4930,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1576 32),Z7341,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2840,Z4002⟩,⟨⟨Z749,(R Z6751 u83 83),Z749,Z749⟩,⟨Z1871,(R Z7566 u82 82),Z1871,Z1871⟩,(R Z3153 u121 121),Z4196⟩,⟨⟨(R u119 Z1178 119),Z6882,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u108 Z2178 108),(R Z7675 u116 116),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3439,Z4366⟩⟩,⟨⟨⟨Z186,Z4600,Z186,Z186⟩,⟨(R u96 Z1446 96),(R Z7246 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u51 (R u49 Z2590 49) 51),Z3763⟩,⟨⟨Z531,Z5492,Z531,Z531⟩,⟨(R u96 Z1608 96),Z7370,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2984,Z4064⟩,⟨⟨(R u51 Z943 51),Z6776,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R Z1946 u6 6),(R (R Z7585 u83 83) u89 89),(R Z1946 u6 6),(R Z1946 u6 6)⟩,(R Z3206 u128 128),Z4234⟩,⟨⟨(R u32 Z1221 32),(R Z7095 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u108 Z2225 108),(R (R Z7718 u89 89) u116 116),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3500,Z4416⟩⟩,⟨⟨⟨(R u70 (R Z297 u69 69) 70),Z4654,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R u77 Z1502 77),Z7273,(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u119 (R u113 Z2720 113) 119),Z3859⟩,⟨⟨Z594,(R Z6269 u116 116),Z594,Z594⟩,⟨Z1712,(R (R Z7499 u82 82) u83 83),Z1712,Z1712⟩,(R u51 Z3019 51),Z4098⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z6809 u83 83),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u48 Z2035 48),(R Z7603 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u48 (R u32 Z3283 32) 48),Z4276⟩,⟨⟨Z1307,(R Z7139 u116 116),Z1307,Z1307⟩,⟨Z2295,(R Z7770 u116 116),Z2295,Z2295⟩,Z3566,Z4454⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4690,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1535 32),(R Z7317 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2775,Z3879⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z6543,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R Z1787 u33 33),(R Z7524 u82 82),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u108 Z3094 108),Z4150⟩,⟨⟨Z1096,(R Z6837 u89 89),Z1096,Z1096⟩,⟨Z2136,(R Z7640 u89 89),Z2136,Z2136⟩,Z3388,Z4318⟩,⟨⟨Z1363,Z7186,Z1363,Z1363⟩,⟨(R u48 Z2360 48),(R Z7818 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3639,Z4502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4518,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1373,(R Z7208 u82 82),Z1373,Z1373⟩,⟨(R u48 Z2402 48),(R Z7840 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3661⟩,⟨⟨(R Z379 u6 6),Z4706,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u96 Z1556 96),(R Z7323 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2782,Z3885⟩,⟨⟨(R Z694 u13 13),Z6732,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1821,(R (R Z7533 u82 82) u116 116),Z1821,Z1821⟩,Z3115,Z4164⟩,⟨⟨(R u70 Z1131 70),Z6853,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2158 u44 44),Z7649,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3397,Z4332⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4570,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1419 32),Z7228,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2516 113),Z3716⟩,⟨⟨Z504,Z5163,Z504,Z504⟩,⟨(R u32 Z1581 32),(R Z7350 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u119 Z2870 119),Z4026⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6758 u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7571 u83 83),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3165,Z4206⟩,⟨⟨(R u119 Z1194 119),Z7050,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2203,(R (R Z7691 u89 89) u116 116),Z2203,Z2203⟩,Z3456,Z4386⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4622,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1457 96),Z7252,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u51 Z2638 51),Z3823⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5800,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1643 96),Z7381,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2993 u121 121),Z4074⟩,⟨⟨(R u51 Z956 51),(R Z6796 u82 82),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u70 Z1969 70),(R Z7590 u83 83),(R u70 Z1969 70),(R u70 Z1969 70)⟩,(R Z3233 u55 55),Z4252⟩,⟨⟨(R u96 Z1238 96),(R (R Z7101 u83 83) u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z7731 u89 89),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3517,Z4430⟩⟩,⟨⟨⟨Z310,Z4666,Z310,Z310⟩,⟨(R Z1514 u89 89),(R Z7281 u116 116),(R Z1514 u89 89),(R Z1514 u89 89)⟩,Z2748,Z3864⟩,⟨⟨Z605,(R Z6409 u83 83),Z605,Z605⟩,⟨(R Z1760 u66 66),(R Z7510 u82 82),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R (R Z3047 u115 115) u121 121),Z4110⟩,⟨⟨Z1044,(R Z6817 u83 83),Z1044,Z1044⟩,⟨(R u48 Z2047 48),(R Z7615 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3323,Z4288⟩,⟨⟨Z1317,(R Z7158 u116 116),Z1317,Z1317⟩,⟨(R Z2319 u13 13),Z7781,(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3613,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4532,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1380,(R Z7213 u82 82),Z1380,Z1380⟩,(R u48 Z2406 48),Z3670⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4726,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1560 96),(R Z7329 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u119 Z2822 119),Z3982⟩,⟨⟨(R u77 (R u70 Z705 70) 77),(R Z6737 u89 89),(R u77 (R u70 Z705 70) 77),(R u77 (R u70 Z705 70) 77)⟩,⟨Z1834,(R Z7544 u82 82),Z1834,Z1834⟩,(R (R Z3130 u53 53) u57 57),Z4174⟩,⟨⟨Z1148,(R Z6863 u116 116),Z1148,Z1148⟩,⟨(R u108 Z2165 108),(R Z7654 u116 116),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3418,Z4344⟩⟩,⟨⟨⟨Z150,Z4582,Z150,Z150⟩,⟨(R u32 Z1426 32),Z7235,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2553 113),Z3739⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5271,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1601 96),(R Z7356 u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2959,Z4050⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6766 u83 83),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1923 u69 69),(R Z7576 u83 83),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3182,Z4216⟩,⟨⟨(R u32 Z1206 32),(R Z7057 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2212 u44 44),(R (R Z7699 u89 89) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3465,Z4398⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4634,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1471,Z7258,Z1471,Z1471⟩,Z2648,Z3832⟩,⟨⟨Z567,(R Z6181 u83 83),Z567,Z567⟩,⟨(R u96 Z1649 96),Z7397,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2999,Z4082⟩,⟨⟨Z992,(R (R Z6800 u82 82) u116 116),Z992,Z992⟩,⟨(R Z2002 u55 55),(R Z7595 u83 83),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u119 Z3248 119),Z4262⟩,⟨⟨(R u96 Z1245 96),(R (R Z7122 u89 89) u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 (R u108 Z2279 108) 112),(R Z7735 u116 116),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,Z3536,Z4438⟩⟩,⟨⟨⟨Z334,Z4674,Z334,Z334⟩,⟨(R u32 Z1522 32),Z7291,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R Z2756 u50 50) u53 53),Z3870⟩,⟨⟨(R Z612 u80 80),(R (R Z6425 u83 83) u116 116),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1765,(R (R Z7515 u82 82) u89 89),Z1765,Z1765⟩,Z3052,Z4120⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z6823 u116 116),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z2084,(R (R Z7621 u83 83) u116 116),Z2084,Z2084⟩,Z3328,Z4296⟩,⟨⟨Z1352,(R Z7174 u82 82),Z1352,Z1352⟩,⟨(R u77 Z2341 77),(R Z7786 u116 116),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3617,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4550,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1405,(R Z7218 u83 83),Z1405,Z1405⟩,(R u48 Z2410 48),Z3684⟩,⟨⟨Z473,Z4740,Z473,Z473⟩,⟨(R u32 Z1573 32),Z7334,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u119 (R Z2835 u115 115) 119),Z3994⟩,⟨⟨(R Z746 u13 13),Z6746,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u108 Z1853 108),(R Z7558 u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3141,Z4186⟩,⟨⟨(R Z1170 u55 55),(R Z6872 u116 116),(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z2172,(R Z7667 u116 116),Z2172,Z2172⟩,Z3434,Z4354⟩⟩,⟨⟨⟨Z161,Z4594,Z161,Z161⟩,⟨(R u96 Z1440 96),(R (R Z7242 u89 89) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u51 (R u49 Z2578 49) 51),Z3760⟩,⟨⟨Z520,Z5440,Z520,Z520⟩,⟨(R u96 Z1605 96),(R Z7364 u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2970 u50 50) u57 57),Z4058⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6770,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1929,(R (R Z7580 u83 83) u89 89),Z1929,Z1929⟩,Z3193,Z4228⟩,⟨⟨(R u32 Z1216 32),(R (R Z7089 u82 82) u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u108 Z2219 108),(R (R Z7712 u89 89) u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3493,Z4408⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z4646,(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨(R Z1490 u13 13),Z7264,(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R u113 Z2714 113),Z3849⟩,⟨⟨(R Z590 u44 44),Z6223,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7492 u82 82) u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u51 Z3016 51),Z4090⟩,⟨⟨Z1008,(R Z6806 u83 83),Z1008,Z1008⟩,⟨(R u119 Z2022 119),(R (R Z7599 u83 83) u116 116),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R (R Z3260 u111 111) u128 128),Z4270⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7135,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 (R u108 Z2286 108) 112),Z7746,(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,Z3559,Z4448⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4682,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1532 32),(R Z7311 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2768,Z3875⟩,⟨⟨(R u77 Z660 77),(R (R Z6509 u89 89) u116 116),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u51 Z1775 51),(R (R Z7520 u82 82) u89 89),(R u51 Z1775 51),(R u51 Z1775 51)⟩,(R Z3078 u44 44),Z4136⟩,⟨⟨(R Z1093 u69 69),(R (R Z6833 u89 89) u116 116),(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7632 u83 83),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3337,Z4310⟩,⟨⟨(R (R Z1358 u82 82) u89 89),Z7179,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u48 Z2351 48),(R Z7806 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3632,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4562,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z7224 u83 83),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u48 (R Z2471 u44 44) 48),Z3704⟩,⟨⟨(R Z483 u9 9),Z4938,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1577 32),Z7342,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z2862 u55 55),Z4006⟩,⟨⟨(R u77 Z761 77),(R Z6753 u89 89),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1873,(R (R Z7567 u83 83) u89 89),Z1873,Z1873⟩,(R Z3156 u121 121),Z4198⟩,⟨⟨(R u119 Z1184 119),(R Z7042 u89 89),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2182,(R Z7676 u116 116),Z2182,Z2182⟩,Z3451,Z4370⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4602,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1450 96),Z7248,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u51 (R u49 Z2591 49) 51),Z3764⟩,⟨⟨Z544,Z5506,Z544,Z544⟩,⟨Z1624,(R Z7371 u116 116),Z1624,Z1624⟩,Z2985,Z4066⟩,⟨⟨(R u51 Z945 51),Z6777,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R Z1950 u6 6),(R (R Z7586 u83 83) u89 89),(R Z1950 u6 6),(R Z1950 u6 6)⟩,(R (R Z3207 u110 110) u128 128),Z4238⟩,⟨⟨(R u96 Z1229 96),(R (R Z7096 u83 83) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2229,(R (R Z7720 u89 89) u116 116),Z2229,Z2229⟩,Z3505,Z4418⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z4656,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨(R u77 Z1506 77),Z7275,(R u77 Z1506 77),(R u77 Z1506 77)⟩,(R u113 Z2724 113),Z3860⟩,⟨⟨(R u108 Z595 108),(R Z6393 u82 82),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1723,(R (R Z7501 u82 82) u89 89),Z1723,Z1723⟩,Z3032,Z4100⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R Z6810 u83 83),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2038 48),(R Z7604 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u48 (R u32 Z3284 32) 48),Z4278⟩,⟨⟨Z1309,Z7143,Z1309,Z1309⟩,⟨Z2301,Z7773,Z2301,Z2301⟩,Z3575,Z4458⟩⟩,⟨⟨⟨(R Z374 u6 6),Z4692,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u96 Z1546 96),(R Z7318 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2776,Z3880⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z6557,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7525 u82 82) u116 116),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R Z3100 u116 116) u128 128),Z4152⟩,⟨⟨Z1100,Z6841,Z1100,Z1100⟩,⟨Z2144,(R Z7641 u89 89),Z2144,Z2144⟩,Z3392,Z4322⟩,⟨⟨Z1364,(R (R Z7202 u82 82) u83 83),Z1364,Z1364⟩,⟨(R u48 Z2361 48),(R Z7820 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3641,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4522,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1374,(R (R Z7209 u82 82) u116 116),Z1374,Z1374⟩,⟨(R u48 Z2403 48),(R Z7841 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3665⟩,⟨⟨(R u70 Z380 70),Z4710,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u96 Z1557 96),(R Z7325 u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2783,Z3886⟩,⟨⟨(R (R Z695 u6 6) u13 13),(R Z6734 u82 82),(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨Z1822,(R Z7536 u82 82),Z1822,Z1822⟩,Z3121,Z4166⟩,⟨⟨(R u70 Z1137 70),Z6854,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z2159 u44 44),Z7650,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3399,Z4336⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4572,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1420 32),Z7231,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u113 Z2517 113),Z3718⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5176,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1582 32),(R Z7351 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R (R Z2892 u104 104) u116 116) u128 128),Z4028⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6761,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1899,(R (R Z7572 u83 83) u116 116),Z1899,Z1899⟩,Z3179,Z4210⟩,⟨⟨(R Z1195 u83 83),Z7051,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2204,(R Z7694 u89 89),Z2204,Z2204⟩,Z3460,Z4390⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4624,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1458 96),Z7254,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2645,Z3829⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z5977 u83 83),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1644 96),(R Z7386 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2994 u121 121),Z4076⟩,⟨⟨(R Z957 u17 17),(R Z6797 u82 82),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z7591 u83 83) u116 116),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3234,Z4254⟩,⟨⟨(R u96 Z1241 96),(R Z7104 u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z7732 u89 89),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,Z3521,Z4432⟩⟩,⟨⟨⟨Z319,Z4668,Z319,Z319⟩,⟨Z1519,Z7284,Z1519,Z1519⟩,Z2749,Z3866⟩,⟨⟨(R u108 Z606 108),(R Z6413 u83 83),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1761 u66 66),(R (R Z7512 u82 82) u89 89),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R (R Z3049 u115 115) u121 121),Z4114⟩,⟨⟨Z1050,(R Z6818 u89 89),Z1050,Z1050⟩,⟨(R u48 Z2048 48),(R Z7616 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3325,Z4290⟩,⟨⟨Z1327,(R Z7160 u116 116),Z1327,Z1327⟩,⟨Z2338,(R Z7782 u116 116),Z2338,Z2338⟩,Z3614,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4534,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1383,(R Z7215 u83 83),Z1383,Z1383⟩,(R u48 Z2407 48),Z3672⟩,⟨⟨Z459,Z4730,Z459,Z459⟩,⟨(R u96 Z1561 96),(R Z7330 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u119 Z2823 119),Z3984⟩,⟨⟨(R u70 Z714 70),(R Z6742 u116 116),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1843 u44 44),(R Z7549 u82 82),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R (R Z3131 u53 53) u57 57),Z4178⟩,⟨⟨Z1149,Z6867,Z1149,Z1149⟩,⟨(R u108 Z2166 108),Z7657,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3420,Z4346⟩⟩,⟨⟨⟨Z158,Z4584,Z158,Z158⟩,⟨(R u32 Z1430 32),(R Z7238 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2554 113),Z3756⟩,⟨⟨Z512,Z5330,Z512,Z512⟩,⟨(R u96 Z1602 96),Z7359,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2962,Z4052⟩,⟨⟨Z894,Z6767,Z894,Z894⟩,⟨Z1924,(R Z7577 u83 83),Z1924,Z1924⟩,Z3184,Z4220⟩,⟨⟨(R u32 Z1209 32),Z7059,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2214 u44 44),(R Z7702 u89 89),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3467,Z4400⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4638,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1477,(R Z7259 u116 116),Z1477,Z1477⟩,(R u119 (R u113 Z2708 113) 119),Z3842⟩,⟨⟨Z586,Z6193,Z586,Z586⟩,⟨(R u96 Z1652 96),(R (R Z7489 u82 82) u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3005,Z4084⟩,⟨⟨Z993,(R Z6803 u82 82),Z993,Z993⟩,⟨(R u119 Z2015 119),(R Z7596 u83 83),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3250,Z4264⟩,⟨⟨(R u96 Z1247 96),(R Z7125 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z7738,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,Z3542,Z4442⟩⟩,⟨⟨⟨Z335,Z4676,Z335,Z335⟩,⟨(R u32 Z1523 32),(R (R Z7307 u82 82) u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z2757 u50 50) u53 53),Z3872⟩,⟨⟨(R u77 Z647 77),(R (R Z6427 u83 83) u116 116),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1770,(R (R (R Z7516 u82 82) u89 89) u116 116),Z1770,Z1770⟩,Z3054,Z4122⟩,⟨⟨Z1070,Z6826,Z1070,Z1070⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7622 u83 83) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3331,Z4298⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R Z7175 u83 83),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R (R Z2342 u110 110) u111 111),Z7794,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3618,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4554,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7219 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u48 Z2411 48),Z3697⟩,⟨⟨Z475,Z4785,Z475,Z475⟩,⟨(R u32 Z1574 32),Z7336,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u119 (R Z2836 u115 115) 119),Z3996⟩,⟨⟨(R Z747 u13 13),Z6748,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u108 Z1859 108),(R Z7564 u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3147,Z4190⟩,⟨⟨(R Z1173 u55 55),(R Z6873 u116 116),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u108 Z2176 108),Z7670,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3436,Z4358⟩⟩,⟨⟨⟨Z165,Z4596,Z165,Z165⟩,⟨(R u96 Z1444 96),(R Z7243 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u51 (R u49 Z2579 49) 51),Z3761⟩,⟨⟨Z522,Z5441,Z522,Z522⟩,⟨(R u96 Z1606 96),Z7368,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2971 u50 50) u57 57),Z4060⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6772,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1930,(R (R Z7581 u83 83) u89 89),Z1930,Z1930⟩,Z3202,Z4230⟩,⟨⟨(R u32 Z1218 32),(R Z7092 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u108 Z2223 108),(R Z7715 u89 89),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3495,Z4410⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),Z4650,(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨(R u77 Z1500 77),Z7269,(R u77 Z1500 77),(R u77 Z1500 77)⟩,(R u119 (R u113 Z2718 113) 119),Z3854⟩,⟨⟨(R Z591 u44 44),Z6225,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7495 u82 82) u83 83) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u51 Z3017 51),Z4094⟩,⟨⟨Z1014,(R (R Z6807 u83 83) u89 89),Z1014,Z1014⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7600 u83 83),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u48 (R u32 Z3274 32) 48),Z4272⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7137,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z7752,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,Z3560,Z4450⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4686,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1533 32),(R Z7313 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2771,Z3876⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R Z6525 u89 89),(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u51 Z1782 51),(R (R Z7521 u82 82) u89 89),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u108 Z3081 108),Z4138⟩,⟨⟨(R Z1094 u69 69),(R Z6834 u89 89),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7634 u89 89),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3339,Z4314⟩,⟨⟨Z1360,Z7181,Z1360,Z1360⟩,⟨(R u48 Z2352 48),Z7810,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3635,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4564,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1413,(R Z7225 u83 83),Z1413,Z1413⟩,(R u113 Z2507 113),Z3706⟩,⟨⟨(R Z484 u9 9),Z4944,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1578 32),(R Z7344 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2864 u55 55),Z4010⟩,⟨⟨(R u77 Z762 77),Z6754,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1880,(R Z7568 u83 83),Z1880,Z1880⟩,(R Z3157 u121 121),Z4200⟩,⟨⟨Z1188,Z7043,Z1188,Z1188⟩,⟨(R Z2187 u110 110),Z7685,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3452,Z4374⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4606,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1451 96),Z7249,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u51 Z2633 51),Z3810⟩,⟨⟨Z545,Z5602,Z545,Z545⟩,⟨(R u32 Z1632 32),(R Z7377 u116 116),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2988,Z4068⟩,⟨⟨(R u51 Z946 51),(R (R Z6793 u82 82) u83 83),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1956,(R (R Z7587 u83 83) u89 89),Z1956,Z1956⟩,(R (R Z3208 u110 110) u128 128),Z4242⟩,⟨⟨(R u96 Z1232 96),(R Z7097 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2231,(R (R Z7721 u89 89) u116 116),Z2231,Z2231⟩,Z3510,Z4422⟩⟩,⟨⟨⟨Z300,Z4658,Z300,Z300⟩,⟨Z1507,Z7277,Z1507,Z1507⟩,(R u113 Z2725 113),Z3861⟩,⟨⟨Z599,(R Z6401 u83 83),Z599,Z599⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7503 u82 82),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z3035,Z4102⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R Z6811 u83 83),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2039 48),(R (R Z7606 u83 83) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3317,Z4280⟩,⟨⟨Z1312,Z7144,Z1312,Z1312⟩,⟨Z2306,Z7774,Z2306,Z2306⟩,Z3579,Z4462⟩⟩,⟨⟨⟨(R Z375 u6 6),Z4698,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u96 Z1547 96),(R Z7320 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2777,Z3881⟩,⟨⟨Z671,(R Z6577 u116 116),Z671,Z671⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7528 u82 82),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3105,Z4154⟩,⟨⟨Z1102,(R Z6842 u116 116),Z1102,Z1102⟩,⟨Z2145,Z7643,Z2145,Z2145⟩,Z3393,Z4324⟩,⟨⟨Z1368,(R Z7203 u82 82),Z1368,Z1368⟩,⟨(R u48 Z2362 48),(R Z7821 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3651,Z4510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4526,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨Z1375,(R Z7210 u82 82),Z1375,Z1375⟩,⟨(R u48 Z2404 48),Z7852,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3666⟩,⟨⟨(R u70 Z382 70),Z4714,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u96 Z1558 96),(R (R Z7326 u83 83) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2785,Z3974⟩,⟨⟨(R Z697 u6 6),(R Z6735 u83 83),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1828,(R Z7537 u82 82),Z1828,Z1828⟩,(R (R Z3126 u53 53) u57 57),Z4168⟩,⟨⟨(R u70 Z1141 70),(R Z6857 u116 116),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z2162 u44 44),Z7652,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3412,Z4338⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4574,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1424 32),(R Z7232 u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u113 Z2520 113),Z3719⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5236,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1599 96),Z7353,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2946,Z4038⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6762,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1920 u69 69),(R Z7573 u83 83),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3180,Z4212⟩,⟨⟨Z1201,(R Z7054 u82 82),Z1201,Z1201⟩,⟨Z2205,(R Z7695 u89 89),Z2205,Z2205⟩,Z3462,Z4394⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4626,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1463,Z7255,Z1463,Z1463⟩,Z2646,Z3830⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z6005 u116 116),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1645 96),Z7395,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2996 u121 121),Z4078⟩,⟨⟨Z989,(R Z6798 u82 82),Z989,Z989⟩,⟨Z1977,(R Z7592 u83 83),Z1977,Z1977⟩,(R Z3235 u55 55),Z4258⟩,⟨⟨(R u96 Z1242 96),(R Z7112 u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z7733,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3522,Z4434⟩⟩,⟨⟨⟨Z320,Z4670,Z320,Z320⟩,⟨(R u32 Z1520 32),Z7285,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2750,Z3868⟩,⟨⟨(R u108 Z607 108),(R Z6415 u83 83),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1762 u66 66),(R (R Z7513 u82 82) u89 89),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R Z3050 u115 115),Z4116⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z6819,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u48 Z2050 48),(R (R Z7618 u83 83) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3326,Z4292⟩,⟨⟨Z1330,(R Z7161 u116 116),Z1330,Z1330⟩,⟨(R u77 Z2339 77),(R Z7784 u116 116),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3615,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4542,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1385,(R (R Z7216 u83 83) u89 89),Z1385,Z1385⟩,(R u48 Z2408 48),Z3675⟩,⟨⟨Z471,Z4736,Z471,Z471⟩,⟨Z1570,(R Z7331 u83 83),Z1570,Z1570⟩,(R u119 Z2833 119),Z3986⟩,⟨⟨Z724,Z6743,Z724,Z724⟩,⟨(R u108 Z1846 108),(R Z7550 u82 82),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3134,Z4182⟩,⟨⟨Z1151,(R Z6869 u116 116),Z1151,Z1151⟩,⟨Z2170,Z7658,Z2170,Z2170⟩,Z3432,Z4348⟩⟩,⟨⟨⟨Z159,Z4586,Z159,Z159⟩,⟨(R u32 Z1431 32),(R Z7239 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u113 Z2556 113),Z3758⟩,⟨⟨Z518,Z5374,Z518,Z518⟩,⟨(R u96 Z1603 96),Z7360,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2965,Z4054⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6768 u89 89),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1925,(R (R Z7578 u83 83) u89 89),Z1925,Z1925⟩,Z3189,Z4222⟩,⟨⟨(R u32 Z1210 32),(R (R Z7082 u82 82) u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u108 Z2217 108),(R Z7703 u89 89),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3488,Z4404⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4642,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1484,Z7262,Z1484,Z1484⟩,(R u113 Z2712 113),Z3847⟩,⟨⟨(R Z587 u44 44),Z6205,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z7490 u82 82) u83 83) u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3006,Z4086⟩,⟨⟨Z999,(R Z6804 u82 82),Z999,Z999⟩,⟨Z2016,(R Z7597 u83 83),Z2016,Z2016⟩,(R u119 Z3252 119),Z4266⟩,⟨⟨Z1250,Z7130,Z1250,Z1250⟩,⟨(R u112 (R u108 Z2281 108) 112),Z7739,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,Z3553,Z4444⟩⟩,⟨⟨⟨Z336,Z4678,Z336,Z336⟩,⟨(R u32 Z1530 32),(R Z7308 u82 82),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R (R Z2759 u50 50) u53 53),Z3873⟩,⟨⟨(R u77 Z648 77),(R Z6437 u83 83),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u51 Z1771 51),(R (R Z7517 u82 82) u89 89),(R u51 Z1771 51),(R u51 Z1771 51)⟩,(R Z3075 u44 44),Z4124⟩,⟨⟨Z1077,(R Z6829 u89 89),Z1077,Z1077⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7630 u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3333,Z4302⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z7177 u89 89),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2349 48),Z7795,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3619,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4556,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7220 u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2456 48),Z3701⟩,⟨⟨Z478,Z4791,Z478,Z478⟩,⟨(R u32 Z1575 32),Z7340,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u119 (R Z2839 u115 115) 119),Z3998⟩,⟨⟨(R Z748 u13 13),(R Z6750 u82 82),(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7565 u82 82),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R Z3152 u121 121),Z4194⟩,⟨⟨Z1177,Z6881,Z1177,Z1177⟩,⟨(R u108 Z2177 108),Z7671,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3437,Z4362⟩⟩,⟨⟨⟨Z184,Z4598,Z184,Z184⟩,⟨(R u96 Z1445 96),(R Z7245 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u51 (R u49 Z2589 49) 51),Z3762⟩,⟨⟨Z529,Z5491,Z529,Z529⟩,⟨(R u96 Z1607 96),Z7369,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2983,Z4062⟩,⟨⟨Z941,(R Z6773 u116 116),Z941,Z941⟩,⟨Z1932,(R (R (R Z7582 u83 83) u89 89) u116 116),Z1932,Z1932⟩,(R (R Z3205 u110 110) u128 128),Z4232⟩,⟨⟨(R u32 Z1219 32),(R Z7093 u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u108 Z2224 108),(R Z7716 u89 89),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3496,Z4414⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z4652,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z1501,Z7270,Z1501,Z1501⟩,(R u119 (R u113 Z2719 113) 119),Z3858⟩,⟨⟨Z593,Z6255,Z593,Z593⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7498 u82 82) u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3018,Z4096⟩,⟨⟨Z1015,(R Z6808 u83 83),Z1015,Z1015⟩,⟨(R u48 Z2032 48),(R Z7602 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u48 (R u32 Z3280 32) 48),Z4274⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7138,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u108 Z2292 108),(R Z7757 u116 116),(R u108 Z2292 108),(R u108 Z2292 108)⟩,Z3561,Z4452⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4688,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1534 32),(R (R Z7314 u82 82) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2774,Z3878⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z6541,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u51 Z1785 51),(R Z7522 u82 82),(R u51 Z1785 51),(R u51 Z1785 51)⟩,(R u108 Z3088 108),Z4142⟩,⟨⟨Z1095,(R Z6836 u89 89),Z1095,Z1095⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z7637 u89 89) u116 116),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3359,Z4316⟩,⟨⟨Z1362,Z7185,Z1362,Z1362⟩,⟨(R u48 Z2359 48),Z7815,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3637,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4566,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1414 32),(R Z7226 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u113 Z2509 113),Z3708⟩,⟨⟨Z497,Z4980,Z497,Z497⟩,⟨(R u32 Z1579 32),(R Z7346 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2865 u55 55),Z4018⟩,⟨⟨(R u77 Z764 77),Z6755,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7569 u83 83),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3158,Z4202⟩,⟨⟨(R u119 Z1189 119),Z7046,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2189,(R Z7688 u89 89),Z2189,Z2189⟩,Z3454,Z4378⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4610,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1452 96),Z7250,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u51 Z2636 51),Z3813⟩,⟨⟨Z557,Z5636,Z557,Z557⟩,⟨(R u32 Z1638 32),Z7378,(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2989,Z4070⟩,⟨⟨(R u51 Z954 51),(R Z6794 u82 82),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u70 Z1957 70),(R Z7588 u83 83),(R u70 Z1957 70),(R u70 Z1957 70)⟩,(R (R Z3210 u110 110) u128 128),Z4246⟩,⟨⟨(R u96 Z1235 96),(R Z7098 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2235,(R Z7724 u89 89),Z2235,Z2235⟩,Z3512,Z4424⟩⟩,⟨⟨⟨Z308,Z4660,Z308,Z308⟩,⟨(R u77 Z1508 77),(R Z7278 u116 116),(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u113 Z2726 113),Z3862⟩,⟨⟨(R u108 Z600 108),(R Z6403 u83 83),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7506 u82 82) u116 116),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z3044,Z4104⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R Z6812 u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2041 48),(R Z7610 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3319,Z4282⟩,⟨⟨Z1315,Z7155,Z1315,Z1315⟩,⟨Z2312,(R Z7776 u116 116),Z2312,Z2312⟩,Z3589,Z4466⟩⟩,⟨⟨⟨(R Z377 u6 6),Z4702,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1548 96),(R (R Z7321 u83 83) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2780,Z3882⟩,⟨⟨(R (R Z692 u6 6) u13 13),(R Z6629 u116 116),(R (R Z692 u6 6) u13 13),(R (R Z692 u6 6) u13 13)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7529 u82 82),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3108,Z4160⟩,⟨⟨(R u70 Z1124 70),Z6848,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2146,Z7645,Z2146,Z2146⟩,Z3394,Z4326⟩,⟨⟨Z1371,(R Z7205 u82 82),Z1371,Z1371⟩,⟨(R u48 Z2363 48),Z7830,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3656,Z4514⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26984 ok26984)
